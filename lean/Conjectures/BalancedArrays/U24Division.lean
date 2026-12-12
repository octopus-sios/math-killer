import Conjectures.BalancedArrays.U24Kernel
import Conjectures.BalancedArrays.Delay

/-!
Sign certification for an integer polynomial pair. Lists are in descending
order. We verify the pseudo-division identity coefficient by coefficient;
there is no need to reason about gcds, subresultants, or exactness of a
particular rescaling rule. A zero denominator or a failed identity at
any nontrivial step triggers rejection.
-/
namespace BalancedArrays.U24
open Polynomial

noncomputable section

def poly : List ℕ → ℝ[X]
  | [] => 0
  | x :: xs => Polynomial.C (x:ℝ) * X^xs.length + poly xs

theorem poly_snoc (xs : List ℕ) (u : ℕ) :
    poly (xs ++ [u]) = poly xs * X + Polynomial.C (u:ℝ) := by
  induction xs with
  | nil => simp [poly]
  | cons a xs ih =>
    rw [List.cons_append,poly,poly,ih,List.length_append,List.length_singleton,pow_succ]
    ring

theorem poly_off (xs : List ℕ) {k : ℕ} (h : xs.length ≤ k) :
    (poly xs).coeff k = 0 := by
  induction xs with
  | nil => simp [poly]
  | cons a xs ih =>
    rw [List.length_cons] at h
    rw [poly,coeff_add,coeff_C_mul_X_pow,ite_eq_right (by omega),zero_add,ih (by omega)]

theorem poly_top (xs : List ℕ) (u : ℕ) (hu : 0 < u) :
    (poly (u::xs)).natDegree = xs.length ∧ 0 < (poly (u::xs)).coeff xs.length := by
  have H : 0 < (poly (u::xs)).coeff xs.length := by
    rw [poly,coeff_add,coeff_C_mul_X_pow,poly_off _ le_rfl]
    simp [hu]
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ H.ne',H⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  exact poly_off _ (by simp; omega)

theorem poly_start (xs : List ℕ) :
    (poly xs).coeff 0 = (xs.getLastD 0 : ℝ) := by
  induction xs with
  | nil => simp [poly]
  | cons a xs ih =>
    rw [poly,coeff_add,coeff_C_mul_X_pow,ih]
    cases xs with
    | nil => simp
    | cons b ys => simp [List.getLastD]

theorem poly_ok (xs : List ℕ) (h : 0 < xs.headD 0) (h' : 0 < xs.getLastD 0) :
    Ends (poly xs) ∧ (poly xs).natDegree+1 = xs.length := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    obtain ⟨hd,hp⟩ := poly_top xs a h
    refine ⟨⟨?_,by rwa [hd]⟩,by simp [hd]⟩
    rw [poly_start]; exact_mod_cast h'

theorem reduce_spec (a b c d : ℕ) (x y z r : List ℕ) (h : reduce a b c d x y z = some r) :
    x.length = y.length ∧ x.length = z.length ∧ x.length = r.length ∧
    ∀ t : ℝ, (c:ℝ)*(poly z).eval t + d*(poly r).eval t =
      a*(poly x).eval t + b*(poly y).eval t := by
  induction x generalizing y z r with
  | nil =>
    cases y <;> cases z <;> simp [reduce] at h
    subst r
    simp [poly]
  | cons u xs ih =>
    cases y with
    | nil => simp [reduce] at h
    | cons v ys =>
      cases z with
      | nil => simp [reduce] at h
      | cons w zs =>
        let q := (a*u+b*v-c*w)/d
        rw [reduce] at h
        split at h
        · rename_i he
          have H : c*w + d*q = a*u + b*v := eq_of_beq he
          obtain ⟨rs,hr,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨h₁,h₂,h₃,h₄⟩ := ih _ _ _ hr
          refine ⟨by simp [h₁],by simp [h₂],by simp [h₃],?_⟩
          intro t
          change (c:ℝ)*(poly (w::zs)).eval t + d*(poly (q::rs)).eval t = _
          have he' : (c:ℝ)*w+d*q = a*(u:ℝ)+b*(v:ℝ) := by exact_mod_cast H
          simp only [poly,eval_add,eval_mul,eval_C,eval_pow,eval_X,← h₁,← h₂,← h₃]
          linear_combination t^xs.length * he' + h₄ t
        contradiction

theorem relation {A B u v d : ℕ} {xs ys r : List ℕ}
    (hs : u*B ≤ A*v)
    (hr : reduce (A*v-u*B) (A*u) (A*A) d (B::xs) (xs ++ [0]) ys = some r) :
    (B::xs).length = r.length ∧
    ∀ t : ℝ, (poly (A::B::xs)).eval t = 0 →
      (A:ℝ)*A*(poly (u::v::ys)).eval t + d*(poly r).eval t = 0 := by
  obtain ⟨_,hy,he,H⟩ := reduce_spec _ _ _ _ _ _ _ _ hr
  refine ⟨he,?_⟩
  intro t ht
  specialize H t
  rw [poly_snoc,eval_add,eval_mul,eval_X,eval_C,Nat.cast_zero,add_zero] at H
  push_cast [Nat.cast_sub hs] at H
  simp only [poly,List.length_cons,eval_add,eval_mul,eval_C,eval_pow,eval_X,← hy] at ht H ⊢
  simp only [pow_succ] at ht H ⊢
  linear_combination H + ((A:ℝ)*v-u*B+A*u*t)*ht

theorem check_ok (fuel d : ℕ) (p q : List ℕ) (hp : Ends (poly p)) (hq : Ends (poly q))
    (hdeg : (poly q).natDegree+1 = q.length)
    (hlo : (poly q).natDegree ≤ (poly p).natDegree)
    (hhi : (poly p).natDegree ≤ (poly q).natDegree+1)
    (h : check fuel d p q = true) : Around (poly q) (poly p) := by
  induction fuel generalizing d p q with
  | zero => simp [check] at h
  | succ fuel ih =>
    have step {u : ℕ → ℝ} (hu : Initial (poly q) (poly q).natDegree u)
        (hf : Faces (poly q) (poly p) u) : Around (poly q) (poly p) := by
      obtain ⟨v,hv,hs,_⟩ := next_roots hq hp hu hhi hf
      exact ⟨hq,hp,hlo,hhi,v,hv,hs⟩
    cases q with
    | nil => simp at hdeg
    | cons A q =>
      cases q with
      | nil =>
        have hz : (poly [A]).natDegree = 0 := by simpa using hdeg
        exact step (u:=fun _ => 1) (hq.full (by simp) (by simp [hz]) (by simp [hz]))
          (by simp [Faces,hz])
      | cons B xs =>
        cases p with
        | nil => simp [check] at h
        | cons u p =>
          cases p with
          | nil => simp [check] at h
          | cons v ys =>
            rw [check] at h
            split at h
            · rename_i hx
              obtain ⟨ha,hd,hs⟩ := hx
              split at h
              · contradiction
              rename_i r hr
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
              obtain ⟨hR,hD⟩ := poly_ok _ h₁ h₂
              obtain ⟨he,H⟩ := relation hs hr
              simp only [List.length_cons] at he hdeg
              have HI := ih _ _ _ hq hR hD (by omega) (by omega) h₃
              obtain ⟨w,hw,hw'⟩ := HI.2.2.2.2
              apply step hw
              intro i hi
              have hm := H _ (hw.root i hi)
              have hh := mul_pos (show (0:ℝ)<d by exact_mod_cast hd) (hw' i hi)
              rw [pow_succ]
              apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ A*A by positivity)
              linarith [congrArg (fun z => (-1:ℝ)^i * z) hm]
            contradiction

end
end BalancedArrays.U24
