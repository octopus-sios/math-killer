import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp

namespace YiboGaoWeylConvexBalance.Diagram

/-! A finite Coxeter system admits positive weights with
twice the weight of each vertex strictly greater than the weighted
sum over its neighbours. We use an **affine** reflection action:
the extra constant 1 ensures strictness without needing a generic
point or a nondegeneracy theorem for the Tits form. -/

noncomputable section
open Real Finset

def bond (m : ℕ) := 2 * cos (π / m)

private lemma wave (θ u v x y : ℝ) (hp : 0 < θ) (hl : θ < π) :
    ∃ f : ℝ → ℝ, ∃ a b : ℝ,
      a + f 0 = x ∧ b + f (-θ) = y ∧
      (∀ t, f (t + 2 * π) = f t) ∧
      (∀ t, v + 2 * cos θ * (a + f t) - (b + f (t-θ)) = b + f (t+θ)) ∧
      (∀ t, u + 2 * cos θ * (b + f t) - (a + f (t-θ)) = a + f (t+θ)) := by
  have hs := sin_pos_of_pos_of_lt_pi hp hl
  have hd : 1 - cos θ ^ 2 ≠ 0 := by nlinarith [sin_sq_add_cos_sq θ]
  let a := (u + cos θ * v) / (1 - cos θ ^ 2) / 2
  let b := v / 2 + cos θ * a
  have ha : u + 2 * cos θ * b = 2 * a := by
    unfold b a
    field_simp
    ring
  have hb : v + 2 * cos θ * a = 2 * b := by unfold b; ring
  let A := x - a
  let D := (b + A * cos θ - y) / sin θ
  let f (t : ℝ) := A * cos t + D * sin t
  have step (t : ℝ) : f (t+θ) + f (t-θ) = 2 * cos θ * f t := by
    simp only [f,cos_add,cos_sub,sin_add,sin_sub]
    ring
  refine ⟨f,a,b,?_,?_,?_,?_,?_⟩
  · simp [f,A]
  · simp only [f,D,cos_neg,sin_neg]
    field_simp
    ring
  · intro t; simp [f]
  · intro t; linarith [step t]
  · intro t; linarith [step t]

variable {B W : Type} [Group W] (M : CoxeterMatrix B)

def c (i j : B) : ℝ := if M i j = 1 then 0 else bond (M i j)

@[simp] lemma c_self (i : B) : c M i i = 0 := by simp [c]

lemma c_symm (i j : B) : c M i j = c M j i := by
  unfold c; rw [M.symmetric i j]

lemma c_comm {i j : B} (h : M i j = 2) : c M i j = 0 := by
  simp [c,h,bond,cos_pi_div_two]

variable [Fintype B] [DecidableEq B]

private def fire (i : B) : Function.End (B → ℝ) := fun x k =>
  if k = i then 1 + (∑ j, c M i j * x j) - x i else x k

private lemma fire_same (i : B) (x : B → ℝ) :
    fire M i x i = 1 + (∑ j, c M i j * x j) - x i := by simp [fire]

private lemma off {i k : B} (x : B → ℝ) (h : k ≠ i) : fire M i x k = x k := by
  simp [fire,h]

private def rest (i j : B) (x : B → ℝ) :=
  1 + ∑ k ∈ univ.erase j, c M i k * x k

private lemma pair (i j : B) (x z : B → ℝ)
    (h : ∀ k, k ≠ i → k ≠ j → z k = x k) :
    fire M i z i = rest M i j x + c M i j * z j - z i := by
  rw [fire_same,← sum_erase_add _ _ (mem_univ j),rest,add_assoc]
  have eq : ∑ k ∈ univ.erase j, c M i k * z k =
      ∑ k ∈ univ.erase j, c M i k * x k := by
    apply sum_congr rfl
    intro k hk
    by_cases ki : k = i
    · simp [ki]
    rw [h k ki (mem_erase.mp hk).1]
  rw [eq]

private lemma twice (i : B) (x : B → ℝ) : fire M i (fire M i x) = x := by
  funext k
  by_cases e : k = i
  · subst k
    rw [pair M i i x _ (fun k h _ => off M x h),pair M i i x x (by simp),c_self]
    ring
  rw [off M _ e,off M _ e]

private lemma rel (i j : B) : (fire M i * fire M j) ^ M i j = 1 := by
  by_cases e : i = j
  · subst j
    rw [M.diagonal,pow_one]
    exact funext (twice M i)
  by_cases h : M i j = 0
  · rw [h,pow_zero]
  let m := M i j
  have hm : 1 < m := by unfold m; have := M.off_diagonal i j e; omega
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  let θ := π / m
  have hp : 0 < θ := by unfold θ; positivity
  have hl : θ < π := div_lt_self pi_pos hm'
  have ci : c M i j = 2 * cos θ := by rw [c,if_neg (M.off_diagonal i j e)]; rfl
  have cj := (c_symm M j i).trans ci
  funext x
  obtain ⟨f,a,b,fi,fj,per,stepj,stepi⟩ :=
    wave θ (rest M i j x) (rest M j i x) (x i) (x j) hp hl
  let z (n : ℕ) := ((fire M i * fire M j) ^ n) x
  let t (n : ℕ) := (n : ℝ) * (2 * θ)
  have run (n : ℕ) :
      z n i = a + f (t n) ∧ z n j = b + f (t n - θ) ∧
      ∀ k, k ≠ i → k ≠ j → z n k = x k := by
    induction n with
    | zero =>
      have hz : z 0 = x := rfl
      simp only [hz,t,Nat.cast_zero,zero_mul,zero_sub]
      exact ⟨fi.symm,fj.symm,fun _ _ _ => trivial⟩
    | succ n ih =>
      have nxt : z (n+1) = fire M i (fire M j (z n)) := by
        unfold z
        rw [pow_succ']
        rfl
      have out (k : B) (ki : k ≠ i) (kj : k ≠ j) : fire M j (z n) k = x k :=
        (off M _ kj).trans (ih.2.2 k ki kj)
      have mid : fire M j (z n) j = b + f (t n + θ) := by
        rw [pair M j i x _ (fun k kj ki => ih.2.2 k ki kj),cj,ih.1,ih.2.1,stepj]
      have tt : t (n+1) = t n + θ + θ := by simp [t]; ring
      rw [nxt,tt,add_sub_cancel_right]
      refine ⟨?_,(off M _ (Ne.symm e)).trans mid,fun k ki kj => (off M _ ki).trans (out k ki kj)⟩
      rw [pair M i j x _ out,ci,mid,off M _ e,ih.1]
      simpa only [add_sub_cancel_right] using stepi (t n + θ)
  have tm : t m = 2 * π := by
    have mp : (0 : ℝ) < m := by linarith
    unfold t θ; field_simp
  change z m = x
  funext k
  obtain ⟨l,r,s⟩ := run m
  by_cases ki : k = i
  · subst k
    rw [l,tm,← zero_add (2 * π),per,fi]
  by_cases kj : k = j
  · subst k
    rw [r,tm,show 2 * π - θ = -θ + 2 * π by ring,per,fj]
  exact s k ki kj

omit [DecidableEq B] in
theorem weights [Finite W] (cs : CoxeterSystem M W) :
    ∃ x : B → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ i, ∑ j, c M i j * x j < 2 * x i := by
  classical
  letI := Fintype.ofFinite W
  let F := cs.lift ⟨fire M,rel M⟩
  let A := univ.filter fun w : W => ∀ i, 0 ≤ F w 0 i
  have one : (1 : W) ∈ A := mem_filter.mpr ⟨mem_univ _,by rw [map_one]; exact fun _ => le_rfl⟩
  obtain ⟨w,hw,maximal⟩ := exists_max_image A (fun w => ∑ i, F w 0 i) ⟨1,one⟩
  let x := F w 0
  have nn : ∀ i, 0 ≤ x i := (mem_filter.mp hw).2
  refine ⟨x,nn,fun i => ?_⟩
  by_contra! h
  have eq : F (cs.simple i * w) 0 = fire M i x := by
    rw [map_mul]
    change F (cs.simple i) x = _
    exact congrFun (cs.lift_apply_simple (show M.IsLiftable (fire M) from rel M) i) x
  have lt : x i < fire M i x i := by rw [fire_same]; linarith
  have le (k : B) : x k ≤ fire M i x k := by
    by_cases e : k = i
    · exact e.symm ▸ lt.le
    exact (off M _ e).symm.le
  have mem : cs.simple i * w ∈ A :=
    mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact fun k => (nn k).trans (le k)⟩
  have upper := maximal _ mem
  rw [eq] at upper
  exact (sum_lt_sum (fun k _ => le k) ⟨i,mem_univ _,lt⟩).not_ge upper

end

end YiboGaoWeylConvexBalance.Diagram
