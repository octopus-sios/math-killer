import Mathlib.Tactic.LinearCombination
import Conjectures.DefantDilatedTreeNarayana.Forms

/-! # Denormalized Lorentzian arrays: the binary contraction lemma

Only one-sided exchange is needed. The key move is one step of a
partially polarized contraction (compare Brändén–Huh, Thm. 3.2).
The common row argument also handles the degenerate, zero-row case.
-/
noncomputable section
namespace TreeNarayana
open Finset
set_option linter.unusedSectionVars false
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

abbrev Arr (I : Type) := (I → ℕ) → ℝ
def e (i : I) : I → ℕ := Pi.single i 1

@[simp] theorem ei (i : I) : e i i = 1 := by simp [e]
@[simp] theorem ej {i j : I} (h : j ≠ i) : e i j = 0 := by simp [e, h]

def Hess (f : Arr I) (p : I → ℕ) (i j : I) : ℝ := f (p + e i + e j)

structure DL (f : Arr I) : Prop where
  nn : ∀ p, 0 ≤ f p
  ex : ∀ {p q}, 0 < f p → 0 < f q → ∀ i, q i < p i →
       ∃ j r, p j < q j ∧ r + e i = p + e j ∧ 0 < f r
  sig : ∀ p, Sig (Hess f p)

variable {f : Arr I} {p q : I → ℕ} {x y : I}

theorem symmH (f : Arr I) (p : I → ℕ) (i j) : Hess f p i j = Hess f p j i := by
  unfold Hess; rw [add_right_comm]

theorem DL.row (hf : DL f) {i : I} (hn : Hess f p i ≠ 0) {v}
    (hv : Hess f p i ⬝ᵥ v = 0) : bil (Hess f p) v v ≤ 0 :=
  (hf.sig p).row (symmH _ _) _ (hf.nn _) hn _ hv

theorem DL.scale (hf : DL f) {r : ℝ} (hr : 0 < r) : DL (fun p => r * f p) where
  nn p := mul_nonneg hr.le (hf.nn p)
  ex := by
    intro p q hp hq i hi
    obtain ⟨j,s,hj,he,hs⟩ := hf.ex ((mul_pos_iff_of_pos_left hr).mp hp)
      ((mul_pos_iff_of_pos_left hr).mp hq) i hi
    exact ⟨j,s,hj,he,mul_pos hr hs⟩
  sig p := (hf.sig p).scale hr.le

theorem peel {p : I → ℕ} {i} (hi : 0 < p i) : ∃ q, p = q + e i := by
  refine ⟨p - e i, ?_⟩
  funext k
  by_cases hk : k = i
  · subst k; simp; omega
  · simp [hk]

/-- Exchange after deleting either x or y. -/
theorem exDel (hf : DL f) (hp : 0 < f (p + e x)) (hq : 0 < f (q + e y))
    (i : I) (hi : q i < p i) :
    ∃ j r, p j < q j ∧ r + e i = p + e j ∧
      (0 < f (r + e x) ∨ 0 < f (r + e y)) := by
  have fallback (s : I → ℕ) (hs : 0 < f s) (he : s + e i = p + e x + e y) :
      ∃ j r, p j < q j ∧ r + e i = p + e j ∧
        (0 < f (r + e x) ∨ 0 < f (r + e y)) := by
    by_cases h : p x < q x
    · obtain ⟨r, hr⟩ := peel (p := s) (i := y) (by
        have h1 := congrFun he y
        by_cases hy : y = i
        · subst y; simp at h1; omega
        · simp [hy] at h1; omega)
      subst s
      exact ⟨x, r, h, add_right_cancel ((add_right_comm r (e i) (e y)).trans he), Or.inr hs⟩
    have hx : (q + e y) x < s x := by
      have h1 := congrFun he x
      by_cases hx : x = i
      · subst x; simp at h1 ⊢; omega
      · simp [hx] at h1 ⊢; omega
    obtain ⟨j,t,hj,ht,hpos⟩ := hf.ex hs hq x hx
    have hlt : p j < q j := by
      have h1 := congrFun he j
      by_cases hj' : j = i
      · subst j; simp at h1 hj; omega
      · simp [hj'] at h1 hj; omega
    have ht' : t + e i = p + e j + e y := by
      apply add_right_cancel (b := e x)
      calc
        _ = t + e x + e i := by ac_rfl
        _ = s + e i + e j := by rw [ht, add_right_comm s]
        _ = _ := by rw [he]; ac_rfl
    obtain ⟨r, hr⟩ := peel (p := t) (i := y) (by
      have h1 := congrFun ht' y
      by_cases hy : y = i
      · subst y; simp at h1; omega
      · simp [hy] at h1; omega)
    subst t
    exact ⟨j, r, hlt, add_right_cancel ((add_right_comm r (e i) (e y)).trans ht'), Or.inr hpos⟩
  by_cases h : (q + e y) i < (p + e x) i
  · obtain ⟨j,s,hj,he,hs⟩ := hf.ex hp hq i h
    by_cases hlt : p j < q j
    · obtain ⟨r, hr⟩ := peel (p := s) (i := x) (by
        have h1 := congrFun he x
        by_cases hx : x = i
        · subst x; simp at h1; omega
        · simp [hx] at h1; omega)
      subst s
      rw [add_right_comm r, add_right_comm p] at he
      exact ⟨j,r,hlt,add_right_cancel he, Or.inl hs⟩
    have hy : j = y := by
      by_contra hn
      simp [hn] at hj; omega
    subst j
    exact fallback s hs he
  have hy : i = y := by
    by_contra hn
    simp [hn] at h; omega
  subst i
  exact fallback _ hp rfl

/-- If the mixed row is zero and both slices have nonzero entries,
they have an active index in common. -/
theorem overlap (hf : DL f) (h0 : Hess f (p + e x) y = 0)
    (hx : Hess f (p + e x) ≠ 0) (hy : Hess f (p + e y) ≠ 0) :
    ∃ i, Hess f (p + e x) i ≠ 0 ∧ Hess f (p + e y) i ≠ 0 := by
  have act {a} (h : Hess f (p + e a) ≠ 0) :
      ∃ i j, 0 < f (p + e a + e i + e j) := by
    by_contra! hz
    exact h (funext fun i => funext fun j => le_antisymm (hz i j) (hf.nn _))
  have no (i) : f (p + e x + e y + e i) = 0 := congrFun h0 i
  obtain ⟨i,j,hij⟩ := act hx
  obtain ⟨k,l,hkl⟩ := act hy
  have hkx : k ≠ x := by
    rintro rfl; rw [add_right_comm p, no] at hkl; exact lt_irrefl _ hkl
  have row {a b c} (h : 0 < f (p + e a + e b + e c)) :
      Hess f (p + e a) b ≠ 0 := fun he => h.ne' (congrFun he c)
  by_cases hk : k = i
  · subst k; exact ⟨i, row hij, row hkl⟩
  by_cases hk' : k = j
  · subst j; rw [add_right_comm] at hij; exact ⟨k, row hij, row hkl⟩
  obtain ⟨b,t,hb,ht,hpos⟩ := hf.ex hkl hij k (by simp [hk,hk',hkx]; omega)
  rw [add_right_comm (p + e y), add_right_comm _ (e k) (e b)] at ht
  have te := add_right_cancel ht
  subst t
  rw [add_right_comm] at hpos
  have hbx : b ≠ x := by
    rintro rfl; rw [add_right_comm p, no] at hpos; exact lt_irrefl _ hpos
  by_cases hbi : b = i
  · subst b; exact ⟨i, row hij, row hpos⟩
  by_cases hbj : b = j
  · subst b; rw [add_right_comm] at hij; exact ⟨j, row hij, row hpos⟩
  simp [hbi,hbj,hbx] at hb; omega

theorem common (hf : DL f) (p : I → ℕ) (x y : I) :
    ∃ l : I → ℝ, ∀ v, l ⬝ᵥ v = 0 →
      bil (Hess f (p + e x)) v v ≤ 0 ∧ bil (Hess f (p + e y)) v v ≤ 0 ∧
        Hess f (p + e x) y ⬝ᵥ v = 0 := by
  have swap (a b) : Hess f (p + e a) b = Hess f (p + e b) a := by
    funext; unfold Hess; rw [add_right_comm p]
  by_cases hu : Hess f (p + e x) y = 0
  · simp only [hu, zero_dotProduct, and_true]
    by_cases hx : Hess f (p + e x) = 0
    · obtain ⟨l,hl⟩ := hf.sig (p + e y)
      exact ⟨l, fun v hv => ⟨by rw [hx]; simp [bil], hl v hv⟩⟩
    by_cases hy : Hess f (p + e y) = 0
    · obtain ⟨l,hl⟩ := hf.sig (p + e x)
      exact ⟨l, fun v hv => ⟨hl v hv, by rw [hy]; simp [bil]⟩⟩
    obtain ⟨i,hi,hj⟩ := overlap hf hu hx hy
    refine ⟨Hess f (p + e x) i, fun v hv => ⟨hf.row hi hv, hf.row hj ?_⟩⟩
    rw [swap] at hi hv ⊢
    have hxy : Hess f (p + e i) x y = 0 := by
      rw [swap i x, symmH _ _ i, hu]; rfl
    have hyy : bil (Hess f (p + e i)) (Pi.single y 1) (Pi.single y 1) = 0 := by
      have hh := hf.row hi (v := Pi.single y 1) (by simp [hxy])
      rw [bil_coord, dotProduct_single, mul_one] at hh ⊢
      exact le_antisymm hh (hf.nn _)
    rw [← bil_coord]
    exact radical (symmH _ _) _ _ hyy (fun t => hf.row hi (by
      rw [dotProduct_add, hv, dotProduct_smul, dotProduct_single, hxy]
      simp))
  refine ⟨_, fun v hv => ⟨hf.row hu hv, ?_, hv⟩⟩
  rw [swap] at hu hv
  exact hf.row hu hv

def step (f : Arr I) (x y : I) (k : ℕ) (p : I → ℕ) : ℝ :=
  (k - (p y : ℝ)) * f (p + e x) + (k - (p x : ℝ)) * f (p + e y)

def Cap (f : Arr I) (x : I) (k : ℕ) := ∀ p, 0 < f p → p x ≤ k

variable {k : ℕ}

theorem ht (hf : DL f) (hx : Cap f x k) (p : I → ℕ) (h : k ≤ p x) :
    f (p + e x) = 0 := by
  refine le_antisymm (le_of_not_gt fun hp => ?_) (hf.nn _)
  specialize hx _ hp
  simp at hx; omega

theorem step_off (hf : DL f) (hx : Cap f x k) (p : I → ℕ) (h : k ≤ p x) :
    step f x y k p = 0 := by
  unfold step
  rw [ht hf hx _ h, mul_zero, zero_add]
  rcases h.eq_or_lt with he|hl
  · rw [he, sub_self, zero_mul]
  have hz : f (p + e y) = 0 := by
    refine le_antisymm (le_of_not_gt fun hp => ?_) (hf.nn _)
    specialize hx _ hp
    simp at hx; omega
  rw [hz, mul_zero]

theorem step_comm (f : Arr I) (x y : I) (k : ℕ) : step f x y k = step f y x k :=
  funext fun _ => add_comm _ _

theorem step_cap (hf : DL f) (hx : Cap f x (k+1)) : Cap (step f x y (k+1)) x k := by
  intro p h
  by_contra! hz
  exact h.ne' (step_off hf hx p hz)

theorem step_iff (hf : DL f) (hx : Cap f x k) (hy : Cap f y k) (p) :
    0 < step f x y k p ↔ p x < k ∧ p y < k ∧ (0 < f (p + e x) ∨ 0 < f (p + e y)) := by
  by_cases h : k ≤ p x
  · simp [step_off hf hx p h, not_lt.mpr h]
  by_cases g : k ≤ p y
  · rw [step_comm]; simp [step_off hf hy p g, not_lt.mpr g]
  have h1 := lt_of_not_ge h
  have g1 := lt_of_not_ge g
  have a : 0 < (k : ℝ) - p x := sub_pos.mpr (by exact_mod_cast h1)
  have b : 0 < (k : ℝ) - p y := sub_pos.mpr (by exact_mod_cast g1)
  simp only [h1,g1,true_and,step]
  constructor
  · intro hp
    by_contra! hb
    exact hp.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos b.le hb.1)
      (mul_nonpos_of_nonneg_of_nonpos a.le hb.2))
  · rintro (hp|hp)
    · exact add_pos_of_pos_of_nonneg (mul_pos b hp) (mul_nonneg a.le (hf.nn _))
    exact add_pos_of_nonneg_of_pos (mul_nonneg b.le (hf.nn _)) (mul_pos a hp)

theorem bil_scale (r : ℝ) (H : I → I → ℝ) (v) :
    bil (fun i j => r * H i j) v v = r * bil H v v := by
  simp only [bil, dotProduct, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem step_sig (hf : DL f) (hx : Cap f x k) (hy : Cap f y k) (p) :
    Sig (Hess (step f x y k) p) := by
  by_cases h : k ≤ p x
  · convert sig_zero (I := I) using 1
    exact funext fun i => funext fun j => step_off hf hx _ (by simp; omega)
  by_cases g : k ≤ p y
  · rw [step_comm]
    convert sig_zero (I := I) using 1
    exact funext fun i => funext fun j => step_off hf hy _ (by simp; omega)
  let u := Hess f (p + e x) y
  let w (i : I) : ℝ := e i x + (e i y : ℝ)
  have E : Hess (step f x y k) p = fun i j =>
      ((k : ℝ) - p y) * Hess f (p + e x) i j +
      ((k : ℝ) - p x) * Hess f (p + e y) i j -
      (w i * u j + u i * w j) := by
    funext i j
    simp only [Hess,step,Pi.add_apply, Nat.cast_add,w,u]
    rw [show p + e i + e j + e x = p + e x + e i + e j by ac_rfl,
        show p + e i + e j + e y = p + e y + e i + e j by ac_rfl]
    -- Only aligned terms contribute to the two outer products.
    have ex (i j) : (e i x : ℝ) * f (p + e y + e i + e j) =
        (e i x : ℝ) * f (p + e x + e y + e j) := by
      by_cases h : x = i
      · subst i; rw [add_right_comm p]
      simp [h]
    have ey (i j) : (e i y : ℝ) * f (p + e x + e i + e j) =
        (e i y : ℝ) * f (p + e x + e y + e j) := by
      by_cases h : y = i
      · subst i; rfl
      simp [h]
    have ex' := ex j i
    have ey' := ey j i
    rw [add_right_comm (p + e y) (e j)] at ex'
    rw [add_right_comm (p + e x) (e j)] at ey'
    linear_combination -(ex i j) - (ey i j) - ex' - ey'
  obtain ⟨l,hl⟩ := common hf p x y
  refine ⟨l, fun v hv => ?_⟩
  obtain ⟨ha,hb,hc⟩ := hl v hv
  change u ⬝ᵥ v = 0 at hc
  rw [E, bil_sub, bil_add, bil_add, bil_rank, bil_rank, hc, zero_mul, mul_zero,
      add_zero, sub_zero, bil_scale, bil_scale]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (by exact_mod_cast (lt_of_not_ge g).le)) ha)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast (lt_of_not_ge h).le)) hb)

theorem DL.step_dl (hf : DL f) (hx : Cap f x k) (hy : Cap f y k) : DL (step f x y k) where
  nn p := by
    by_cases h : k ≤ p x
    · rw [step_off hf hx p h]
    by_cases g : k ≤ p y
    · rw [step_comm, step_off hf hy p g]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (lt_of_not_ge g).le)) (hf.nn _))
      (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (lt_of_not_ge h).le)) (hf.nn _))
  ex := by
    intro p q hp hq i hi
    obtain ⟨px,py,hp⟩ := (step_iff hf hx hy p).mp hp
    obtain ⟨qx,qy,hq⟩ := (step_iff hf hx hy q).mp hq
    have H (a b : I) (ha : a = x ∨ a = y) (hb : b = x ∨ b = y)
        (hp : 0 < f (p + e a)) (hq : 0 < f (q + e b)) :
        ∃ j r, p j < q j ∧ r + e i = p + e j ∧ 0 < step f x y k r := by
      obtain ⟨j,r,hj,he,hr⟩ := exDel hf hp hq i hi
      have bound (z : I) (pz : p z < k) (qz : q z < k) : r z < k := by
        have h1 := congrFun he z
        by_cases hz : z = j
        · subst z; simp at h1; omega
        · simp [hz] at h1; omega
      refine ⟨j,r,hj,he,(step_iff hf hx hy r).mpr ⟨bound _ px qx,bound _ py qy,?_⟩⟩
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> tauto
    rcases hp with hp|hp <;> rcases hq with hq|hq <;> exact H _ _ (by simp) (by simp) hp hq
  sig := step_sig hf hx hy

end TreeNarayana
