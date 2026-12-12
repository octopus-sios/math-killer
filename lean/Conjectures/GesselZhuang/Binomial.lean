import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.FunProp

/-!
# Real zeros from the two-state transfer for binary descent words

The even and odd sections of (1+x)^n, with the few constant adjustments
needed for runs. Use closed angle intervals but seek roots in their
interiors; no division by cos at the last grid point.
-/

namespace GesselZhuang
open Polynomial Finset Real
open scoped Real

noncomputable section

/-- All complex roots are real and nonpositive. -/
def Good (P : ℝ[X]) : Prop :=
  ∀ z : ℂ, (P.map (algebraMap ℝ ℂ)).eval z = 0 → ∃ x : ℝ, x ≤ 0 ∧ z = x

theorem Good.mul {P Q : ℝ[X]} (hp : Good P) (hq : Good Q) : Good (P * Q) := by
  intro z hz
  rw [Polynomial.map_mul, eval_mul, mul_eq_zero] at hz
  exact hz.elim (hp z) (hq z)

theorem good_X : Good X := by
  intro z hz
  exact ⟨0, le_rfl, by simpa using hz⟩

theorem good_C {c : ℝ} (h : c ≠ 0) : Good (C c) := by
  intro z hz
  simp [h] at hz

private theorem good_of_grid {P : ℝ[X]} {d : ℕ} (hne : P ≠ 0)
    (hdeg : P.natDegree ≤ d) (x : Fin d → ℝ) (hx : Function.Injective x)
    (hs : ∀ i, x i ≤ 0) (hr : ∀ i, P.eval (x i) = 0) : Good P := by
  let Q := P.map (algebraMap ℝ ℂ)
  have hn : Q ≠ 0 := by
    intro h
    apply hne
    ext i
    have hc := congrArg (fun R : ℂ[X] => R.coeff i) h
    simpa [Q, coeff_map] using hc
  let f : Fin d → ℂ := fun i => x i
  have hf : Function.Injective f := Complex.ofReal_injective.comp hx
  have hsub : univ.image f ⊆ Q.roots.toFinset := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots hn]
    change (P.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) (x i)) = 0
    rw [eval_map_apply, hr, map_zero]
  have he : univ.image f = Q.roots.toFinset := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((natDegree_map_le).trans hdeg))
  intro z hz
  have hm : z ∈ Q.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hn]
    exact hz
  rw [← he] at hm
  obtain ⟨i, _, rfl⟩ := mem_image.mp hm
  exact ⟨x i, hs i, rfl⟩

def sections : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | n + 1 => let (B, O) := sections n; (B + X * O, B + O)

def B (n : ℕ) := (sections n).1
def O (n : ℕ) := (sections n).2

@[simp] theorem B_zero : B 0 = 1 := rfl
@[simp] theorem O_zero : O 0 = 0 := rfl
theorem B_succ (n : ℕ) : B (n+1) = B n + X * O n := rfl
theorem O_succ (n : ℕ) : O (n+1) = B n + O n := rfl

theorem B_deg (n : ℕ) : (B n).natDegree ≤ n / 2 ∧ (O n).natDegree ≤ (n-1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [B_succ, O_succ]
    have hh := natDegree_mul_le (p := (X : ℝ[X])) (q := O n)
    rw [natDegree_X] at hh
    constructor
    · cases n with
      | zero => simp
      | succ n =>
        apply (natDegree_add_le _ _).trans
        omega
    · apply (natDegree_add_le _ _).trans
      omega

@[simp] theorem B_at_zero (n : ℕ) : (B n).eval 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [B_succ, ih]

@[simp] theorem O_at_zero (n : ℕ) : (O n).eval 0 = (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [O_succ, ih, add_comm]

def point (u : ℝ) := -(Real.tan u)^2

theorem section_eval (n : ℕ) {u : ℝ} (hc : Real.cos u ≠ 0) :
    (B n).eval (point u) * Real.cos u ^ n = Real.cos (n * u) ∧
    (O n).eval (point u) * Real.tan u * Real.cos u ^ n = Real.sin (n * u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [B_succ, O_succ, Nat.cast_succ, add_mul, one_mul, Real.sin_add, Real.cos_add,
      ← ih.1, ← ih.2]
    simp only [point, eval_add, eval_mul, eval_X, pow_succ, Real.tan_eq_sin_div_cos]
    constructor <;> field_simp <;> ring

private theorem point_anti : StrictAntiOn point (Set.Ioo 0 (π/2)) := by
  intro x hx y hy hxy
  have h : Real.tan x < Real.tan y := Real.strictMonoOn_tan
    ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩ ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩ hxy
  have hx0 := Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
  unfold point
  nlinarith

/-- The excluded initial interval, if any, is replaced by a zero at the origin. -/
private theorem oscillation {P : ℝ[X]} {d a : ℕ} (hne : P ≠ 0) (hdeg : P.natDegree ≤ d)
    (ha : a ≤ 1) (hz : a = 1 → P.eval 0 = 0)
    (g : ℕ → ℝ) (hg : StrictMono g) (g0 : 0 ≤ g 0) (gd : g d ≤ π/2)
    (F : ℝ → ℝ) (hc : Continuous F)
    (sign : ∀ j, a ≤ j → j ≤ d → 0 < (-1:ℝ)^j * F (g j))
    (cancel : ∀ u ∈ Set.Ioo 0 (π/2), F u = 0 → P.eval (point u) = 0) : Good P := by
  have iv : ∀ i : Fin d, a ≤ i.val → ∃ u ∈ Set.Ioo (g i.val) (g (i.val+1)), F u = 0 := by
    intro i hi
    have hu := sign i.val hi i.isLt.le
    have hv := sign (i.val+1) (by omega) i.isLt
    rw [pow_succ] at hv
    have lt := hg (Nat.lt_succ_self i.val)
    rcases lt_or_ge ((-1:ℝ)^i.val) 0 with h | h
    · exact intermediate_value_Ioo lt.le hc.continuousOn (show (0:ℝ) ∈ Set.Ioo _ _ from
        ⟨neg_of_mul_pos_right hu h.le, pos_of_mul_pos_right hv (by linarith)⟩)
    · exact intermediate_value_Ioo' lt.le hc.continuousOn (show (0:ℝ) ∈ Set.Ioo _ _ from
        ⟨neg_of_mul_pos_right hv (by linarith), pos_of_mul_pos_right hu h⟩)
  have ex : ∀ i : Fin d, ∃ u, (i.val < a → u = 0) ∧
      (a ≤ i.val → u ∈ Set.Ioo (g i.val) (g (i.val+1)) ∧ F u = 0) := by
    intro i
    rcases lt_or_ge i.val a with h | h
    · exact ⟨0, fun _ => rfl, by omega⟩
    · obtain ⟨u, hm, he⟩ := iv i h
      exact ⟨u, by omega, fun _ => ⟨hm, he⟩⟩
  choose u hu hv using ex
  have interior (i : Fin d) (h : a ≤ i.val) : u i ∈ Set.Ioo 0 (π/2) :=
    ⟨lt_of_le_of_lt (g0.trans (hg.monotone (Nat.zero_le _))) (hv i h).1.1,
     lt_of_lt_of_le (hv i h).1.2 ((hg.monotone i.isLt).trans gd)⟩
  have anti : StrictAnti (fun i => point (u i)) := by
    intro i j hij
    change i.val < j.val at hij
    have hj : a ≤ j.val := by omega
    rcases lt_or_ge i.val a with hi | hi
    · have hpos := Real.tan_pos_of_pos_of_lt_pi_div_two (interior j hj).1 (interior j hj).2
      simp only [point, hu i hi, Real.tan_zero]
      nlinarith
    · exact point_anti (interior i hi) (interior j hj)
        (lt_trans (hv i hi).1.2 (lt_of_le_of_lt (hg.monotone hij) (hv j hj).1.1))
  apply good_of_grid hne hdeg _ anti.injective
  · intro i
    exact neg_nonpos.mpr (sq_nonneg _)
  · intro i
    rcases lt_or_ge i.val a with hi | hi
    · simpa [point, hu i hi] using hz (by omega)
    · exact cancel _ (interior i hi) (hv i hi).2

private theorem cos_lt_one {u : ℝ} (h : 0 < u) (h' : u ≤ π) : Real.cos u < 1 := by
  simpa using Real.strictAntiOn_cos (show (0:ℝ) ∈ Set.Icc (0:ℝ) π from
    ⟨le_rfl, pi_pos.le⟩) ⟨h.le, h'⟩ h

private theorem grid_sign {j : ℕ} {x : ℝ} (h : |x| < 1) :
    0 < (-1:ℝ)^j * ((-1)^j - x) := by
  rw [mul_sub, ← sq, ← pow_mul, Nat.mul_comm, pow_mul]
  have h' : |(-1:ℝ)^j * x| < 1 := by simpa [abs_mul] using h
  norm_num
  linarith [(abs_lt.mp h').2]

theorem good_even (n a : ℕ) (hn : 0 < n) (ha : a ≤ 1) (ha' : a = 1 → 2 ≤ n) :
    Good (B n - C (a : ℝ)) := by
  let g : ℕ → ℝ := fun j => j * π / n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have gm : StrictMono g := fun i j h =>
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast h) pi_pos) hn'
  have gd : g (n/2) ≤ π/2 := by
    have hh : ((n/2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
    unfold g
    rw [div_le_div_iff₀ hn' (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_right hh pi_pos.le]
  have g0 : g 0 = 0 := by simp [g]
  have hv : ∀ u, 0 < u → u ≤ π/2 → |Real.cos u| < 1 := by
    intro u hu hu'
    rw [abs_lt]
    have h := Real.cos_nonneg_of_mem_Icc (show u ∈ Set.Icc (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos], hu'⟩)
    exact ⟨by linarith, cos_lt_one hu (by linarith [pi_pos])⟩
  let F : ℝ → ℝ := fun u => Real.cos (n*u) - a * Real.cos u ^ n
  have sign : ∀ j, a ≤ j → j ≤ n/2 → 0 < (-1:ℝ)^j * F (g j) := by
    intro j hj hj'
    unfold F
    rw [show (n:ℝ)*g j = j * π by unfold g; field_simp, Real.cos_nat_mul_pi]
    apply grid_sign
    rcases Nat.eq_zero_or_pos a with h | h
    · simp [h]
    · have hp : 0 < g j := g0 ▸ gm (lt_of_lt_of_le h hj)
      rw [show a = 1 by omega, Nat.cast_one, one_mul, abs_pow]
      exact pow_lt_one₀ (abs_nonneg _) (hv _ hp ((gm.monotone hj').trans gd)) hn.ne'
  have ev (u : ℝ) (hc : Real.cos u ≠ 0) :
      F u = (B n - C (a:ℝ)).eval (point u) * Real.cos u ^ n := by
    simp only [F, eval_sub, eval_C, sub_mul, (section_eval n hc).1]
  have hne : B n - C (a:ℝ) ≠ 0 := by
    intro h
    rcases Nat.eq_zero_or_pos a with h' | h'
    · simpa [h'] using congrArg (fun P : ℝ[X] => P.eval 0) h
    · have he := sign 1 ha (by have := ha' (by omega); omega)
      have hg := (gm.monotone (show 1 ≤ n/2 by have := ha' (by omega); omega)).trans gd
      rcases lt_or_eq_of_le hg with hlt | heq
      · have hc := Real.cos_pos_of_mem_Ioo (show g 1 ∈ Set.Ioo (-(π/2)) (π/2) from
          ⟨by linarith [gm (show 0 < 1 by decide), pi_pos], hlt⟩)
        rw [ev _ hc.ne', h] at he
        simp at he
      · have hs : (B n).eval 1 = a := by
          have := congrArg (fun P : ℝ[X] => P.eval 1) h
          simpa [sub_eq_zero] using this
        have hn2 : n = 2 := by
          have hg1 : (n:ℝ)*g 1 = π := by unfold g; push_cast; field_simp
          rw [heq] at hg1
          have : (n:ℝ) = 2 := by
            apply mul_right_cancel₀ pi_pos.ne'
            linarith
          exact_mod_cast this
        simp [hn2, B_succ, O_succ, show a = 1 by omega] at hs
  have hd : (B n - C (a:ℝ)).natDegree ≤ n/2 :=
    (natDegree_sub_le _ _).trans (max_le (B_deg n).1 (by simp))
  refine oscillation hne hd ha (by intro h; simp [h]) g gm g0.ge gd F
    (by unfold F; fun_prop) sign ?_
  intro u hu he
  have hc := Real.cos_pos_of_mem_Ioo (show u ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [hu.1, pi_pos], hu.2⟩)
  rw [ev _ hc.ne'] at he
  exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hc.ne')

theorem good_odd (n c : ℕ) (hn : c < n) (hc : c ≤ 2) :
    Good (O n - C (c : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc' : (c:ℝ) < n := by exact_mod_cast hn
  have hne : O n - C (c : ℝ) ≠ 0 := by
    intro h
    have := congrArg (fun P : ℝ[X] => P.eval 0) h
    simp [hc'.ne', sub_eq_zero] at this
  have hd : (O n - C (c:ℝ)).natDegree ≤ (n-1)/2 :=
    (natDegree_sub_le _ _).trans (max_le (B_deg n).2 (by simp))
  by_cases hn3 : n < 3
  · apply good_of_grid (d := 0) hne (by omega) (fun _ => 0)
    · exact Function.injective_of_subsingleton _
    · exact fun _ => le_rfl
    · exact fun i => Fin.elim0 i
  let g : ℕ → ℝ := fun j => (j * π + π/2) / n
  have gm : StrictMono g := fun i j h =>
    div_lt_div_of_pos_right (add_lt_add_left (mul_lt_mul_of_pos_right
      (show (i:ℝ) < j by exact_mod_cast h) pi_pos) _) hn'
  have gd : g ((n-1)/2) ≤ π/2 := by
    have hh : (((n-1)/2 : ℕ) : ℝ) * 2 + 1 ≤ n := by
      exact_mod_cast (show (n-1)/2 * 2 + 1 ≤ n by omega)
    unfold g
    rw [div_le_div_iff₀ hn' (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_right hh pi_pos.le]
  have g0 : 0 < g 0 := by unfold g; positivity
  let F : ℝ → ℝ := fun u => Real.sin (n*u) - c * Real.sin u * Real.cos u ^ (n-1)
  refine oscillation (a := 0) hne hd (by decide) (by simp) g gm g0.le gd F
    (by unfold F; fun_prop) ?_ ?_
  · intro j _ hj
    unfold F
    rw [show (n:ℝ)*g j = j * π + π/2 by unfold g; field_simp,
      Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    apply grid_sign
    have hp := lt_of_lt_of_le g0 (gm.monotone (Nat.zero_le j))
    have hq := (gm.monotone hj).trans gd
    have hsin := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])
    have hcos := Real.cos_nonneg_of_mem_Icc (show g j ∈ Set.Icc (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos], hq⟩)
    have hlt := cos_lt_one hp (by linarith [pi_pos])
    have hal : c * Real.sin (g j) * Real.cos (g j) ≤ 1 := by
      have hh : (c:ℝ) ≤ 2 := by exact_mod_cast hc
      have : 2 * Real.sin (g j) * Real.cos (g j) ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (g j), sq_nonneg (Real.sin (g j) - Real.cos (g j))]
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh hsin.le) hcos) this
    rw [abs_of_nonneg (by positivity), show n-1 = 1+(n-2) by omega, pow_add, pow_one, ← mul_assoc]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hal)
      (pow_lt_one₀ hcos hlt (by omega))
  · intro u hu he
    have hco := Real.cos_pos_of_mem_Ioo (show u ∈ Set.Ioo (-(π/2)) (π/2) from
      ⟨by linarith [hu.1, pi_pos], hu.2⟩)
    have hsi := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, pi_pos])
    have eq := (section_eval n hco.ne').2
    rw [Real.tan_eq_sin_div_cos, show Real.cos u ^ n = Real.cos u ^ (n-1) * Real.cos u by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at eq
    unfold F at he
    rw [← eq, sub_eq_zero] at he
    rw [eval_sub, eval_C, sub_eq_zero]
    field_simp at he
    exact he

end
end GesselZhuang
