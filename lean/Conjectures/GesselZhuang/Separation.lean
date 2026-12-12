import Conjectures.GesselZhuang.Pair

/-!
# Uniform separation of all non-principal rays

For fixed r ≥ 3 the same explicit rate works for every smaller
alphabet and every radius q ≤ v ≤ 1, with no exception at q = 1.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real

def nextCos (r : ℕ) := cos (π/((r:ℝ)-1))
def rate (r : ℕ) := (cos (π/r) - nextCos r) / 4

theorem angular_gap {r : ℕ} (hr : 3 ≤ r) :
    0 ≤ nextCos r ∧ nextCos r < cos (π/r) ∧ cos (π/r) < 1 := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0:ℝ) < r-1 := by linarith
  have h : π / ((r:ℝ)-1) ≤ π/2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num)
    (by linarith)
  have he : π / (r:ℝ) < π/(r-1:ℝ) :=
    div_lt_div_of_pos_left pi_pos hp (by linarith)
  unfold nextCos
  refine ⟨cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, show 0 < π/(r-1:ℝ) by positivity], h⟩,
    cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) he, ?_⟩
  rw [← Real.cos_zero]
  exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) (by positivity)

theorem rate_pos {r : ℕ} (hr : 3 ≤ r) : 0 < rate r :=
  div_pos (sub_pos.mpr (angular_gap hr).2.1) (by norm_num)

theorem secondary_cos {r s i : ℕ} (hr : 3 ≤ r) (hs : s ≤ r) (hi : i < s)
    (h : s < r ∨ (0 < i ∧ i+1 < s)) :
    cos ((1+2*i:ℝ)*(π/s)) ≤ nextCos r := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0:ℝ) < r-1 := by linarith
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  let x := (1+2*i:ℝ)*(π/s)
  have aux (t : ℝ) (ht : (s:ℝ) ≤ t*(r-1:ℝ)) :
      π/(r-1:ℝ) ≤ t*(π/s) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hp hs']
    linarith [mul_le_mul_of_nonneg_left ht pi_pos.le]
  have hi' : (i:ℝ)+1 ≤ s := by exact_mod_cast (show i + 1 ≤ s by omega)
  have hu : (s:ℝ) ≤ r := by exact_mod_cast hs
  have hends : π/(r-1:ℝ) ≤ x ∧ π/(r-1:ℝ) ≤ 2*π-x := by
    unfold x
    rw [show 2*π-(1+2*i:ℝ)*(π/s) = (2*s-1-2*i:ℝ)*(π/s) by field_simp; ring]
    constructor <;> apply aux
    · rcases h with h | h
      · have : (s:ℝ)+1 ≤ r := by exact_mod_cast (show s+1 ≤ r by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) i]
      · have : (1:ℝ) ≤ i := by exact_mod_cast h.1
        nlinarith
    · rcases h with h | h
      · have : (s:ℝ)+1 ≤ r := by exact_mod_cast (show s+1 ≤ r by omega)
        linarith [mul_le_mul_of_nonneg_right hi' hp.le]
      · have : (i:ℝ)+2 ≤ s := by exact_mod_cast (show i+2 ≤ s by omega)
        linarith [mul_le_mul_of_nonneg_right this hp.le]
  change cos x ≤ cos (π/(r-1:ℝ))
  rcases le_total x π with hx | hx
  · exact cos_le_cos_of_nonneg_of_le_pi (by positivity) hx hends.1
  · rw [← Real.cos_two_pi_sub x]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hends.2

private theorem pole_lower {c : ℝ} (hc : 0 ≤ c) (hu : c < 1) (x : ℝ) :
    0 < 1-2*c*x+x^2 := by
  nlinarith [sq_nonneg (x-c)]

/-- A direct ratio comparison; in particular this needs no logarithm
at the real pole -1, where the numerator vanishes. -/
theorem cayley_gap {r : ℕ} (hr : 3 ≤ r) {q v : ℝ}
    (hq : 0 < q) (hqv : q ≤ v) (hv : v ≤ 1) {w : ℂ}
    (hw : ‖w‖ = q) (ht : w.re ≤ nextCos r * q) :
    ‖cayley w‖ ≤ rho r v * exp (-rate r * v) := by
  let c := cos (π/r)
  let C := nextCos r
  obtain ⟨hC,hCc,hc⟩ := angular_gap hr
  change 0 ≤ C at hC
  change C < c at hCc
  change c < 1 at hc
  have hc' := hC.trans hCc.le
  have hv0 := hq.trans_le hqv
  have hd := pole_lower hC (hCc.trans hc) v
  have hd' := pole_lower hc' hc v
  have hw' : 0 < 1 - 2*w.re + q^2 := by
    linarith [pole_lower hC (hCc.trans hc) q]
  have hl : ‖cayley w‖^2 ≤ (1+2*C*v+v^2)/(1-2*C*v+v^2) := by
    rw [cayley, norm_div, div_pow, numer_sq, denom_sq, hw, div_le_div_iff₀ hw' hd]
    have hpos : 0 ≤ 1-v*q := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ 1+v^2 by positivity),
      mul_nonneg (mul_nonneg hC (sub_nonneg.mpr hqv)) hpos]
  have hn : 1+2*C*v+v^2 ≤ (1+2*c*v+v^2) * exp (-rate r * v)^2 := by
    have hu : 1+2*c*v+v^2 ≤ 4 := by nlinarith
    rw [sq (exp _), ← Real.exp_add, show -rate r*v + -rate r*v = -((c-C)*v/2) by
      unfold rate c C; ring]
    have h := Real.add_one_le_exp (-((c-C)*v/2))
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 1+2*c*v+v^2 by positivity),
      mul_le_mul_of_nonneg_left hu (mul_nonneg (sub_nonneg.mpr hCc.le) hv0.le)]
  have hp : 0 ≤ rho r v := norm_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hp (exp_pos _).le)).mp
  rw [mul_pow, rho_sq hv0.le, div_mul_eq_mul_div]
  refine hl.trans (div_le_div₀ (by positivity) hn hd' ?_)
  linarith [mul_le_mul_of_nonneg_right hCc.le hv0.le]

end
end GesselZhuang.Joint
