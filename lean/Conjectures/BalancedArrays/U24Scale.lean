import Conjectures.BalancedArrays.U24Upper

/-! Scale on the middle interval, and the coefficient of the
quartic error in the angular decay. -/
namespace BalancedArrays.U24.Shell
noncomputable section
open Real Finset

def den (u : ℝ) := 1+8*u+32*u^2+96*u^3+144*u^4
def jac (u : ℝ) := 1+8*u+28*u^2+48*u^3
def mix (u : ℝ) := 1/4 + 8*u*(4/9) + 28*u^2*(7/12) + 48*u^3*(2/3)
def slope (u : ℝ) := 2*u*jac u / den u
def skew (u : ℝ) := (1+4*u+4*u^2)/jac u

structure Band (n : ℕ) (u : ℝ) : Prop where
  height : 81 ≤ n
  pos : 0 < u
  hi : u ≤ 15/4
  lo : 728/100+79/10*u ≤ n*u

variable {n : ℕ} {u : ℝ}

theorem band (hn : 81 ≤ n) (hu : 0 < u) (hu' : u ≤ 15/4)
    (ht : 165 ≤ Real.sqrt 2 * u *(16*n-127)) : Band n u := by
  have hh : (81:ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt 2 ≤ 1415/1000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hu.le)
    (show (0:ℝ) ≤ 16*n-127 by linarith)
  exact ⟨hn,hu,hu',by linarith⟩

theorem den_pos (hu : 0 < u) : 0 < den u := by unfold den; positivity
theorem jac_pos (hu : 0 < u) : 0 < jac u := by unfold jac; positivity
theorem slope_pos (hu : 0 < u) : 0 < slope u := by unfold slope jac den; positivity

theorem slope_lt (hu : 0 < u) : slope u < 2/3 := by
  rw [slope,div_lt_iff₀ (den_pos hu)]
  unfold jac den
  linarith [sq_nonneg u, pow_pos hu 3]

theorem skew_mem (hu : 0 < u) : 0 ≤ skew u ∧ skew u ≤ 1 := by
  rw [skew,div_le_iff₀ (jac_pos hu)]
  unfold jac
  exact ⟨by positivity,by linarith [sq_nonneg u,pow_pos hu 3]⟩

private theorem scale_lo (h : Band n u) (hu : u ≤ 1/10) :
    29/2 * den u ≤ n*(2*u*jac u) ∧
    40*mix u*den u ≤ n*(2*u*jac u)*jac u := by
  have h₀ := h.pos
  have h₁ : 2*(728/100+79/10*u)*jac u ≤ n*(2*u*jac u) := by
    linarith only [mul_le_mul_of_nonneg_right h.lo (jac_pos h₀).le]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (jac_pos h₀).le
  have hu' (k : ℕ) : u^(k+1) ≤ (1/10)^k*u := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le hu _) h₀.le
  unfold mix den jac at *
  constructor
  · linarith only [hu' 2,hu' 3,h₁,h₀,sq_nonneg u]
  linarith only [h₂,hu,hu' 1,hu' 2,hu' 3,hu' 4,hu' 5,hu' 6]

private theorem scale_hi (h : Band n u) (hu : 1/10 ≤ u) :
    29/2 * den u ≤ n*(2*u*jac u) ∧
    40*mix u*den u ≤ n*(2*u*jac u)*jac u := by
  have hh : (81:ℝ) ≤ n := by exact_mod_cast h.height
  have h₀ := h.pos
  have h₁ := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*u*jac u by unfold jac; positivity)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (jac_pos h₀).le
  unfold mix den jac at *
  constructor
  · linarith only [h₁,hu,pow_le_pow_left₀ (by norm_num) hu 2,pow_le_pow_left₀ (by norm_num) hu 3,
      pow_le_pow_left₀ (by norm_num) hu 4]
  linarith only [h₂,hu,mul_le_mul_of_nonneg_right hu h₀.le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hu 2) h₀.le,
      pow_le_pow_left₀ (by norm_num) hu 4,pow_le_pow_left₀ (by norm_num) hu 5,
      pow_le_pow_left₀ (by norm_num) hu 6,pow_le_pow_left₀ (by norm_num) hu 7]

theorem Band.bounds (h : Band n u) :
    29/2 ≤ n*slope u ∧ 40*mix u ≤ n*slope u*jac u := by
  rw [slope,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (den_pos h.pos),le_div_iff₀ (den_pos h.pos)]
  rcases le_total u (1/10) with hu|hu
  · exact scale_lo h hu
  exact scale_hi h hu

end
end BalancedArrays.U24.Shell
