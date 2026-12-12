import Conjectures.GesselZhuang.Resonance

/-!
# Cost of the deleted low mode at the phase samples
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

private theorem low_growth {r b : ℝ} (hb : 2*b+1 ≤ r) (hr : 0 ≤ r) :
    r * exp (3/4*b) < 8/5 * exp (3/5*r) := by
  have hh : r < 8/5 * exp (3/5*r - 3/4*b) := by
    rw [show (3:ℝ)/5*r - 3/4*b = 1+3/8+(3/5*r-3/4*b-11/8) by ring, exp_add, exp_add]
    have he := mul_le_mul (show (27:ℝ)/10 ≤ exp 1 by linarith [exp_one_gt_d9])
      (add_one_le_exp (3/8)) (by norm_num) (exp_pos _).le
    have hu : (9:ℝ)/40*r ≤ exp (3/5*r-3/4*b-11/8) := by
      linarith [add_one_le_exp (3/5*r-3/4*b-11/8)]
    have := mul_le_mul he hu (by positivity) (by positivity)
    by_cases h : r = 0
    · subst r; positivity
    linarith [lt_of_le_of_ne hr (Ne.symm h)]
  rw [exp_sub, ← mul_div_assoc, lt_div_iff₀ (exp_pos _)] at hh
  exact hh

private theorem low_many {r b : ℕ} (hr : 5 ≤ r) (hb : 2*b+1 ≤ r)
    {x : ℝ} (hx : 2*(r:ℝ) ≤ x) :
    r * eTerm x b < 8/5 * exp (x*cos (π/r)) := by
  have hr' : (5:ℝ) ≤ r := by exact_mod_cast hr
  have hx' : 0 ≤ x := by linarith
  have hc : 4/5 ≤ cos (π/r) := by
    apply le_trans _ (cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (show π/5 ≤ π by linarith [pi_pos]) (by gcongr))
    rw [cos_pi_div_five]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have h2 : (2:ℝ) ≤ exp (3/4) := by
    rw [show (3:ℝ)/4 = (8:ℕ)*(3/32:ℝ) by norm_num, exp_nat_mul]
    exact le_trans (by norm_num : (2:ℝ) ≤ (3/32+1)^8)
      (pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _)
  have he : eTerm x b ≤ exp (3/4*b) * exp (x/2) := by
    rw [mul_comm (3/4:ℝ), exp_nat_mul,
      show eTerm x b = 2^b * ((x/2)^b / (b.factorial:ℝ)) by
        unfold eTerm
        rw [div_pow]
        field_simp]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) h2 _)
      (pow_div_factorial_le_exp _ (by positivity) b) (by positivity) (by positivity)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg r))
  rw [← mul_assoc]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (low_growth (show 2*(b:ℝ)+1 ≤ r by exact_mod_cast hb) (Nat.cast_nonneg _)) (exp_pos _))
  rw [mul_assoc, ← exp_add]
  gcongr
  linarith [mul_le_mul_of_nonneg_left hc hx']

private theorem low_few {r : ℕ} (hr : 3 ≤ r) (hu : r ≤ 4)
    {x : ℝ} (hx : 7 ≤ x) :
    r * eTerm x 1 < 8/5 * exp (x*cos (π/r)) := by
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hu' : (r:ℝ) ≤ 4 := by exact_mod_cast hu
  have hc : 1/2 ≤ cos (π/r) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [pi_pos]) (by gcongr)
  have he : 19 ≤ exp 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283)
      exp_one_gt_d9.le 3
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, exp_nat_mul]
    linarith
  have h : x/2 - 2 ≤ exp (x*cos (π/r)-3) := by
    linarith [add_one_le_exp (x*cos (π/r)-3),
      mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ x)]
  have hh := mul_le_mul he h (by linarith) (exp_pos _).le
  rw [← exp_add, show 3+(x*cos (π/r)-3) = x*cos (π/r) by ring] at hh
  simp [eTerm]
  nlinarith

theorem low_bound {r j : ℕ} (hr : 3 ≤ r) (hj : 2 ≤ j) {p : ℕ}
    (hp : p = 0 ∨ p = (r+1)/2) {x : ℝ} (hM : ((j*r+p-1:ℕ):ℝ) ≤ x) :
    |r * lowMode p x| < 8/5 * exp (x*cos (π/r)) := by
  rcases hp with rfl | rfl
  · simp only [lowMode, ite_true, mul_zero, abs_zero]
    positivity
  have hh := Nat.mul_le_mul_right r hj
  have hx : 2*(r:ℝ)+1 ≤ x :=
    le_trans (by exact_mod_cast (show 2*r+1 ≤ j*r+(r+1)/2-1 by omega)) hM
  rw [lowMode, ite_eq_right (by omega), abs_of_pos
    (mul_pos (by positivity) (eTerm_pos (by linarith) _))]
  by_cases hu : 5 ≤ r
  · exact low_many hu (by omega) (by linarith)
  rw [show (r+1)/2-1 = 1 by omega]
  exact low_few hr (by omega) (by linarith [show (3:ℝ) ≤ r by exact_mod_cast hr])

end
end GesselZhuang.Joint
