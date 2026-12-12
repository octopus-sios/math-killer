import Conjectures.GesselZhuang.Pair

/-!
# Comparing the actual filter with the two principal terms

First control the non-principal rays in H itself. Then insert the
two lower kernels, allowing every coefficient in the first mixed
rows (including both signs for the coefficient of H₁).
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Set

def loss (r : ℕ) : ℝ := if r = 3 then 1/2 else 1

theorem pair_remainder (m : ℕ) (L : Bool) {r : ℕ} (hr : r = 3 ∨ r = 4)
    {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    |H m L r (v^r) - amp r L v * rho r v ^ order r L m * cos (phase m L r v)| ≤
      amp r L v * loss r := by
  have hd : distPole r v ^ 2 ≤ 1 + v^2 := by
    rw [pole_sq hv.1.le]
    linarith [mul_nonneg (cos_range hr).1 hv.1.le]
  have ha : (spike m L r (principal r v)).re =
      cos (phase m L r v) * (pref r L v (distPole r v) * rho r v ^ order r L m) := by
    rw [principal_polar m L hr hv, ray_re]
  have hb (w : ℂ) (hw : ‖w‖ = v) (hu : w.re ≤ 0) :=
    abs_le.mp (spike_bound m L r hw hu (dist_pos hr hv) hd)
  apply abs_le.mpr
  rcases hr with rfl | rfl
  · have hh := H_three_eq m L hv.1
    have hu := hb (-v) (by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv.1])
      (by simp [hv.1.le])
    norm_num only [principal, Nat.cast_ofNat] at ha
    norm_num [amp, loss]
    constructor <;> linarith only [hu.1, hu.2, ha, hh]
  · have hh := H_four_eq m L hv.1
    have hc : cos (3*(π/4)) ≤ 0 := by
      rw [show (3:ℝ)*(π/4) = π - π/4 by ring, Real.cos_pi_sub]
      exact neg_nonpos.mpr (by simpa using (cos_range (r := 4) (Or.inr rfl)).1)
    have hu := hb _ (norm_ray hv.1.le (3*(π/4))) (by
      rw [ray_re]
      exact mul_nonpos_of_nonpos_of_nonneg hc hv.1.le)
    norm_num only [principal, Nat.cast_ofNat] at ha
    norm_num [amp, loss]
    constructor <;> linarith only [hu.1, hu.2, ha, hh]

def cap (L : Bool) : ℝ := if L then 2 else 4

private theorem peak_cost (m : ℕ) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    amp 3 false v * loss 3 + cap false * lowerTwo false (v*√v) +
      (2.2*(m+1:ℝ)) * lowerOne m false v =
      amp 3 false v * peakErr v ((m+1:ℝ)*v) := by
  have h := pole_sq hv.1.le 3
  norm_num [Real.cos_pi_div_three] at h
  have he : distPole 3 v ^ 2 = 1-v+v^2 := by linarith
  have hp := dist_pos (r := 3) (Or.inl rfl) hv
  have hd : 0 < 1-v+v^2 := he ▸ sq_pos_of_pos hp
  have hv0 := hv.1
  have hv' : (v*√v)^2 = v^3 := by rw [mul_pow, Real.sq_sqrt hv0.le]; ring
  norm_num [amp, pref, loss, cap, lowerTwo, lowerOne, peakErr, hv', he]
  field_simp
  ring

private theorem left_cost (m : ℕ) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    amp 3 true v * loss 3 + cap true * lowerTwo true (v*√v) +
      (2.2*(m+1:ℝ)) * lowerOne m true v =
      amp 3 true v * leftErr v ((m+1:ℝ)*v) := by
  have h := pole_sq hv.1.le 3
  norm_num [Real.cos_pi_div_three] at h
  have he : distPole 3 v ^ 2 = 1-v+v^2 := by linarith
  have hp := dist_pos (r := 3) (Or.inl rfl) hv
  have hv0 := hv.1
  have hv' : (v*√v)^2 = v^3 := by rw [mul_pow, Real.sq_sqrt hv0.le]; ring
  norm_num [amp, pref, loss, cap, lowerTwo, lowerOne, leftErr, hv',
    ← he, Real.sqrt_sq hp.le]
  field_simp
  ring

private theorem fourth_cost (m : ℕ) (L : Bool) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    amp 4 L v * loss 4 + 2*(m+1:ℝ) * lowerTwo L (v^2) ≤
      amp 4 L v * fourthErr v ((m+1:ℝ)*v) := by
  have h := pole_sq hv.1.le 4
  norm_num [Real.cos_pi_div_four] at h
  have hc : 1.414 ≤ √2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2:ℝ)]
  have he : distPole 4 v ^ 2 ≤ 1-1.414*v+v^2 := by
    linarith [mul_le_mul_of_nonneg_right hc hv.1.le]
  have hp := dist_pos (r := 4) (Or.inr rfl) hv
  have hv0 := hv.1
  apply le_trans (b := amp 4 L v * (1 + 4*(distPole 4 v^2)/(1+v^4)*((m+1:ℝ)*v)))
  · have hv' : (v^2)^2 = v^4 := by ring
    cases L
    · norm_num [amp, pref, loss, lowerTwo, hv']
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hv.2
        (show 0 ≤ distPole 4 v ^ 2 * v^2 * (m+1:ℝ) by positivity)]
    · norm_num [amp, pref, loss, lowerTwo, hv']
      field_simp
      exact le_of_eq (by ring)
  · have hpos := amp_pos (r := 4) (Or.inr rfl) L hv
    unfold fourthErr
    gcongr

def combo (m : ℕ) (L : Bool) (r : ℕ) (a b x : ℝ) :=
  H m L r x - a * H m L 2 x + b * H m L 1 x

theorem third_remainder {m : ℕ} (hm : 4 ≤ m) (L : Bool)
    {a b v : ℝ} (ha : |a| ≤ cap L) (hb : |b| ≤ 2.2*(m+1:ℝ)) (hv : v ∈ Ioc (0:ℝ) 1) :
    |combo m L 3 a b (v^3) - amp 3 L v * rho 3 v ^ order 3 L m * cos (phase m L 3 v)| ≤
      amp 3 L v * errBound 3 L v ((m+1:ℝ)*v) := by
  have hv0 := hv.1
  have h2 := H_two_bound m L (v := v*√v) (by positivity)
  rw [show (v*√v)^2 = v^3 by rw [mul_pow, Real.sq_sqrt hv0.le]; ring] at h2
  have h1 := H_one_bound hm L hv.1 hv.2
  have u2 := mul_le_mul ha h2 (abs_nonneg _) ((abs_nonneg a).trans ha)
  have u1 := mul_le_mul hb h1 (abs_nonneg _) ((abs_nonneg b).trans hb)
  rw [← abs_mul] at u2 u1
  have u3 := pair_remainder m L (r := 3) (Or.inl rfl) hv
  have he : amp 3 L v * loss 3 + cap L * lowerTwo L (v*√v) +
      (2.2*(m+1:ℝ)) * lowerOne m L v = amp 3 L v * errBound 3 L v ((m+1:ℝ)*v) := by
    cases L
    · exact peak_cost m hv
    · exact left_cost m hv
  rw [← he, combo]
  have ⟨hl,hu⟩ := abs_le.mp u3
  have ⟨hl',hu'⟩ := abs_le.mp u2
  have ⟨hl'',hu''⟩ := abs_le.mp u1
  exact abs_le.mpr ⟨by linarith only [hl,hu',hl''], by linarith only [hu,hl',hu'']⟩

theorem fourth_remainder (m : ℕ) (L : Bool) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    |combo m L 4 (2*(m+1:ℝ)) 0 (v^4) -
      amp 4 L v * rho 4 v ^ order 4 L m * cos (phase m L 4 v)| ≤
      amp 4 L v * errBound 4 L v ((m+1:ℝ)*v) := by
  apply le_trans _ (fourth_cost m L hv)
  have h2 := H_two_bound m L (pow_pos hv.1 2)
  rw [show (v^2)^2 = v^4 by ring] at h2
  have u2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*(m+1:ℝ) by positivity)
  rw [← abs_of_nonneg (show 0 ≤ 2*(m+1:ℝ) by positivity), ← abs_mul,
    abs_of_nonneg (show 0 ≤ 2*(m+1:ℝ) by positivity)] at u2
  have ⟨hl,hu⟩ := abs_le.mp (pair_remainder m L (r := 4) (Or.inr rfl) hv)
  have ⟨hl',hu'⟩ := abs_le.mp u2
  rw [combo, zero_mul, add_zero]
  exact abs_le.mpr ⟨by linarith only [hl,hu'], by linarith only [hu,hl']⟩

end
end GesselZhuang.Joint
