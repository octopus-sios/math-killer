import Conjectures.GesselZhuang.GeneralPhase

/-!
# Principal pair and phase endpoints at arbitrary index
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

open Set

private theorem cos_interval {r : ℕ} (hr : 3 ≤ r) :
    0 ≤ cos (π/r) ∧ cos (π/r) < 1 := by
  obtain ⟨h,h',h''⟩ := angular_gap hr
  exact ⟨h.trans h'.le, h''⟩

theorem fullPhase_cont {r : ℕ} (hr : 3 ≤ r) (m : ℕ) (L : Bool) :
    ContinuousOn (fullPhase m L r) (Icc 0 1) := by
  obtain ⟨h,h'⟩ := cos_interval hr
  have hc {c : ℝ} (hc : c < 1) : ContinuousOn (arm c (sin (π/r))) (Icc 0 1) := by
    intro x hx
    have hu : 1 - c*x ≠ 0 := by
      by_cases hh : x = 0
      · simp [hh]
      have hp := lt_of_le_of_ne hx.1 (Ne.symm hh)
      linarith [mul_lt_mul_of_pos_right hc hp, hx.2]
    exact (show ContinuousAt (fun v => arctan (sin (π/r)*v/(1-c*v))) x by
      fun_prop (disch := assumption)).continuousWithinAt
  have ht : ContinuousOn (mainAngle r) (Icc 0 1) := (hc h').add (hc (by linarith))
  have he : ContinuousOn (phaseError r L) (Icc 0 1) := by
    unfold phaseError
    dsimp only
    split
    · exact hc h'
    exact (continuousOn_const.mul (hc h')).sub ht
  exact ((continuousOn_const.mul ht).add he).add continuousOn_const

theorem fullPhase_start {r : ℕ} (hr : 3 ≤ r) (m : ℕ) (L : Bool) :
    fullPhase m L r 0 < 2*π := by
  simpa [fullPhase, phaseError, mainAngle, angle, arm] using offset_lt hr L

theorem fullPhase_end {r : ℕ} (hr : 3 ≤ r) (m : ℕ) (L : Bool) :
    fullPhase m L r 1 = (m+1+(!L).toNat : ℝ)*π/2 := by
  have hp : (0:ℝ) < r := by positivity
  have hh : π / (r:ℝ) < π := by
    rw [div_lt_iff₀ hp]
    nlinarith [show (3:ℝ) ≤ r by exact_mod_cast hr, pi_pos]
  obtain ⟨he,hf⟩ := half_angles (by positivity) hh
  simp only [fullPhase, phaseError, mainAngle, offset, he, hf, poleRank]
  have hu : (r:ℝ)*(π/r) = π := by field_simp
  cases L
  · simp
    ring
  by_cases h : r%2 = 0
  · have hb : 2*(((r+1)/2:ℕ):ℝ) = r := by
      exact_mod_cast (show 2*((r+1)/2) = r by omega)
    simp [h]
    linarith [congrArg (fun z : ℝ => z*(π/r)) hb]
  have hb : 2*(((r+1)/2:ℕ):ℝ) = r+1 := by
    exact_mod_cast (show 2*((r+1)/2) = r+1 by omega)
  simp [h]
  linarith [congrArg (fun z : ℝ => z*(π/r)) hb]

theorem full_polar (m : ℕ) (L : Bool) {r : ℕ} (hr : 3 ≤ r)
    {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    spike m L r (principal r v) = ray (pref r L v (distPole r v) * rho r v ^ order r L m)
      (fullPhase m L r v) := by
  obtain ⟨ha,hb⟩ := ray_polar hv (cos_interval hr)
  have he : (1:ℂ) = ray 1 0 := by simp [ray]
  have ht : (2:ℂ) = ray 2 0 := by simp [ray]
  change 1-principal r v = ray (distPole r v) _ at ha
  change cayley (principal r v) = ray (rho r v) _ at hb
  unfold spike term
  rw [ha, hb]
  conv_lhs => lhs; lhs; rw [he]
  simp only [show principal r v = ray v (π/r) from rfl, ht, ray_pow, ray_mul, ray_div]
  cases L
  · simp [pref, order, fullPhase, phaseError, mainAngle, offset, poleRank,
      ray_mul]
    congr 1 <;> ring
  by_cases h : r%2 = 0
  · simp [pref, order, fullPhase, phaseError, mainAngle, offset, poleRank,
      ray_mul, h, show (r+1)/2=r/2 by omega]
    congr 1 <;> ring
  simp [pref, order, fullPhase, phaseError, mainAngle, offset, poleRank,
    ray_mul, h, show (r+1)/2=r/2+1 by omega]
  congr 1 <;> ring

theorem pair_direction {r : ℕ} (hr : 3 ≤ r) (m : ℕ) (L : Bool)
    {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) {j : ℕ} (hs : fullPhase m L r v = j*π) :
    let z := spike m L r (principal r v)
    0 < ‖z‖ ∧ (-1:ℝ)^j * z.re = ‖z‖ := by
  obtain ⟨h,h'⟩ := cos_interval hr
  have hd : 0 < distPole r v := by
    apply lt_of_lt_of_le _ (Complex.re_le_norm _)
    rw [Complex.sub_re, Complex.one_re, principal, ray_re]
    linarith [mul_lt_mul_of_pos_right h' hv.1, hv.2]
  have hrho : 0 < rho r v := by
    rw [rho, cayley, norm_div]
    refine div_pos (lt_of_lt_of_le ?_ (Complex.re_le_norm _)) hd
    rw [Complex.add_re, Complex.one_re, principal, ray_re]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h hv.1.le)
  have hp := mul_pos (pref_pos r L hv.1 hd) (pow_pos hrho (order r L m))
  dsimp only
  rw [full_polar m L hr hv, norm_ray hp.le]
  refine ⟨hp, ?_⟩
  rw [ray, turn_sample _ j hs, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_left_comm, ← mul_pow]
  simp

end
end GesselZhuang.Joint
