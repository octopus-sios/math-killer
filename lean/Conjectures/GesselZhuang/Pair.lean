import Conjectures.GesselZhuang.Magnitudes

/-!
# Phase and error of the principal pair

The real-valued kernel H includes the factor 1/r. The factor amp
includes both principal poles and this 1/r but not the power of ρ.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Set

def principal (r : ℕ) (v : ℝ) := ray v (π/r)
def distPole (r : ℕ) (v : ℝ) := ‖1-principal r v‖
def rho (r : ℕ) (v : ℝ) := ‖cayley (principal r v)‖
def amp (r : ℕ) (L : Bool) (v : ℝ) := 2 * pref r L v (distPole r v) / r

theorem cos_range {r : ℕ} (hr : r = 3 ∨ r = 4) :
    0 ≤ cos (π/r) ∧ cos (π/r) < 1 := by
  rcases hr with rfl | rfl
  · norm_num [Real.cos_pi_div_three]
  norm_num [Real.cos_pi_div_four]
  constructor
  · positivity
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem pole_sq {v : ℝ} (hv : 0 ≤ v) (r : ℕ) :
    distPole r v ^ 2 = 1 - 2*cos (π/r)*v + v^2 := by
  rw [distPole, denom_sq, principal, ray_re, norm_ray hv]
  ring

theorem dist_pos {r : ℕ} (hr : r = 3 ∨ r = 4) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    0 < distPole r v := by
  apply lt_of_lt_of_le _ (Complex.re_le_norm _)
  rw [Complex.sub_re, Complex.one_re, principal, ray_re]
  linarith [mul_lt_mul_of_pos_right (cos_range hr).2 hv.1, hv.2]

theorem amp_pos {r : ℕ} (hr : r = 3 ∨ r = 4) (L : Bool)
    {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) : 0 < amp r L v :=
  div_pos (mul_pos (by norm_num) (pref_pos _ _ hv.1 (dist_pos hr hv)))
    (Nat.cast_pos.mpr (by omega))

theorem rho_pos {r : ℕ} (hr : r = 3 ∨ r = 4) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    0 < rho r v := by
  rw [rho, cayley, norm_div]
  refine div_pos (lt_of_lt_of_le ?_ (Complex.re_le_norm _)) (dist_pos hr hv)
  rw [Complex.add_re, Complex.one_re, principal, ray_re]
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (cos_range hr).1 hv.1.le)

theorem rho_sq {v : ℝ} (hv : 0 ≤ v) (r : ℕ) :
    rho r v ^ 2 = (1+2*cos (π/r)*v+v^2)/(1-2*cos (π/r)*v+v^2) := by
  rw [rho, cayley, norm_div, div_pow, numer_sq, denom_sq, principal, ray_re, norm_ray hv]
  ring

theorem ray_polar {x v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1)
    (hx : 0 ≤ cos x ∧ cos x < 1) :
    1 - ray v x = ray ‖1-ray v x‖ (-arm (cos x) (sin x) v) ∧
    cayley (ray v x) = ray ‖cayley (ray v x)‖ (angle (cos x) (sin x) v) := by
  have ha : 1 - ray v x = ray ‖1-ray v x‖ (-arm (cos x) (sin x) v) := by
    have hh : 0 < (1-ray v x).re := by
      simp only [Complex.sub_re, Complex.one_re, ray_re]
      linarith [mul_lt_mul_of_pos_right hx.2 hv.1, hv.2]
    conv_rhs => rw [ray]
    simpa [arm, neg_div, ray_re, ray_im, Real.arctan_neg] using polar_right (1-ray v x) hh
  have hb : 1 + ray v x = ray ‖1+ray v x‖ (arm (-cos x) (sin x) v) := by
    have hh : 0 < (1+ray v x).re := by
      rw [Complex.add_re, Complex.one_re, ray_re]
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx.1 hv.1.le)
    conv_rhs => rw [ray]
    simpa [arm] using polar_right (1+ray v x) hh
  refine ⟨ha, ?_⟩
  rw [cayley, norm_div, angle]
  conv_rhs =>
    rw [ray, show ∀ a b : ℝ, a+b = b - -a by intros; ring, Complex.ofReal_div, turn_sub,
      div_mul_div_comm]
  exact congrArg₂ (· / ·) hb ha

theorem ray_mul (u x v y : ℝ) :
    ray u x * ray v y = ray (u*v) (x+y) := by
  simp only [ray, Complex.ofReal_mul, turn_add]
  ring

theorem ray_div (u x v y : ℝ) :
    ray u x / ray v y = ray (u/v) (x-y) := by
  simp only [ray, Complex.ofReal_div, turn_sub, div_mul_div_comm]

theorem ray_pow (u x : ℝ) (j : ℕ) :
    ray u x ^ j = ray (u^j) (j*x) := by
  simp only [ray, Complex.ofReal_pow, turn_pow, mul_pow]

theorem principal_polar (m : ℕ) (L : Bool) {r : ℕ} (hr : r = 3 ∨ r = 4)
    {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) :
    spike m L r (principal r v) = ray (pref r L v (distPole r v) * rho r v ^ order r L m)
      (phase m L r v) := by
  obtain ⟨ha,hb⟩ := ray_polar hv (cos_range hr)
  have he : (1:ℂ) = ray 1 0 := by simp [ray]
  have ht : (2:ℂ) = ray 2 0 := by simp [ray]
  change 1-principal r v = ray (distPole r v) _ at ha
  change cayley (principal r v) = ray (rho r v) _ at hb
  unfold spike term
  rw [ha, hb]
  conv_lhs => lhs; lhs; rw [he]
  simp only [show principal r v = ray v (π/r) from rfl, ht, ray_pow, ray_mul, ray_div]
  rcases hr with rfl | rfl <;> cases L <;>
    norm_num [pref, order, phase, ray_mul, ray_div, ray_pow] <;> congr 1 <;> ring

end
end GesselZhuang.Joint
