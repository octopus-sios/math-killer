import Conjectures.GesselZhuang.Rays
import Conjectures.GesselZhuang.Mode

/-!
# Sign localization for the centered exponential filter

A direct substitute for the special-function zero localization
input. No claim is needed about the zeros away from these samples.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

theorem resonance_sign {r p j : ℕ} (hr : 3 ≤ r) (hp : p = 0 ∨ p = (r+1)/2) (hj : 2 ≤ j)
    {x : ℝ} (hx : 0 < x) (hs : x * sin (π/r) + (π/r) - p*(π/r) = j*π) :
    0 < (-1:ℝ)^j * resonance r p x := by
  let M := j*r+p-1
  have hr' : (0:ℝ) < r := by positivity
  have h : x * sin (π/r) = (M:ℝ) * (π/r) := by
    have hu : 1 ≤ j*r+p := by have := Nat.mul_le_mul_right r hj; omega
    unfold M
    rw [Nat.cast_sub hu, Nat.cast_one, Nat.cast_add, Nat.cast_mul]
    linarith [show (j:ℝ)*r*(π/r) = j*π by field_simp]
  by_cases hm : 4*M ≤ r^2
  · exact mode_sign hr (by omega) hj hx hm h
  have hl : (M:ℝ) ≤ x := by
    apply (mul_le_mul_iff_left₀ (show 0 < π/r by positivity)).mp
    rw [← h]
    exact mul_le_mul_of_nonneg_left (sin_le (by positivity)) hx.le
  exact rays_sign hr hp hj hl
    (by linarith [show (r:ℝ)^2 < 4*M by exact_mod_cast not_le.mp hm]) hs

end
end GesselZhuang.Joint
