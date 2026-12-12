import Conjectures.GesselZhuang.UnitAngle
import Conjectures.GesselZhuang.Filter
import Conjectures.GesselZhuang.Mixed

/-!
# Real-part filter at negative arguments

Include the entire orbit, even for the last sample with v = 1.
-/

namespace GesselZhuang.Joint
noncomputable section
open Real Finset
open scoped ComplexConjugate

def ray (v x : ℝ) : ℂ := v * turn x

@[simp] theorem ray_re (v x : ℝ) : (ray v x).re = cos x * v := by
  simp [ray, mul_comm]

@[simp] theorem ray_im (v x : ℝ) : (ray v x).im = sin x * v := by
  simp [ray, mul_comm]

theorem norm_ray {v : ℝ} (hv : 0 ≤ v) (x : ℝ) : ‖ray v x‖ = v := by
  simp [ray, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]

def H (m : ℕ) (L : Bool) (s : ℕ) (x : ℝ) : ℝ :=
  (K m L s).eval (-x) / (1+x)^(m+2)

def spike (m : ℕ) (L : Bool) (s : ℕ) (w : ℂ) : ℂ :=
  1/w^(if L then s/2 else 0) * term w m ((!decide (s%2 = 0)) && L)

theorem spike_conj (m : ℕ) (L : Bool) (s : ℕ) (w : ℂ) :
    (spike m L s (conj w)).re = (spike m L s w).re := by
  have he : spike m L s (conj w) = conj (spike m L s w) := by
    unfold spike term
    split_ifs <;> simp [cayley, map_ofNat]
  rw [he, Complex.conj_re]

theorem H_orbit (m : ℕ) (L : Bool) {s : ℕ} (hs : 0 < s) {v : ℝ} (hv : 0 < v) :
    s * H m L s (v^s) =
    ∑ i ∈ range s, (spike m L s (ray v ((1+2*i:ℝ)*(π/s)))).re := by
  let w := ray v (π/s)
  let ζ := turn (2*(π/s))
  let b := decide (s%2 = 0)
  have he : size b (s/2) = s := by
    unfold b size
    by_cases h : s%2 = 0 <;> simp [h] <;> omega
  have hζ : IsPrimitiveRoot ζ (size b (s/2)) := by rw [he]; exact turn_primitive s hs
  have hw : w ≠ 0 := by
    apply norm_pos_iff.mp
    unfold w
    rw [norm_ray hv.le]
    exact hv
  have hz : 1 - (-(v^s)) ≠ 0 := by rw [sub_neg_eq_add]; positivity
  have hp : (s:ℝ) ≠ 0 := by positivity
  have hroot : w^(size b (s/2)) = (↑(-(v^s)) : ℂ) := by
    rw [he, show w = (v:ℂ)*turn (π/s) from rfl, mul_pow, turn_pow,
      show (s:ℝ)*(π/s) = π by field_simp, turn_pi]
    push_cast
    ring
  have hf := finite_filter m b (s/2) (!L) hζ hw (by omega) hz hroot
  rw [he] at hf
  have heq : Complex.ofReal (s * H m L s (v^s)) =
      ∑ i ∈ range s, spike m L s (ray v ((1+2*i:ℝ)*(π/s))) := by
    have hu : (1 - (↑(-(v^s)) : ℂ))^(m+2) ≠ 0 := by
      apply pow_ne_zero
      exact_mod_cast hz
    unfold H K
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_div, ← mul_div_assoc,
      ← sub_neg_eq_add, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
      hf, mul_div_cancel_left₀ _ hu]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hi : w * ζ^i = ray v ((1+2*i:ℝ)*(π/s)) := by
      unfold w ζ ray
      rw [mul_assoc, turn_pow, ← turn_add]
      congr 2
      ring
    rw [hi]
    cases L <;> simp [spike, shift, extra, b]
  simpa only [Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re heq

private theorem orbit_end (v x : ℝ) :
    ray v (π + π + -x) = conj (ray v x) := by
  simp [ray, turn_add, turn_neg]

theorem H_one_eq (m : ℕ) (L : Bool) {v : ℝ} (hv : 0 < v) :
    H m L 1 v = (spike m L 1 (-v)).re := by
  simpa [sum_range_succ, ray] using H_orbit m L (s := 1) (by decide) hv

theorem H_two_eq (m : ℕ) (L : Bool) {v : ℝ} (hv : 0 < v) :
    H m L 2 (v^2) = (spike m L 2 (ray v (π/2))).re := by
  have h := H_orbit m L (s := 2) (by decide) hv
  simp only [sum_range_succ, sum_range_zero, zero_add] at h
  norm_num at h
  rw [show (3:ℝ)*(π/2) = π+π + -(π/2) by ring, orbit_end, spike_conj] at h
  linarith

theorem H_three_eq (m : ℕ) (L : Bool) {v : ℝ} (hv : 0 < v) :
    3 * H m L 3 (v^3) = 2 * (spike m L 3 (ray v (π/3))).re +
      (spike m L 3 (-v)).re := by
  have h := H_orbit m L (s := 3) (by decide) hv
  simp only [sum_range_succ, sum_range_zero, zero_add] at h
  norm_num at h
  rw [show (5:ℝ)*(π/3) = π+π + -(π/3) by ring, orbit_end, spike_conj,
    show (3:ℝ)*(π/3) = π by ring, show ray v π = -v by simp [ray]] at h
  linarith

theorem H_four_eq (m : ℕ) (L : Bool) {v : ℝ} (hv : 0 < v) :
    4 * H m L 4 (v^4) = 2 * (spike m L 4 (ray v (π/4))).re +
      2 * (spike m L 4 (ray v (3*(π/4)))).re := by
  have h := H_orbit m L (s := 4) (by decide) hv
  simp only [sum_range_succ, sum_range_zero, zero_add] at h
  norm_num at h
  rw [show (7:ℝ)*(π/4) = π+π + -(π/4) by ring, orbit_end, spike_conj,
    show (5:ℝ)*(π/4) = π+π + -(3*(π/4)) by ring, orbit_end, spike_conj] at h
  linarith

end
end GesselZhuang.Joint
