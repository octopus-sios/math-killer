import Conjectures.GesselZhuang.Low

/-!
# Dominance by the two exterior rays

When 4x ≥ r², the i-th ray, numbered from the nearer endpoint,
loses at least 2i in the exponent. Charge a geometric tail on
each side of the finite orbit.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

open scoped ComplexConjugate

private theorem angular_loss {r i : ℕ} (hr : 3 ≤ r) (hi : 2*i+1 ≤ r)
    {x : ℝ} (hx : (r:ℝ)^2 ≤ 4*x) :
    x*cos ((1+2*i:ℝ)*(π/r)) ≤ x*cos (π/r)-2*i := by
  let t := π/r
  have hr' : 0 < (r:ℝ) := by positivity
  have hi' : 2*(i:ℝ)+1 ≤ r := by exact_mod_cast hi
  have ht : 0 < t := by unfold t; positivity
  have he : (r:ℝ)*t = π := by unfold t; field_simp
  have h : 2*(i:ℝ)*t+t ≤ π := by linarith [mul_le_mul_of_nonneg_right hi' ht.le]
  have ha : 2*(i:ℝ)/r ≤ sin (i*t) := by
    apply le_trans _ (mul_le_sin (by positivity) (show (i:ℝ)*t ≤ π/2 by linarith))
    unfold t
    exact le_of_eq (by field_simp)
  have hb : sin (i*t) ≤ sin ((i+1)*t) := by
    have hu : i*t ∈ Set.Icc (-(π/2)) (π/2) := by
      constructor <;> nlinarith [pi_pos, Nat.cast_nonneg (α := ℝ) i]
    by_cases h' : (i+1:ℝ)*t ≤ π/2
    · exact strictMonoOn_sin.monotoneOn hu ⟨by linarith [hu.1], h'⟩ (by linarith)
    rw [← sin_pi_sub ((i+1)*t)]
    exact strictMonoOn_sin.monotoneOn hu ⟨by linarith [hu.1], by linarith⟩ (by linarith)
  have hm := mul_le_mul (ha.trans hb) ha (by positivity) ((show 0 ≤ 2*(i:ℝ)/r by positivity).trans
      (ha.trans hb))
  have heq : cos t - cos ((1+2*i:ℝ)*t) = 2*sin ((i+1)*t)*sin (i*t) := by
    rw [cos_sub_cos, show (t + (1+2*i)*t)/2 = (i+1)*t by ring,
      show (t - (1+2*i)*t)/2 = -(i*t) by ring, sin_neg]
    ring
  have hy : 2*(i:ℝ) ≤ x*(cos t-cos ((1+2*i:ℝ)*t)) := by
    rw [heq, mul_assoc]
    have hn : 0 ≤ x := by nlinarith
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
      (show (0:ℝ) ≤ 2 by norm_num)) hn)
    have hsq : (i:ℝ) ≤ (i:ℝ)^2 := by
      exact_mod_cast (show i ≤ i^2 by cases i <;> simp [sq])
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (i:ℝ)),
      mul_le_mul_of_nonneg_right hsq (sq_nonneg (r:ℝ))]
  change x * cos ((1+2*i:ℝ)*t) ≤ x * cos t - 2*i
  linarith

private theorem wave_abs {r i p : ℕ} (hr : 3 ≤ r) (hi : 2*i+1 ≤ r)
    {x : ℝ} (hx : (r:ℝ)^2 ≤ 4*x) :
    |(wave p x (oddRay r i)).re| ≤ exp (x*cos (π/r)) * (1/6)^i := by
  apply (Complex.abs_re_le_norm _).trans
  simp only [wave, norm_mul, norm_div, norm_pow, oddRay, norm_turn, one_pow, div_one, one_mul,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, turn_re]
  apply le_trans (exp_le_exp.mpr (angular_loss hr hi hx))
  rw [show x*cos (π/r)-2*i = x*cos (π/r)+i*(-2) by ring, exp_add, exp_nat_mul]
  have hh : 6 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_gt_d9]
  rw [exp_neg, ← one_div]
  gcongr

private theorem wave_reflect {r i : ℕ} (hi : i < r) (p : ℕ) (x : ℝ) :
    (wave p x (oddRay r (r-1-i))).re = (wave p x (oddRay r i)).re := by
  have hr : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have he : oddRay r (r-1-i) = conj (oddRay r i) := by
    unfold oddRay
    rw [Nat.cast_sub (by omega : i ≤ r-1), Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_one, show (1+2*((r:ℝ)-1-i))*(π/r) = π+π + -((1+2*i)*(π/r))
        by field_simp; ring, turn_add, turn_add, turn_pi, turn_neg]
    simp
  rw [he, show wave p x (conj (oddRay r i)) = conj (wave p x (oddRay r i)) by
    simp only [wave, map_mul, map_div₀, map_pow, ← Complex.exp_conj,
      Complex.conj_ofReal], Complex.conj_re]

private theorem wave_main {x : ℝ} {r p j : ℕ}
    (hs : x * sin (π/r) + (π/r) - p*(π/r) = j*π) :
    (-1:ℝ)^j * (wave p x (oddRay r 0)).re = exp (x*cos (π/r)) := by
  let t := π/r
  have he : Complex.exp ((x:ℂ)*turn t) =
      (exp (x*cos t) : ℂ) * turn (x*sin t) := by
    apply Complex.ext <;>
      simp only [Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, turn_re, turn_im, zero_mul, sub_zero, add_zero]
  have hw : wave p x (oddRay r 0) = (exp (x*cos t) : ℂ) * ↑((-1:ℝ)^j) := by
    have hu : oddRay r 0 = turn t := by simp [oddRay, t]
    rw [wave, hu, he, turn_pow, ← turn_sample _ j hs]
    change _ = _ * turn (x*sin t + t - p*t)
    rw [turn_sub, turn_add]
    ring
  rw [hw, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, mul_left_comm, ← mul_pow]
  simp [t]

private theorem ray_total {x : ℝ} {r p j : ℕ} (hr : 3 ≤ r) (hx : (r:ℝ)^2 ≤ 4*x)
    (hs : x * sin (π/r) + (π/r) - p*(π/r) = j*π) :
    8/5 * exp (x*cos (π/r)) ≤
      (-1:ℝ)^j * ∑ i ∈ range r, (wave p x (oddRay r i)).re := by
  let E := exp (x*cos (π/r))
  let f (i : ℕ) := (-1:ℝ)^j * (wave p x (oddRay r i)).re
  let q (i : ℕ) := E*(1/6)^i
  have hE : 0 < E := exp_pos _
  have hq (i : ℕ) : 0 ≤ q i := by unfold q; positivity
  have h0 : f 0 = E := wave_main hs
  have h1 : f (r-1) = E := by
    simpa [f, E, wave_reflect (show 0 < r by omega) p x] using
      (show f (r-1-0) = E by unfold f; rw [wave_reflect (by omega : 0 < r)]; exact h0)
  have he (i : ℕ) (hi : i ∈ range r) :
      (if 0 = i then 2*E else 0) + (if r-1 = i then 2*E else 0) -
        (q i + q (r-1-i)) ≤ f i := by
    by_cases hz : 0 = i
    · subst i
      rw [h0, ite_eq_left rfl, ite_eq_right (by omega), Nat.sub_zero, show q 0 = E by simp [q]]
      linarith [hq (r-1)]
    by_cases hl : r-1 = i
    · subst i
      rw [h1, ite_eq_left rfl, ite_eq_right hz, Nat.sub_self, show q 0 = E by simp [q]]
      linarith [hq (r-1)]
    rw [ite_eq_right hz, ite_eq_right hl, zero_add, zero_sub]
    apply (neg_le_neg _).trans (neg_abs_le (f i))
    unfold f
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    by_cases h : 2*i+1 ≤ r
    · exact (wave_abs hr h hx).trans (le_add_of_nonneg_right (hq _))
    have hi' := mem_range.mp hi
    rw [← wave_reflect hi']
    exact (wave_abs hr (by omega) hx).trans (le_add_of_nonneg_left (hq _))
  have hh := sum_le_sum he
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_range_reflect,
    sum_ite_eq, sum_ite_eq, ite_eq_left (mem_range.mpr (by omega : 0 < r)),
    ite_eq_left (mem_range.mpr (by omega : r-1 < r))] at hh
  have hg : (∑ i ∈ range r, q i) ≤ E*(6/5) := by
    unfold q
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hE.le
    linarith [geom_sum_mul (1/6:ℝ) r, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/6) r]
  rw [mul_sum]
  change 8/5 * E ≤ ∑ i ∈ range r, f i
  linarith only [hh, hg]

theorem rays_sign {r p j : ℕ} (hr : 3 ≤ r) (hp : p = 0 ∨ p = (r+1)/2) (hj : 2 ≤ j)
    {x : ℝ} (hM : ((j*r+p-1:ℕ):ℝ) ≤ x) (hx : (r:ℝ)^2 ≤ 4*x)
    (hs : x * sin (π/r) + (π/r) - p*(π/r) = j*π) :
    0 < (-1:ℝ)^j * resonance r p x := by
  have hl := low_bound hr hj hp hM
  have hu : (-1:ℝ)^j * (r * lowMode p x) < 8/5 * exp (x*cos (π/r)) := by
    apply lt_of_le_of_lt (le_abs_self _)
    simpa [abs_mul, abs_pow] using hl
  have hr' : 0 < (r:ℝ) := by positivity
  rw [resonance, mul_sub, ← mul_div_assoc, sub_pos, lt_div_iff₀ hr']
  linarith only [hu, ray_total hr hx hs]

end
end GesselZhuang.Joint
