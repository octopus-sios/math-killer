import Conjectures.GesselZhuang.Orbit
import Conjectures.GesselZhuang.Gain

/-!
# Absolute bounds for individual poles

All non-principal rays in the first mixed rows lie in the closed
left half-plane. For the one-letter alphabet we additionally retain
the exponential decay of the Cayley transform on the negative axis.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real

theorem denom_sq (w : ℂ) : ‖1-w‖^2 = 1 - 2*w.re + ‖w‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

theorem numer_sq (w : ℂ) : ‖1+w‖^2 = 1 + 2*w.re + ‖w‖^2 := by
  simpa [sub_eq_add_neg, mul_neg] using denom_sq (-w)

def pref (s : ℕ) (L : Bool) (v d : ℝ) :=
  1/v^(if L then s/2 else 0) * (if (!decide (s%2 = 0)) && L then 1/d else 2*v/d^2)

def order (s : ℕ) (L : Bool) (m : ℕ) :=
  if (!decide (s%2 = 0)) && L then m+1 else m

theorem pref_pos (s : ℕ) (L : Bool) {v d : ℝ} (hv : 0 < v) (hd : 0 < d) :
    0 < pref s L v d := by
  unfold pref
  split_ifs <;> positivity

theorem spike_norm (m : ℕ) (L : Bool) (s : ℕ) (w : ℂ) :
    ‖spike m L s w‖ =
      pref s L ‖w‖ ‖1-w‖ * ‖cayley w‖^order s L m := by
  unfold spike term pref order
  split_ifs <;> simp only [norm_div, norm_mul, norm_one, norm_pow, Complex.norm_ofNat] <;> ring

theorem spike_bound (m : ℕ) (L : Bool) (s : ℕ) {w : ℂ} {v d : ℝ}
    (hw : ‖w‖ = v) (hre : w.re ≤ 0) (hd : 0 < d) (hle : d^2 ≤ 1 + v^2) :
    |(spike m L s w).re| ≤ pref s L v d := by
  have hv : 0 ≤ v := by rw [← hw]; exact norm_nonneg _
  have hd' : d ≤ ‖1-w‖ := by
    have hh := denom_sq w
    rw [hw] at hh
    nlinarith [norm_nonneg (1-w)]
  have hc : ‖cayley w‖ ≤ 1 := by
    rw [cayley, norm_div, div_le_iff₀ (hd.trans_le hd'), one_mul]
    nlinarith [numer_sq w, denom_sq w, norm_nonneg (1-w)]
  apply (Complex.abs_re_le_norm _).trans
  rw [spike_norm, hw]
  apply le_trans (mul_le_of_le_one_right _ (pow_le_one₀ (norm_nonneg _) hc))
  · unfold pref
    split_ifs <;> gcongr
  · unfold pref
    split_ifs <;> positivity

def lowerTwo (L : Bool) (v : ℝ) :=
  (if L then 2 else 2*v) / (1+v^2)

theorem H_two_bound (m : ℕ) (L : Bool) {v : ℝ} (hv : 0 < v) :
    |H m L 2 (v^2)| ≤ lowerTwo L v := by
  rw [H_two_eq m L hv]
  have hd : 0 < 1+v^2 := by positivity
  apply (spike_bound m L 2 (norm_ray hv.le (π/2)) (by simp)
    (Real.sqrt_pos.mpr hd) (Real.sq_sqrt hd.le).le).trans
  cases L <;> norm_num [lowerTwo, pref, Real.sq_sqrt hd.le]
  field_simp
  norm_num

private theorem decay {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    ‖cayley (-x)‖ ≤ (exp (2*x))⁻¹ := by
  have he : cayley (-x) = Complex.ofReal ((1-x)/(1+x)) := by
    simp [cayley, sub_eq_add_neg]
  rw [he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr h1) (by positivity))]
  rcases h1.eq_or_lt with rfl | hl
  · simp; positivity
  have hp : 0 < 1-x := by linarith
  have h := Real.exp_le_exp.mpr (log_ratio hx.le hl)
  rw [Real.exp_log (by positivity)] at h
  rw [← inv_div (1+x) (1-x)]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr h

def lowerOne (m : ℕ) (L : Bool) (v : ℝ) :=
  (if L then 1/(1+v^3) else 2*v^3/(1+v^3)^2) / exp (1.6*((m+1:ℝ)*v)*v^2)

theorem H_one_bound {m : ℕ} (hm : 4 ≤ m) (L : Bool) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    |H m L 1 (v^3)| ≤ lowerOne m L v := by
  have h0 := pow_pos hv 3
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have ho : (m:ℝ) ≤ (order 1 L m : ℝ) := by
    cases L <;> simp [order]
  have hdec : ‖cayley (-(v^3 : ℝ))‖^order 1 L m ≤ (exp (1.6*((m+1:ℝ)*v)*v^2))⁻¹ := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (decay h0 (pow_le_one₀ hv.le hv1)) _).trans
    rw [inv_pow, ← Real.exp_nat_mul, inv_le_inv₀ (by positivity) (by positivity), Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right ho h0.le, mul_le_mul_of_nonneg_right hm' h0.le]
  rw [H_one_eq m L h0]
  apply (Complex.abs_re_le_norm _).trans
  have hd : ‖1-(-(v^3 : ℝ) : ℂ)‖ = 1+v^3 := by
    rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [spike_norm, hd, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0,
    lowerOne]
  conv_rhs => rw [div_eq_mul_inv]
  have he : pref 1 L (v^3) (1+v^3) =
      (if L then 1/(1+v^3) else 2*v^3/(1+v^3)^2) := by
    cases L <;> simp [pref]
  rw [← he]
  exact mul_le_mul_of_nonneg_left hdec (pref_pos _ _ h0 (by positivity)).le

end
end GesselZhuang.Joint
