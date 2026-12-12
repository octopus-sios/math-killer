import Conjectures.GesselZhuang.Magnitudes

/-!
# Centering the lower kernels near zero

Use the positive expansion of the cleared polynomial instead of
a contour estimate. On the negative axis, each monomial of positive
degree gains at least x/u compared to the evaluation at u. The
constant monomial requires a separate denominator comparison.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Polynomial Finset

private theorem centered_monomial (N k : ℕ) {x u : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u)
    (hu : 0 < u) (hu' : u < 1) :
    |(-x)^k / (1+x)^N - (0:ℝ)^k| ≤ (x/u) * (u^k / (1-u)^N) := by
  have hd := sub_pos.mpr hu'
  have hxp : 0 < 1+x := by positivity
  cases k with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, abs_of_nonpos (by
      rw [sub_nonpos, div_le_iff₀ (by positivity), one_mul]
      exact one_le_pow₀ (by linarith))]
    have h₁ : 1 + (N:ℝ)*(-x) ≤ 1/(1+x)^N := by
      apply (one_add_mul_le_pow (by linarith : -2 ≤ -x) N).trans
      rw [one_div, ← inv_pow]
      simp only [← one_div (1+x)]
      exact pow_le_pow_left₀ (by linarith) ((le_div_iff₀ hxp).mpr (by nlinarith)) N
    have h₂ : (N:ℝ)*u ≤ 1/(1-u)^N := by
      have hh := one_add_mul_le_pow (by linarith : -2 ≤ u) N
      refine le_trans (by linarith : (N:ℝ)*u ≤ (1+u)^N) ?_
      rw [one_div, ← inv_pow]
      rw [← one_div (1-u)]
      exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hd).mpr (by nlinarith)) N
    have ht := mul_le_mul_of_nonneg_left h₂ (div_nonneg hx hu.le)
    rw [show x/u * ((N:ℝ)*u) = (N:ℝ)*x by field_simp] at ht
    linarith
  | succ k =>
    rw [zero_pow (by omega : k+1 ≠ 0), sub_zero, abs_div, abs_pow, abs_neg, abs_of_nonneg hx,
      abs_of_pos (pow_pos hxp _), ← mul_div_assoc, pow_succ, pow_succ,
      show x/u * (u^k*u) = u^k*x by field_simp]
    gcongr
    linarith

private theorem sum_quot {ι : Type} (S : Finset ι) (f : ι → ℝ) (a : ℝ) :
    (∑ i ∈ S, f i) / a = ∑ i ∈ S, f i / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem H_center (m : ℕ) (L : Bool) (s : ℕ) {x u : ℝ}
    (hx : 0 ≤ x) (hxu : x ≤ u) (hu : 0 < u) (hu' : u < 1) :
    |H m L s x - H m L s 0| ≤ (x/u) * H m L s (-u) := by
  simp only [H, K, finite_expansion, eval_finsetSum, eval_mul, eval_C,
    neg_zero, neg_neg, add_zero, one_pow, div_one, ← sub_eq_add_neg, sum_quot,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  rw [← weight_eq p]
  simp only [mul_div_assoc, ← mul_sub, abs_mul]
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  rw [mul_left_comm (x/u)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [Labels.numerator, eval_finsetSum, eval_pow, eval_X, sum_quot,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun _ _ =>
    centered_monomial _ _ hx hxu hu hu'))

/-- A radius of order 1/n suffices, even if the radius for the leading
alphabet is much larger. -/
private theorem circle_bound (m : ℕ) (L : Bool) (s : ℕ) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/2) (hm : (m+1:ℝ)*t ≤ 1)
    {w : ℂ} (hw : ‖w‖ = t) :
    ‖spike m L s w‖ ≤ pref s L t (1/2) * exp 4 := by
  have hl : 1-t ≤ ‖1-w‖ := by simpa [hw] using norm_sub_norm_le (1:ℂ) w
  have hp : (1:ℝ)/2 ≤ ‖1-w‖ := by linarith
  have hu : ‖1+w‖ ≤ 1+t := by simpa [hw] using norm_add_le (1:ℂ) w
  have hc : ‖cayley w‖ ≤ exp (4*t) := by
    rw [cayley, norm_div]
    refine le_trans (div_le_div₀ (by positivity) hu (by linarith : 0 < 1-t) hl) ?_
    apply le_trans _ (Real.add_one_le_exp _)
    rw [div_le_iff₀ (by linarith : 0 < 1-t)]
    nlinarith
  have ho : (order s L m : ℝ) ≤ m+1 := by unfold order; split <;> simp
  rw [spike_norm, hw]
  refine mul_le_mul ?_ ?_ (by positivity) (pref_pos s L ht (by norm_num)).le
  · unfold pref
    split_ifs <;> gcongr
  · apply (pow_le_pow_left₀ (norm_nonneg _) hc _).trans
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right ho ht.le]

theorem H_positive_bound (m : ℕ) (L : Bool) {s : ℕ} (hs : 0 < s) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/2) (hm : (m+1:ℝ)*t ≤ 1) :
    |H m L s (-(t^s))| ≤ pref s L t (1/2) * exp 4 := by
  let b := decide (s%2 = 0)
  let ζ := turn (2*(π/s))
  have he : size b (s/2) = s := by
    unfold b size
    by_cases h : s%2 = 0 <;> simp [h] <;> omega
  have hζ : IsPrimitiveRoot ζ s := turn_primitive s hs
  have hζ' : IsPrimitiveRoot ζ (size b (s/2)) := he.symm ▸ hζ
  have hz : 1-t^s ≠ 0 := (sub_pos.mpr (pow_lt_one₀ ht.le (by linarith) hs.ne')).ne'
  have hf := finite_filter m b (s/2) (!L) (w := (t:ℂ)) hζ' (by exact_mod_cast ht.ne')
    (by omega) hz (by rw [he, Complex.ofReal_pow])
  rw [he] at hf
  have hi : Complex.ofReal (s * H m L s (-(t^s))) =
      ∑ i ∈ range s, spike m L s (t*ζ^i) := by
    have hu : (1 - (↑(t^s) : ℂ))^(m+2) ≠ 0 := by
      apply pow_ne_zero
      exact_mod_cast hz
    unfold H K
    rw [neg_neg, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_div,
      ← mul_div_assoc, ← sub_eq_add_neg, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_one, hf, mul_div_cancel_left₀ _ hu]
    refine Finset.sum_congr rfl ?_
    intro i _
    cases L <;> simp [spike, shift, extra, b]
  have hs' : (0:ℝ) < s := by positivity
  apply (mul_le_mul_iff_right₀ hs').mp
  have hn := congrArg norm hi
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hs'] at hn
  rw [hn]
  apply (norm_sum_le _ _).trans
  conv_rhs => lhs; rw [← card_range s]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply sum_le_sum
  intro i _
  exact circle_bound m L s ht ht' hm (by
    simp [norm_pow, hζ.norm'_eq_one hs.ne', Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht])

theorem small_filter_bound (m : ℕ) (L : Bool) {s : ℕ} (hs : 0 < s) {x t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/2) (hm : (m+1:ℝ)*t ≤ 1) (hx : 0 ≤ x) (hxt : x ≤ t^s) :
    |H m L s x| ≤ pref s L t (1/2) * exp 4 := by
  apply le_trans _ ((le_abs_self _).trans (H_positive_bound m L hs ht ht' hm))
  simp only [H, K, finite_expansion, eval_finsetSum, eval_mul, eval_C,
    neg_neg, ← sub_eq_add_neg, sum_quot]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  rw [← weight_eq p, mul_div_assoc, mul_div_assoc, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [Labels.numerator, eval_finsetSum, eval_pow, eval_X, sum_quot]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_div, abs_pow, abs_neg, abs_of_nonneg hx, abs_of_pos (by positivity)]
  have hu : 0 < 1-t^s := sub_pos.mpr (pow_lt_one₀ ht.le (by linarith) hs.ne')
  gcongr
  linarith [pow_pos ht s]

theorem centered_filter_bound (m : ℕ) (L : Bool) {s : ℕ} (hs : 0 < s) {x t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/2) (hm : (m+1:ℝ)*t ≤ 1) (hx : 0 ≤ x) (hxt : x ≤ t^s) :
    |H m L s x - H m L s 0| ≤ (x/t^s) * (pref s L t (1/2) * exp 4) :=
  (H_center m L s hx hxt (pow_pos ht s) (pow_lt_one₀ ht.le (by linarith) hs.ne')).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (H_positive_bound m L hs ht ht' hm))
      (by positivity))

end
end GesselZhuang.Joint
