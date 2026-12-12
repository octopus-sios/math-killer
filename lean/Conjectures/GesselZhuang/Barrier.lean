import Conjectures.GesselZhuang.Scaled

/-!
# An exponential margin at large scaled radii

At y = (m+1)v retain half the rate from angular separation. This
pays for the change of exponent between even and odd alphabets
and dominates any polynomial in y, even when y grows very slowly.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real

def radiusLimit (r : ℕ) := 2 / √(1-cos (π/r)^2)

theorem radius_window {r : ℕ} (hr : 3 ≤ r) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    0 < distPole r v ∧ distPole r v ≤ 2 ∧
    exp (rate r * v) ≤ rho r v ∧ rho r v ≤ radiusLimit r := by
  obtain ⟨hC,hg,hc⟩ := angular_gap hr
  have hc' := hC.trans hg.le
  have hd : 0 < √(1-cos (π/r)^2) := Real.sqrt_pos.mpr (by nlinarith)
  have he : √(1-cos (π/r)^2) ≤ distPole r v := by
    refine sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [pole_sq hv.le]
    linarith [sq_nonneg (v-cos (π/r))]
  have hh : ‖principal r v‖ = v := norm_ray hv.le _
  have hn : 0 < rho r v := by
    rw [rho, cayley, norm_div]
    refine div_pos (lt_of_lt_of_le ?_ (Complex.re_le_norm _)) (hd.trans_le he)
    rw [Complex.add_re, Complex.one_re, principal, ray_re]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc' hv.le)
  refine ⟨hd.trans_le he, ?_, ?_, ?_⟩
  · have := norm_sub_le (1:ℂ) (principal r v)
    rw [norm_one, hh] at this
    exact this.trans (by linarith)
  · apply le_trans _ (exp_log hn).le
    rw [Real.exp_le_exp]
    apply le_trans _ (rho_growth hn hv.le hc' hc (rho_sq hv.le r))
    rw [le_div_iff₀ (by positivity)]
    have hs : 1+v^2 ≤ 2 := by nlinarith
    have hu : rate r ≤ cos (π/r) := by unfold rate; linarith
    have hp := rate_pos hr
    linarith only [mul_le_mul_of_nonneg_right hu hv.le,
      mul_le_mul_of_nonneg_left hs (mul_nonneg hp.le hv.le)]
  · rw [rho, cayley, norm_div, radiusLimit]
    refine div_le_div₀ (by norm_num) ?_ hd he
    have := norm_add_le (1:ℂ) (principal r v)
    rw [norm_one, hh] at this
    linarith

def fade (r : ℕ) (y : ℝ) := exp (-(rate r / 2 * y))

theorem power_window {m r : ℕ} (hm : 1 ≤ m) (hr : 3 ≤ r) (s : ℕ) (L : Bool)
    {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    let W := rho r v ^ order r L m * fade r ((m+1:ℝ)*v)
    1 ≤ W ∧ (rho r v * exp (-rate r * v))^order s L m ≤ radiusLimit r * W := by
  intro W
  obtain ⟨_,_,hl,hu⟩ := radius_window hr hv hv1
  have hp := rate_pos hr
  have hρ := (one_le_exp (mul_nonneg hp.le hv.le)).trans hl
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ho (j : ℕ) : m ≤ order j L m ∧ order j L m ≤ m+1 := by
    unfold order
    split <;> omega
  have ht (j : ℕ) : rate r / 2 * ((m+1:ℝ)*v) ≤ (order j L m:ℝ)*(rate r*v) := by
    have hi : (m:ℝ) ≤ order j L m := by exact_mod_cast (ho j).1
    linarith only [mul_le_mul_of_nonneg_right (show (m+1:ℝ)/2 ≤ order j L m by linarith)
      (mul_nonneg hp.le hv.le)]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exp_pos _).le hl (order r L m)) (show 0 ≤ fade r ((m+1:ℝ)*v) from (exp_pos _).le))
    rw [← Real.exp_nat_mul, fade, ← Real.exp_add]
    exact one_le_exp (by linarith [ht r])
  · rw [mul_pow]
    unfold W
    rw [← mul_assoc]
    have hn : 0 ≤ rho r v := norm_nonneg _
    apply mul_le_mul _ _ (by positivity) (mul_nonneg (hn.trans hu) (by positivity))
    · have h := pow_le_pow_right₀ hρ (show order s L m ≤ order r L m + 1 from
        (ho s).2.trans (Nat.add_le_add_right (ho r).1 _))
      rw [pow_succ'] at h
      exact h.trans (mul_le_mul_of_nonneg_right hu (by positivity))
    · rw [← Real.exp_nat_mul, fade, Real.exp_le_exp]
      linarith only [ht s]

theorem pair_scale {r : ℕ} (hr : 3 ≤ r) (m : ℕ) (L : Bool)
    {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hy : 2 ≤ (m+1:ℝ)*v) :
    (m+1:ℝ)^poleRank r L ≤
      ((m+1:ℝ)*v)^poleRank r L * ((m+1:ℝ) * pref r L v (distPole r v)) := by
  obtain ⟨hd,h2,_⟩ := radius_window hr hv hv1
  let d := distPole r v
  have hh : 1 ≤ (m+1:ℝ)*v * (if (!decide (r%2 = 0)) && L then 1/d else 2/d^2) := by
    split
    · rw [← mul_div_assoc, le_div_iff₀ hd]
      linarith
    · rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hd)]
      nlinarith
  rw [mul_assoc, ← pref_rank r L hv] at hh
  rw [mul_pow]
  convert le_mul_of_one_le_right (pow_nonneg (show (0:ℝ) ≤ m+1 by positivity)
    (poleRank r L)) hh using 1
  unfold d
  ring

theorem small_scaled {m : ℕ} (hm : 1 ≤ m) (L : Bool) {s r : ℕ}
    (hs : 0 < s) (hr : s < r) {v : ℝ} (hv : 0 ≤ v) (hy : 1 ≤ (m+1:ℝ)*v)
    (hsmall : v^r ≤ (1/(m+1:ℝ))^s) :
    (m+1:ℝ)^((r-s)/2+1) * |H m L s (v^r)| ≤
      16 * exp 4 * ((m+1:ℝ)*v)^r * (m+1:ℝ)^poleRank r L := by
  let n := (m+1:ℝ)
  let a := H m L s (v^r)
  let b := H m L s 0
  let e := (r-s)/2
  have hn : 1 ≤ n := by unfold n; simp
  have hh : n^e*(n*|a-b|) ≤ n^(e+1)*(n*|a-b|) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by omega)) (by unfold n; positivity)
  have ht := hh.trans (centered_scaled hm L hs hr hv hsmall)
  have hu := constant_scaled hm L hs hr.le
  have hw := mul_le_mul_of_nonneg_left (one_le_pow₀ hy (n := r))
    (show 0 ≤ 8*exp 4*(m+1:ℝ)^poleRank r L by positivity)
  have htri : |a| ≤ |a-b|+|b| := by simpa using abs_sub_le a b 0
  rw [pow_succ]
  linarith only [ht,hu,hw, mul_le_mul_of_nonneg_left htri
    (show 0 ≤ n^e*n by unfold n; positivity)]

end
end GesselZhuang.Joint
