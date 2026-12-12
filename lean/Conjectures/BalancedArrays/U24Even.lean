import Conjectures.BalancedArrays.U24Shell
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.Deriv

/-! Pairing the two signs of the sine product before estimating the
error in a complex power. No global branch of an argument is needed. -/
namespace BalancedArrays.U24.Shell
noncomputable section
open Real Finset

private theorem variations (z w : ℂ) (n : ℕ) :
    ‖(z+w)^n+(z-w)^n-2*z^n‖ ≤ (‖z‖+‖w‖)^n+(‖z‖-‖w‖)^n-2*‖z‖^n ∧
    ‖(z+w)^n-(z-w)^n‖ ≤ (‖z‖+‖w‖)^n-(‖z‖-‖w‖)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    simp only [pow_succ]
    constructor
    · rw [show (z+w)^n*(z+w)+(z-w)^n*(z-w)-2*(z^n*z) =
        ((z+w)^n+(z-w)^n-2*z^n)*z + ((z+w)^n-(z-w)^n)*w by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      apply le_trans (add_le_add (mul_le_mul_of_nonneg_right ih.1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right ih.2 (norm_nonneg _)))
      exact le_of_eq (by ring)
    rw [show (z+w)^n*(z+w)-(z-w)^n*(z-w) =
      ((z+w)^n-(z-w)^n)*z + (((z+w)^n+(z-w)^n-2*z^n)+2*z^n)*w by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have h := (norm_add_le ((z+w)^n+(z-w)^n-2*z^n) (2*z^n)).trans
      (add_le_add_left ih.1 _)
    rw [norm_mul,norm_pow,Complex.norm_ofNat] at h
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_right ih.2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    exact le_of_eq (by ring)

theorem cancellation {z w : ℂ} {n : ℕ} (h : ‖w‖ ≤ ‖z‖) (hz : 0 < ‖z‖) :
    ‖(z+w)^n+(z-w)^n-2*z^n‖ ≤ 2*‖z‖^n*(cosh (n*(‖w‖/‖z‖))-1) := by
  have E {v : ℝ} (hv : 0 ≤ ‖z‖+v) :
      (‖z‖+v)^n ≤ ‖z‖^n * exp (n*(v/‖z‖)) := by
    rw [exp_nat_mul,← mul_pow]
    apply pow_le_pow_left₀ hv
    have H := mul_le_mul_of_nonneg_left (add_one_le_exp (v/‖z‖)) hz.le
    rwa [mul_add,mul_div_cancel₀ _ hz.ne',mul_one,add_comm v] at H
  have hp := E (v:=‖w‖) (by positivity)
  have hm := E (v:= -‖w‖) (by linarith)
  rw [← sub_eq_add_neg,neg_div,mul_neg] at hm
  apply (variations z w n).1.trans
  rw [Real.cosh_eq]
  linarith


theorem scale_cosh {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) :
    cosh (s*t)-1 ≤ s^2*(cosh t-1) := by
  have hh : sinh (s*(t/2)) ≤ s*sinh (t/2) := by
    have convexOn_sinh : ConvexOn ℝ (Set.Ici 0) sinh := by
      apply convexOn_of_deriv2_nonneg' (convex_Ici _) differentiable_sinh.differentiableOn
      · rw [Real.deriv_sinh]; exact differentiable_cosh.differentiableOn
      intro x hx
      simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,Real.deriv_sinh,Real.deriv_cosh,sinh_nonneg_iff] using (show 0 ≤ x from hx)
    have H := convexOn_sinh.2 (show t/2 ∈ Set.Ici (0:ℝ) from by change 0 ≤ t/2; positivity)
      (Set.self_mem_Ici (a:=(0:ℝ))) hs (sub_nonneg.mpr hs') (show s+(1-s)=1 by ring)
    simpa [smul_eq_mul] using H
  have h (u : ℝ) : cosh u - 1 = 2*sinh (u/2)^2 := by
    nlinarith [cosh_two_mul (u/2),cosh_sq_sub_sinh_sq (u/2),
      show cosh (2*(u/2)) = cosh u by rw [mul_div_cancel₀ _ (by norm_num)]]
  rw [h,h t,mul_div_assoc]
  have h' := pow_le_pow_left₀ (sinh_nonneg_iff.mpr (by positivity)) hh 2
  linarith

theorem cosh_local {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 105/100) :
    cosh t - 1 ≤ 63/100*t^2 := by
  have he : exp (105/100) ≤ 29/10 := by
    rw [show (105:ℝ)/100=1+1/20 by norm_num,Real.exp_add]
    have h := Real.add_one_le_exp (-(1/20))
    rw [exp_neg] at h
    have H := (le_inv_comm₀ (by norm_num) (exp_pos _)).mp h
    exact (mul_le_mul Real.exp_one_lt_d9.le H (exp_pos _).le (by norm_num)).trans (by norm_num)
  have he' : exp (-(105/100)) ≤ 2/5 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [Real.exp_one_gt_d9,Real.exp_le_exp.mpr (show (1:ℝ) ≤ 105/100 by norm_num)]
  have h : cosh (105/100)-1 ≤ 65/100 := by rw [cosh_eq]; linarith
  have H := scale_cosh (s:=t/(105/100)) (by positivity)
    (by linarith) (by norm_num : (0:ℝ) ≤ 105/100)
  rw [div_mul_cancel₀ _ (by norm_num)] at H
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (t/(105/100))),sq_nonneg t]

theorem signed_average {n : ℕ} (hn : 81 ≤ n) {z w : ℂ} {b v : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 19/10) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hz : 955/1000 ≤ ‖z‖) (hw : n*‖w‖ ≤ 145/1000*b^3*Real.sqrt v) :
    ‖(z+w)^n+(z-w)^n-2*z^n‖ ≤ 2*‖z‖^n*(v*bend b) := by
  have h : 0 < ‖z‖ := by linarith
  have hn' : (81:ℝ) ≤ n := by exact_mod_cast hn
  have he : n*‖w‖ ≤ 1 := by
    apply hw.trans
    have hs : Real.sqrt v ≤ 1 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num,by linarith⟩
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hb' 3)
      (by norm_num : (0:ℝ) ≤ 145/1000)) hs (by positivity) (by positivity)).trans (by norm_num)
  have h₀ : ‖w‖ ≤ ‖z‖ := by nlinarith [norm_nonneg w]
  apply (cancellation h₀ h).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hx : n*(‖w‖/‖z‖) ≤ 152/1000*b^3*Real.sqrt v := by
    rw [← mul_div_assoc,div_le_iff₀ h]
    nlinarith only [hw, mul_le_mul_of_nonneg_left hz (show 0 ≤ b^3*Real.sqrt v by positivity),
      show 0 ≤ b^3*Real.sqrt v by positivity]
  have h' : (n:ℝ)*(‖w‖/‖z‖) ≤ 105/100 := by
    rw [← mul_div_assoc,div_le_iff₀ h];linarith
  apply (cosh_local (by positivity) h').trans
  have H := pow_le_pow_left₀ (by positivity) hx 2
  rw [mul_pow _ (Real.sqrt v),Real.sq_sqrt hv] at H
  unfold bend
  linarith [show 0 ≤ v*b^6 by positivity]


theorem attenuation {s t x e a : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hx : exp (-x) ≤ e) (ht : exp (|t|-x) ≤ a) :
    (exp (-(x+s*t))+exp (-(x-s*t)))/2 ≤ e + s^2/2*a := by
  have h : cosh (s*t)-1 ≤ s^2*(exp |t|/2) := by
    have H := scale_cosh hs hs' (abs_nonneg t)
    rw [← abs_of_nonneg hs,← abs_mul,cosh_abs,abs_of_nonneg hs] at H
    apply H.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [cosh_eq]
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg t))]
  rw [sub_eq_add_neg, exp_add] at ht
  rw [show -(x+s*t) = -x+ -(s*t) by ring, show -(x-s*t) = -x+s*t by ring,exp_add,exp_add]
  have H := mul_le_mul_of_nonneg_left h (exp_pos (-x)).le
  rw [cosh_eq] at H
  linarith only [H,hx,mul_le_mul_of_nonneg_left ht (sq_nonneg s)]

theorem norm_step {z : ℂ} {n : ℕ} {d : ℝ} (hd : ‖z‖^2 ≤ 1-2*d) :
    ‖z‖^n ≤ exp (-(n*d)) := by
  have h : ‖z‖ ≤ exp (-d) := by
    have h' : (exp (-d))^2 = exp (-(2*d)) := by rw [sq,← exp_add]; congr 1;ring
    nlinarith [exp_pos (-d),add_one_le_exp (-(2*d))]
  rw [← mul_neg,exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

theorem norm_center {n : ℕ} (hn : 81 ≤ n) {z : ℂ} {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 361/100) (hz : 1-y/n ≤ z.re) :
    exp (-(41/40*y)) ≤ ‖z‖^n := by
  have hn' : (81:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  let t := y/n
  have h : 0 ≤ t := by unfold t; positivity
  have h' : t ≤ 45/1000 := (div_le_iff₀ hp).mpr (by linarith)
  have he : exp (-(41/40*t)) ≤ 1-t := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have H : 1+41/40*t+(41/40*t)^2/2 ≤ exp (41/40*t) := by
      have H := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 41/40*t) 3
      norm_num [Finset.sum_range_succ,Nat.factorial] at H
      linarith
    have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ 1-t by linarith)
    linarith [mul_le_mul_of_nonneg_right h' h,mul_le_mul_of_nonneg_right h' (sq_nonneg t)]
  have he' : exp (-(41/40*t)) ≤ ‖z‖ := he.trans (hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  rw [show -(41/40*y) = n*(-(41/40*t)) by unfold t; field_simp, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le he' _

end
end BalancedArrays.U24.Shell
