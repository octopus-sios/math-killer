import Conjectures.BalancedArrays.U24Sample
import Conjectures.BalancedArrays.U24Phase

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! The even centre, the size of the odd perturbation, and its
cost in the two disk comparisons. -/

def offset (u H : ℝ) : ℂ := -4*ray u*Complex.I*H / peak u
def tilt (u : ℝ) := 122/100*skew u

lemma split_lift (u C Q H : ℝ) :
    lift u C Q H = lift u C Q 0 + offset u H ∧
    lift u C Q (-H) = lift u C Q 0 - offset u H := by
  simp only [lift,point,offset,Complex.ofReal_zero,Complex.ofReal_neg]
  constructor <;> ring

lemma lift_re (hu : 0 < u) (C Q : ℝ) :
    (1-(lift u C Q 0).re)*den u =
      2*u*((1+8*u+12*u^2)* (2*(1-C)) + (16*u^2+48*u^3)*Q) := by
  rw [lift,Complex.div_re,Complex.normSq_eq_norm_sq,peak_norm]
  have hD := den_pos hu
  field_simp
  simp [point,peak,ray,modeQ,pow_two,den]
  ring

lemma lift_im (hu : 0 < u) (C Q : ℝ) :
    -(lift u C Q 0).im = slope u * (((1-12*u^2)* (2*(1-C)) + (4*u+16*u^2)*Q)/jac u) := by
  rw [lift,Complex.div_im,Complex.normSq_eq_norm_sq,peak_norm,slope]
  have hD := den_pos hu
  have hJ := jac_pos hu
  field_simp
  simp [point,peak,ray,modeQ,pow_two]
  ring

lemma offset_abs (hu : 0 < u) (H : ℝ) :
    ‖offset u H‖ = 4*√2*u*|H|/‖peak u‖ := by
  have hh : ‖(1:ℂ)+Complex.I‖ = √2 := by
    rw [← Real.sqrt_sq (norm_nonneg ((1:ℂ)+Complex.I)),← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num
  simp only [offset,ray,norm_div,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hu,hh,Complex.norm_I]
  ring

lemma offset_le (hu : 0 < u) (H : ℝ) :
    ‖offset u H‖ ≤ 283/100*slope u*|H| := by
  have h : ‖peak u‖ ≤ jac u := by
    apply le_of_sq_le_sq _ (jac_pos hu).le
    rw [peak_norm]; unfold den jac
    linarith [sq_nonneg u, pow_pos hu 3,pow_pos hu 4,pow_pos hu 5,pow_pos hu 6]
  have he : √2 ≤ 1415/1000 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [offset_abs hu, slope, ← peak_norm]
  have h0 := norm_pos hu
  field_simp
  have hh := mul_le_mul he h h0.le (by norm_num)
  nlinarith only [hh,mul_le_mul_of_nonneg_right hh (abs_nonneg H),
    mul_le_mul_of_nonneg_right hh (mul_nonneg hu.le (abs_nonneg H)),
    mul_le_mul_of_nonneg_right hh hu.le]

lemma shift_le (hu : 0 < u) (H : ℝ) :
    ‖offset u H‖/sigma u ≤ 1415/1000*|H| := by
  rw [offset_abs hu,sigma,peak_im,div_div_div_cancel_right₀ (norm_pos hu).ne',
    div_le_iff₀ (by positivity)]
  have he : √2 ≤ 1415/1000 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hu.le (abs_nonneg H)),
    mul_nonneg (sq_nonneg u) (abs_nonneg H)]

lemma shift_eq (hu : 0 < u) (C Q H : ℝ) :
    ‖lift u C Q H - 1‖/sigma u = ‖point u (modeQ Q) C H - peak u‖/(12*u^2+4*u) := by
  have hh := norm_pos hu
  have h := norm_pos_iff.mp hh
  rw [lift,div_sub_one h,norm_div,sigma,peak_im,div_div_div_cancel_right₀ hh.ne']

lemma negative_coeff (hu : 0 < u) :
    5*(12*u^2-1) ≤ jac u-(1+4*u+4*u^2) := by
  unfold jac
  linarith only [mul_nonneg hu.le (sq_nonneg (u-2/5)),sq_nonneg (u-1),hu]

namespace Window
variable (w : Window x C Q P s H)
include w

lemma front (hu : 0 < u) : 1-slope u*x^2 ≤ (lift u C Q 0).re := by
  have he : (1-(lift u C Q 0).re)*den u ≤ 2*u*jac u*x^2 := by
    rw [lift_re hu]
    unfold jac
    linarith only [mul_le_mul_of_nonneg_left w.cmin
      (show 0 ≤ u*(1+8*u+12*u^2) by positivity),mul_le_mul_of_nonneg_left w.q1
      (show 0 ≤ u*(16*u^2+48*u^3) by positivity)]
  rw [slope,div_mul_eq_mul_div]
  linarith only [(le_div_iff₀ (den_pos hu)).mpr he]

lemma angle (hu : 0 < u) (hx : x^2 ≤ 1/4) :
    let b := ((1-12*u^2)*(2*(1-C))+(4*u+16*u^2)*Q)/jac u
    0 ≤ b ∧ skew u*x^2-x^4/3 ≤ b ∧ b ≤ skew u*x^2+(1-skew u)*x^4/20 := by
  dsimp only
  have he : 0 ≤ 1-skew u := sub_nonneg.mpr (skew_mem hu).2
  have hj := jac_pos hu
  have hq : 3/4*x^2 ≤ Q := by nlinarith [w.qm]
  have hh := mul_le_mul_of_nonneg_left w.qm (show 0 ≤ 4*u+16*u^2 by positivity)
  have hc := mul_le_mul_of_nonneg_left w.q1 (show 0 ≤ 4*u+16*u^2 by positivity)
  have h₁ : 4*u+16*u^2 ≤ jac u := by unfold jac; linarith [sq_nonneg u,pow_pos hu 3]
  have h₂ : 1+4*u+4*u^2 ≤ jac u := by unfold jac; linarith [sq_nonneg u,pow_pos hu 3]
  unfold skew
  constructor
  · apply div_nonneg _ hj.le
    linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ 16*u^2 by positivity),
      mul_nonneg hu.le w.q0, mul_le_mul_of_nonneg_left w.cmin (sq_nonneg u), w.c1]
  constructor
  · field_simp
    rcases le_total 0 (1-12*u^2) with h|h
    · linarith only [hh,mul_le_mul_of_nonneg_left w.cm h,
        mul_le_mul_of_nonneg_right h₂ (pow_nonneg w.x0 4),mul_nonneg h (pow_nonneg w.x0 4)]
    linarith only [hh,mul_le_mul_of_nonpos_left w.cmin h,
      mul_le_mul_of_nonneg_right h₁ (pow_nonneg w.x0 4)]
  field_simp
  rcases le_total 0 (1-12*u^2) with h|h
  · linarith only [hc,mul_le_mul_of_nonneg_left w.cmin h,
      mul_le_mul_of_nonneg_right h₂ (pow_nonneg w.x0 4)]
  linarith only [hc,mul_le_mul_of_nonpos_left w.cm h,
    mul_le_mul_of_nonneg_right (negative_coeff hu) (pow_nonneg w.x0 4)]

lemma gap (hu : 0 < u) :
    ‖lift u C Q 0 - 1‖/sigma u ≤ 708/1000*x^2 := by
  rw [shift_eq hu,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  have h₁ : (point u (modeQ Q) C 0 - peak u).re = -(4*u*(1-C)) := by
    simp [point,ray,peak,pow_two]; ring
  have h₂ : (point u (modeQ Q) C 0 - peak u).im = -(4*u*(1-C)+8*u^2*Q) := by
    simp [point,ray,peak,pow_two,modeQ]; ring
  rw [h₁,h₂]
  have hx := sub_nonneg.mpr w.c1
  have hq := w.q0
  have hr : 4*u*(1-C) ≤ 2*u*x^2 := by linarith only [mul_le_mul_of_nonneg_left w.cmin hu.le]
  have hi : 4*u*(1-C)+8*u^2*Q ≤ (2*u+8*u^2)*x^2 := by
    linarith only [hr,mul_le_mul_of_nonneg_left w.q1 (sq_nonneg u)]
  linarith only [pow_le_pow_left₀ (by positivity) hr 2,pow_le_pow_left₀ (by positivity) hi 2,
    mul_nonneg (sq_nonneg u) (sq_nonneg (x^2)),mul_nonneg (pow_pos hu 3).le (sq_nonneg (x^2)),
    mul_nonneg (pow_pos hu 4).le (sq_nonneg (x^2))]

lemma radius {b : ℝ} (h : Band n u) (hr : r^2 = n*slope u*x^2)
    (hr0 : 0 ≤ r) (hb : r ≤ b) :
    n*‖offset u (s*H)‖ ≤ 145/1000*b^3*√(s^2) ∧
    ‖lift u C Q 0 - 1‖/sigma u + ‖offset u (s*H)‖/sigma u ≤ fall b := by
  have h₀ := w.x0
  have hs := w.s0
  have h₁ := mul_le_mul_of_nonneg_right h.bounds.1 (sq_nonneg x)
  rw [← hr] at h₁
  have h₂ : 38/10*x ≤ b := by nlinarith
  have hb₀ := hr0.trans hb
  have h₃ : x^2 ≤ b^2 * (2/29) := by nlinarith
  have hc := mul_le_mul_of_nonneg_left w.hh hs
  have ht := mul_le_mul_of_nonneg_right w.s1 (abs_nonneg H)
  have hp := slope_pos h.pos
  constructor
  · have hh := offset_le h.pos (s*H)
    rw [abs_mul,abs_of_nonneg hs] at hh
    have hw : n*‖offset u (s*H)‖ ≤ 283/100*385/2000*s*r^2*x := by
      rw [hr]
      linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n),
        mul_le_mul_of_nonneg_left hc (show 0 ≤ n*slope u by positivity)]
    rw [sqrt_sq hs]
    linarith only [hw,mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hr0 hb 2) h₂
      (by positivity) (sq_nonneg _)) hs, mul_nonneg hs (pow_nonneg hb₀ 3)]
  have hh := shift_le h.pos (s*H)
  rw [abs_mul,abs_of_nonneg hs] at hh
  unfold fall
  linarith only [hh,ht,w.hh,w.gap h.pos,h₃,
    mul_le_mul h₃ h₂ (by positivity) (by positivity),sq_nonneg b,pow_nonneg hb₀ 3]

end Window

end
end BalancedArrays.U24.Shell
