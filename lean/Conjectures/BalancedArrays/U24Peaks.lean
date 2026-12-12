import Conjectures.BalancedArrays.U24Envelope
import Conjectures.BalancedArrays.U24Coordinates

/-! Scale by the principal value and control both lifts for large u. -/
namespace BalancedArrays.U24
noncomputable section
open Complex

theorem peak_im (u : ℝ) : (peak u).im = 12*u^2+4*u := by
  simp [peak,ray,pow_two]
  ring

theorem peak_sq (u : ℝ) : ‖peak u‖^2 = (1+4*u)^2+(12*u^2+4*u)^2 := by
  rw [← normSq_eq_norm_sq,normSq_apply,peak_im]
  simp [peak,ray,pow_two]

theorem peak_bounds {u : ℝ} (hu : 15/4 ≤ u) :
    12*u^2 ≤ ‖peak u‖ ∧ ‖peak u‖ ≤ 101/100*(peak u).im ∧
    ‖peak (-u)‖ ≤ (1-8/5*(1/(3*u)))*‖peak u‖ := by
  have hp := peak_sq u
  have hl : 12*u^2 ≤ ‖peak u‖ := by linarith [peak_im u,le_abs_self (peak u).im,abs_im_le_norm (peak u)]
  have he : ‖peak u‖^2 ≤ 5/4*(12*u^2)^2 := by
    have H₁ : 1+4*u ≤ 12*u^2/10 := by nlinarith
    have H₂ : 12*u^2+4*u ≤ 11/10*(12*u^2) := by nlinarith
    linarith [pow_le_pow_left₀ (by linarith) H₁ 2,pow_le_pow_left₀ (by positivity) H₂ 2]
  refine ⟨hl,?_,?_⟩
  · rw [peak_im]
    have H₁ : 1+4*u ≤ 12*u^2/10 := by nlinarith
    nlinarith [pow_le_pow_left₀ (by linarith) H₁ 2, sq_nonneg (12*u^2), show 0 ≤ u^3 by positivity]
  have ha : 0 < 1/(3*u) := by positivity
  have ha' : 1/(3*u) ≤ 1/10 := by rw [div_le_iff₀ (by positivity)]; linarith
  have H := mul_le_mul_of_nonneg_left he ha.le
  rw [show 1/(3*u)*(5/4*(12*u^2)^2)=60*u^3 by field_simp;ring] at H
  have hh : ‖peak (-u)‖^2 ≤ ((1-8/5*(1/(3*u)))*‖peak u‖)^2 := by
    linarith [peak_sq (-u),sq_nonneg (8/5*(1/(3*u))*‖peak u‖),show 0 ≤ u^3 by positivity]
  exact le_of_sq_le_sq hh (mul_nonneg (by linarith) (norm_nonneg _))

private theorem ray_bound (u : ℝ) : ‖ray u‖ ≤ 3/2*|u| := by
  have h : ‖1+I‖ ≤ 3/2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← normSq_eq_norm_sq,normSq_apply]
    norm_num
  rw [ray,norm_mul,norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

private theorem dev {e c h : ℝ} (H : Corner e c h) {v : ℝ} :
    ‖point v e c h - peak v * e‖ ≤ (1+4*|v|) * (1-e) := by
  have he := H.high
  have h₀ : ‖(1+I)*(((c:ℂ)-e)-I*h)‖ ≤ 1-e := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [← normSq_eq_norm_sq,normSq_apply]
    simp
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) H.cdist 2,pow_le_pow_left₀ (abs_nonneg _) H.hdist 2, sq_abs (c-e),sq_abs h]
  rw [show point v e c h - peak v * e = (1-(e:ℂ))+4*(v:ℂ)*((1+I)*((c-e:ℂ)-I*h)) by
    unfold point peak ray; ring]
  apply (norm_add_le _ _).trans
  rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_of_nonneg (by linarith),
    norm_mul,norm_mul,Complex.norm_ofNat,norm_real,Real.norm_eq_abs,ofReal_one]
  linarith [mul_le_mul_of_nonneg_left h₀ (abs_nonneg v)]

theorem modes {u e c h : ℝ} (hu : 15/4 ≤ u) (H : Corner e c h) :
    Modes (1/(3*u)) e (point u e c h/peak u) (point (-u) e c h/peak u) := by
  let a := 1/(3*u)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 4/45 := by unfold a; rw [div_le_iff₀ (by positivity)]; linarith
  have hl := H.low
  have hh := H.high
  obtain ⟨h₁,_,h₂⟩ := peak_bounds hu
  have hp : 0 < ‖peak u‖ := by nlinarith
  have hn := norm_pos_iff.mp hp
  have he : 1+4*u ≤ a*‖peak u‖ := by
    have he : a*(12*u^2+4*u) = 4*u+4/3 := by unfold a; field_simp; ring
    linarith [mul_le_mul_of_nonneg_left (show 12*u^2+4*u ≤ ‖peak u‖ by linarith [peak_im u,le_abs_self (peak u).im,abs_im_le_norm (peak u)]) ha.le]
  have hv (v : ℝ) (hv : |v| = u) : ‖point v e c h - peak v * e‖ ≤ a*(1-e)*‖peak u‖ := by
    apply (dev H (v:=v)).trans
    rw [hv]
    linarith [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hh)]
  have hE : |u| = u := abs_of_pos (by linarith)
  have hF : |-u| = u := by rw [abs_neg,hE]
  have hw := hv (-u) hF
  refine ⟨hl,hh,?_,?_,?_⟩
  · rw [div_sub' hn,norm_div,div_le_iff₀ hp]
    exact hv _ hE
  · rw [norm_div,div_le_iff₀ hp]
    have H' := norm_sub_norm_le (point (-u) e c h) (peak (-u)*e)
    rw [norm_mul,norm_real,Real.norm_of_nonneg hl] at H'
    change _ ≤ (1-8/5*a)*(e+7/6*a*(1-e))*‖peak u‖
    change ‖peak (-u)‖ ≤ (1-8/5*a)*‖peak u‖ at h₂
    have K : 0 ≤ (1/6-28/15*a)*a*(1-e)*‖peak u‖ := by
      have ha₄ : 0 ≤ 1/6-28/15*a := by linarith
      have he₁ : 0 ≤ 1-e := by linarith
      positivity
    linarith [mul_le_mul_of_nonneg_right h₂ hl]
  have hd : ‖peak (-u)-peak u‖ ≤ 3*a*‖peak u‖ := by
    rw [show peak (-u)-peak u = -8*ray u by simp [peak,ray];ring,norm_mul,norm_neg,
      Complex.norm_ofNat]
    linarith [ray_bound u]
  rw [div_sub_one hn,norm_div,div_le_iff₀ hp]
  rw [show point (-u) e c h - peak u =
      (point (-u) e c h - peak (-u)*e) + (peak (-u)-peak u)*e + peak u*((e:ℂ)-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
  apply add_le_of_le_sub_right
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_real,Real.norm_of_nonneg hl]
  have hpos := mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hh)) hp.le
  unfold a at hpos hw hd
  linarith [mul_le_mul_of_nonneg_right hd hl]

end
end BalancedArrays.U24
