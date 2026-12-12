import Conjectures.ManickamMiklosSinghi.SteinMargin
import Conjectures.ManickamMiklosSinghi.SteinShift

/-! The two crossing inequalities for one distinguished summand with
weight 3a in residual standard deviations. -/
namespace ManickamMiklosSinghi.Stein
noncomputable section

private theorem left_credit (t : ℝ) :
    1-t*left t = (5/2-2/5*t)/D (14/5) (5/2) t := by
  unfold left
  have hd := D_left_pos t
  field_simp
  unfold D
  ring

private theorem low_left {a p h t : ℝ} (ha : 1/3 ≤ a)
    (hp' : p ≤ 1/3) (hh : 0 < h) (hh' : h ≤ 7/10)
    (ht : 2*a ≤ t) (ht' : t ≤ 5) :
    p*(left t+(1-p)*h*(1-t*left t)) ≤
      1/3*left (2*a)+7/45*(1-2*a*left (2*a)) := by
  have hL : left t ≤ left (2*a) := by
    simpa only [neg_neg] using left_mono (-t) (-(2*a)) (by linarith) (by linarith)
  have hc : 1-t*left t ≤ 1-2*a*left (2*a) := by
    rw [left_credit,left_credit]
    have hd : D (14/5) (5/2) (2*a) ≤ D (14/5) (5/2) t := by
      unfold D
      nlinarith only [ht,mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t+2*a by linarith)]
    exact div_le_div₀ (by linarith) (by linarith) (D_left_pos _) hd
  have h0 : 0 ≤ left t := div_nonneg (by linarith) (D_left_pos _).le
  have h1 : 0 ≤ 1-t*left t := by rw [left_credit]; exact div_nonneg (by linarith) (D_left_pos _).le
  have hv : p*(1-p)*h ≤ 7/45 := by
    have hu : p*(1-p) ≤ 2/9 := by nlinarith only [hp',sq_nonneg (p-1/3)]
    linarith only [mul_le_mul hu hh' hh.le (by norm_num)]
  linarith only [mul_le_mul hp' hL h0 (by norm_num), mul_le_mul hv hc h1 (by norm_num)]

private theorem low_middle {a p h y : ℝ} (ha : 1/3 ≤ a)
    (hp : 1/4 ≤ p) (hp' : p ≤ 1/3) (hh : 0 < h) (hh' : h ≤ 7/10)
    (hy : y ≤ 7/10-2*a) : 99/100*N (2*a-7/10) ≤ (1-p*h*y)*J y := by
  have h0 := mul_nonneg (show 0 ≤ p by linarith) hh.le
  have hj := J_lower (by linarith : y ≤ 11/6)
  rcases le_total (7/10) (2*a) with hu|hu
  · have hn := N_mono (show (2*a-7/10)^2 ≤ y^2 by
      nlinarith only [mul_nonneg (show 0 ≤ -y+(2*a-7/10) by linarith)
        (show 0 ≤ -y-(2*a-7/10) by linarith)])
    have hs := mul_nonpos_of_nonneg_of_nonpos h0 (show y ≤ 0 by linarith)
    exact mul_le_mul (by linarith) (hn.trans hj) (N_pos _).le (by linarith)
  · have hn := N_mono (show (2*a-7/10)^2 ≤ (1/30:ℝ)^2 by
      nlinarith only [mul_nonneg (show 0 ≤ 1/30+(2*a-7/10) by linarith)
        (show 0 ≤ 1/30-(2*a-7/10) by linarith)])
    have hx : 1 ≤ J y := le_trans (by unfold N; nlinarith only [sq_nonneg y,sq_nonneg (y^2)]) hj
    have hb : p*h*y ≤ 7/900 := by
      have ht := mul_le_mul hp' hh' hh.le (by norm_num)
      linarith only [ht,mul_le_mul_of_nonneg_left (show y ≤ 1/30 by linarith) h0]
    norm_num [show N (1/30) = (1+(1/30:ℝ)^2/4)^2 from rfl] at hn
    linarith only [hb,hn,mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-p*h*y by linarith)]

theorem cross_low {a p h x : ℝ} (ha : 1/3 ≤ a) (ha' : a ≤ 11/6)
    (hp : 1/4 ≤ p) (hp' : p ≤ 1/3) (hh : 0 < h) (hh' : h ≤ 7/10)
    (hx : x ≤ -(1-p)*(3*a)) (hy : -(1-p)*(3*a) < x+h) :
    p*(left (-x)+(1-p)*h*(1-(-x)*left (-x))) <
      bridgeScale a*((1-p*h*(x+h))*J (x+h)) := by
  have ht : 2*a ≤ -x := by
    linarith only [hx,mul_le_mul_of_nonneg_right hp' (show 0 ≤ a by linarith)]
  have ht' : -x ≤ 5 := by
    linarith only [hy,hh',mul_le_mul (show 1-p ≤ 3/4 by linarith) ha'
      (show 0 ≤ a by linarith) (by norm_num)]
  exact (low_left ha hp' hh hh' ht ht').trans_lt ((low_margin ha ha').trans_le
    (mul_le_mul_of_nonneg_left (low_middle ha hp hp' hh hh' (by linarith))
      (bridgeScale_pos ha ha').le))

private theorem high_middle {a p h x : ℝ} (ha : 1/3 ≤ a) (ha' : a ≤ 11/6)
    (hp : 1/4 ≤ p) (hp' : p ≤ 1/3) (hh : 0 < h) (hh' : h ≤ 7/10)
    (hx : x ≤ p*(3*a)) (hy : p*(3*a) < x+h) :
    (1+(1-p)*h*x)*J x ≤ (1+7/15*a)*(1/(U a)^3) := by
  have ha0 : 0 ≤ a := by linarith
  have hu := U_pos ha' (by linarith)
  have he : x ≤ a := by linarith only [hx,mul_le_mul_of_nonneg_right hp' ha0]
  have hq : 0 ≤ (1-p)*h := mul_nonneg (by linarith) hh.le
  by_cases hn : x ≤ 0
  · have hb : -(1/2) ≤ x := by
      linarith only [hy,hh',mul_le_mul hp ha (by norm_num) (by linarith : 0 ≤ p)]
    have ht : N x ≤ N (1/2) := by
      apply N_mono
      nlinarith only [mul_nonneg (show 0 ≤ 1/2+x by linarith) (show 0 ≤ 1/2-x by linarith)]
    have hu' : 1 ≤ 1/(U a)^3 := by
      rw [le_div_iff₀ (by positivity),one_mul]
      exact pow_le_one₀ hu.le (by unfold U; nlinarith only [sq_nonneg a])
    have hn' := mul_nonpos_of_nonneg_of_nonpos hq hn
    rw [J,ite_eq_left hn]
    have hf : N (1/2) = 289/256 := by norm_num [N]
    linarith only [ht,hf,ha,mul_nonpos_of_nonpos_of_nonneg hn' (N_pos x).le,
      mul_le_mul_of_nonneg_left hu' (show 0 ≤ 1+7/15*a by linarith)]
  · have hv : U a ≤ U x := by
      unfold U
      nlinarith only [pow_le_pow_left₀ (le_of_not_ge hn) he 2]
    have hc : (1-p)*h*x ≤ 7/15*a := by
      have hd : p*(1-p)*h ≤ 7/45 := by
        have h1 : p*(1-p) ≤ 2/9 := by nlinarith only [hp',sq_nonneg (p-1/3)]
        linarith only [mul_le_mul h1 hh' hh.le (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_left hx hq,mul_le_mul_of_nonneg_right hd ha0]
    rw [J,ite_eq_right hn]
    have hx' := hu.trans_le hv
    exact mul_le_mul (by linarith) (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hu.le hv _)) (by positivity) (by linarith)

theorem cross_high {a p h x : ℝ} (ha : 1/3 ≤ a) (ha' : a ≤ 11/6)
    (hp : 1/4 ≤ p) (hp' : p ≤ 1/3) (hh : 0 < h) (hh' : h ≤ 7/10)
    (hx : x ≤ p*(3*a)) (hy : p*(3*a) < x+h) :
    bridgeScale a*((1+(1-p)*h*x)*J x) <
      (1-p)*(right (x+h)+p*h*(1-(x+h)*right (x+h))) := by
  have h0 : 0 < x+h := lt_trans (mul_pos (by linarith) (by linarith)) hy
  have hr := right_mono (x+h) (a+7/10) (by linarith) (by linarith)
    (by linarith only [hx,hh',mul_le_mul_of_nonneg_right hp' (show 0 ≤ a by linarith)])
  have hr' : 0 ≤ right (a+7/10) := div_nonneg (by linarith) (D_right_pos _).le
  have hc : 0 < 1-(x+h)*right (x+h) := by
    unfold right
    have := D_right_pos (x+h)
    rw [sub_pos,← mul_div_assoc,div_lt_iff₀ this]
    unfold D
    linarith
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (high_middle ha ha' hp hp' hh hh' hx hy)
    (bridgeScale_pos ha ha').le)
  have hu := U_pos ha' (by linarith)
  have he : bridgeScale a*((1+7/15*a)*(1/(U a)^3)) = 2/3*right (a+7/10) := by
    unfold bridgeScale
    rw [← mul_assoc,div_mul_cancel₀ _ (show 1+7/15*a ≠ 0 by linarith),
      ← mul_div_assoc,mul_one,mul_div_cancel_right₀ _ (pow_ne_zero _ hu.ne')]
  rw [he]
  linarith only [mul_le_mul (show 2/3 ≤ 1-p by linarith) hr hr' (by linarith),
    mul_pos (show 0 < 1-p by linarith) (mul_pos (mul_pos (show 0 < p by linarith) hh) hc)]

end
end ManickamMiklosSinghi.Stein
