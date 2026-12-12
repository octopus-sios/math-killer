import Conjectures.ManickamMiklosSinghi.SteinScalar

/-!
Extending the probability comparison to shifted thresholds. This lets
us condition on larger summands while preserving the strict surplus.
-/
namespace ManickamMiklosSinghi.Stein
open Bernoulli
noncomputable section

def c (p t : ℝ) := p-17/50*t

def edge (p t h : ℝ) :=
  (1-c p t)*(1-p*h*(t+7/10))*right (t+7/10) -
    c p t*(1+(1-p)*h*t)*left (-t) + h*(17/50)*t

private theorem edge_zero (t : ℝ) (ht : -(3/4) ≤ t) (ht' : t ≤ 1/3) :
    0 < edge (1/3) t 0 := by
  have he : edge (1/3) t 0 * (450000*D (14/5) (5/2) (-t)*D (9/5) (3/2) (t+7/10)) =
      315000 + 148950*t + 290970*t^2 + 404100*t^3 := by
    unfold edge c left right
    have hL := D_left_pos (-t)
    have hR := D_right_pos (t+7/10)
    generalize heL : D (14/5) (5/2) (-t) = L at *
    generalize heR : D (9/5) (3/2) (t+7/10) = R at *
    field_simp
    subst L R
    unfold D
    ring
  apply pos_of_mul_pos_left (b := 450000*D (14/5) (5/2) (-t)*D (9/5) (3/2) (t+7/10))
  · rw [he]
    nlinarith only [ht,mul_nonneg (show 0 ≤ t+3/4 by linarith) (sq_nonneg t),
      mul_nonneg (show 0 ≤ t+3/4 by linarith) (sub_nonneg.mpr ht')]
  · exact (mul_pos (mul_pos (by norm_num) (D_left_pos _)) (D_right_pos _)).le

set_option maxHeartbeats 600000 in
private theorem edge_max (t : ℝ) (ht : -(3/4) ≤ t) : 0 < edge (1/3) t (7/10) := by
  have he : edge (1/3) t (7/10) *
      (450000*D (14/5) (5/2) (-t)*D (9/5) (3/2) (t+7/10)) =
      8750 - 82050*t + 645450*t^2 + 699542*t^3 + 28560*t^4 := by
    unfold edge c left right
    have hL := D_left_pos (-t)
    have hR := D_right_pos (t+7/10)
    generalize heL : D (14/5) (5/2) (-t) = L at *
    generalize heR : D (9/5) (3/2) (t+7/10) = R at *
    field_simp
    subst L R
    unfold D
    ring
  apply pos_of_mul_pos_left (b := 450000*D (14/5) (5/2) (-t)*D (9/5) (3/2) (t+7/10))
  · rw [he]
    by_cases h : 0 ≤ t
    · nlinarith only [sq_nonneg (t-1/14),sq_nonneg t,mul_nonneg h (sq_nonneg t),
        sq_nonneg (t^2)]
    · nlinarith only [h, mul_nonneg (show 0 ≤ t+3/4 by linarith) (sq_nonneg t),
        sq_nonneg t,sq_nonneg (t^2)]
  · exact (mul_pos (mul_pos (by norm_num) (D_left_pos _)) (D_right_pos _)).le

private theorem edge_one_third (t h : ℝ) (ht : -(3/4) ≤ t) (ht' : t ≤ 1/3)
    (hh : 0 < h) (hh' : h ≤ 7/10) : 0 < edge (1/3) t h := by
  have he : 7/10*edge (1/3) t h =
      (7/10-h)*edge (1/3) t 0 + h*edge (1/3) t (7/10) := by
    unfold edge
    ring
  linarith only [he,mul_nonneg (sub_nonneg.mpr hh') (edge_zero t ht ht').le,
    mul_pos hh (edge_max t ht)]

theorem left_mono (x t : ℝ) (hx : x ≤ t) (ht : t ≤ 1/3) :
    left (-x) ≤ left (-t) := by
  have hm : 0 ≤ (16/5-x)*(16/5-t) - 189/50 := by
    nlinarith only [mul_le_mul (show 43/15 ≤ 16/5-x by linarith)
      (show 43/15 ≤ 16/5-t by linarith) (by norm_num) (by linarith)]
  unfold left
  rw [div_le_div_iff₀ (D_left_pos _) (D_left_pos _)]
  unfold D
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) hm]

theorem right_mono (y v : ℝ) (hy : -(3/4) ≤ y) (hv : -(1/20) ≤ v) (he : y ≤ v) :
    right v ≤ right y := by
  have hm : 0 ≤ (v+9/5)*(y+9/5) - 3/2 := by
    nlinarith only [mul_le_mul (show 7/4 ≤ v+9/5 by linarith)
      (show 21/20 ≤ y+9/5 by linarith) (by norm_num) (by linarith)]
  unfold right
  rw [div_le_div_iff₀ (D_right_pos _) (D_right_pos _)]
  unfold D
  nlinarith only [mul_nonneg (sub_nonneg.mpr he) hm]

private theorem edge_pos (p t h : ℝ) (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (ht : -(3/4) ≤ t) (ht' : t ≤ 1/3)
    (hh : 0 < h) (hh' : h ≤ 7/10) : 0 < edge p t h := by
  have aux (x : ℝ) (hx : -(3/4) ≤ x) :
      0 ≤ (1/3-p)*(1+h*x*(2/3+17/50*t-p)) := by
    apply mul_nonneg (sub_nonneg.mpr hp')
    have h0 : 0 ≤ 2/3+17/50*t-p := by linarith
    have hu := mul_le_mul hh' (show 2/3+17/50*t-p ≤ 1 by linarith) h0 (by norm_num)
    linarith only [hu,mul_le_mul_of_nonneg_right hx (mul_nonneg hh.le h0)]
  have hl : 0 ≤ left (-t) :=
    div_nonneg (by linarith) (D_left_pos _).le
  have hr : 0 ≤ right (t+7/10) :=
    div_nonneg (by linarith) (D_right_pos _).le
  apply lt_of_lt_of_le (edge_one_third t h ht ht' hh hh')
  unfold edge c
  linarith only [mul_nonneg (aux t ht) hl,mul_nonneg (aux (t+7/10) (by linarith)) hr]

def sf (p t x : ℝ) : ℝ := if t < x then (1-c p t)*right x else c p t*left (-x)

def sg (p t x : ℝ) : ℝ := (c p t - ind (t < x)) + x*sf p t x

private theorem crossing (p t x y h : ℝ) (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (ht : -(3/4) ≤ t) (ht' : t ≤ 1/3)
    (hx : x ≤ t) (hy : t < y) (he : y = x+h) (hh : 0 < h) (hh' : h ≤ 7/10) :
    h*((1-p)*sg p t x+p*sg p t y) < sf p t y - sf p t x := by
  have hc : 0 ≤ c p t := by unfold c; linarith
  have hc' : 0 ≤ 1-c p t := by unfold c; linarith
  have hb : 0 ≤ (1-p)*h := mul_nonneg (by linarith) hh.le
  have hb' : (1-p)*h ≤ 7/10 := by
    linarith only [mul_le_mul (show 1-p ≤ 1 by linarith) hh' hh.le (by norm_num)]
  have hl : (1+(1-p)*h*x)*left (-x) ≤ (1+(1-p)*h*t)*left (-t) := by
    have h0 : 0 ≤ left (-x) := div_nonneg (by linarith) (D_left_pos _).le
    apply le_trans (mul_le_mul_of_nonneg_right
      (show 1+(1-p)*h*x ≤ 1+(1-p)*h*t by linarith only [mul_le_mul_of_nonneg_left hx hb]) h0)
    apply mul_le_mul_of_nonneg_left (left_mono x t hx ht')
    linarith only [hb',mul_le_mul_of_nonneg_left ht hb]
  have hr : (1-p*h*(t+7/10))*right (t+7/10) ≤ (1-p*h*y)*right y := by
    have hv : y ≤ t+7/10 := by linarith
    have hr' : 0 ≤ right y := div_nonneg (by linarith) (D_right_pos _).le
    have h0 := mul_nonneg (show 0 ≤ p by linarith) hh.le
    have hu := mul_le_mul hp' hh' hh.le (by norm_num)
    apply le_trans _ (mul_le_mul_of_nonneg_right (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hv h0) 1) hr')
    apply mul_le_mul_of_nonneg_left (right_mono _ _ (by linarith) (by linarith) hv)
    linarith only [hu,mul_le_mul_of_nonneg_left ht' h0]
  have hg := edge_pos p t h hp hp' ht ht' hh hh'
  have heq : p-c p t = 17/50*t := by unfold c; ring
  simp only [sg,sf,ind,hx.not_gt,hy,ite_true,ite_false]
  unfold edge at hg
  linarith only [hg,mul_le_mul_of_nonneg_left hl hc,mul_le_mul_of_nonneg_left hr hc',
    congrArg (fun z => h*z) heq]

/-- At each shifted threshold, including ties on the losing side. -/
theorem shifted_difference (x h p t : ℝ) (hh : 0 < h) (hh' : h ≤ 7/10)
    (hp : 1/4 ≤ p) (hp' : p ≤ 1/3) (ht : -(3/4) ≤ t) (ht' : t ≤ 1/3) :
    h*((1-p)*sg p t x+p*sg p t (x+h)) < sf p t (x+h) - sf p t x := by
  by_cases hx : t < x
  · have hy : t < x+h := by linarith
    simp only [sg,sf,ind,hx,hy,ite_true]
    have hq : 0 < 1-c p t := by unfold c; linarith
    linarith only [mul_lt_mul_of_pos_left (right_delta x h p (by linarith) hh hh' hp') hq]
  by_cases hy : t < x+h
  · exact crossing _ _ _ _ _ hp hp' ht ht' (le_of_not_gt hx) hy rfl hh hh'
  have ha := left_delta (-(x+h)) h p (by linarith) hh hh' (by linarith) hp'
  rw [show -(x+h)+h = -x by ring] at ha
  have hc : 0 < c p t := by unfold c; linarith
  simp only [sg,sf,ind,hx,hy,ite_false]
  linarith only [mul_lt_mul_of_pos_left ha hc]

end
end ManickamMiklosSinghi.Stein
