import Conjectures.ManickamMiklosSinghi.BernoulliOneSeventh

/-!
A discrete Stein inequality. The two rational functions are chosen to
control finite differences directly. At the sign threshold the jump
pays for an entire increment of size up to 7/10 standard deviations.
-/

namespace ManickamMiklosSinghi.Stein
open Bernoulli
noncomputable section

def D (b c x : ℝ) := x^2+b*x+c

def left (t : ℝ) := (t+16/5)/D (14/5) (5/2) t
def right (t : ℝ) := (t+9/5)/D (9/5) (3/2) t

theorem D_left_pos (t : ℝ) : 0 < D (14/5) (5/2) t := by
  unfold D
  nlinarith only [sq_nonneg (t+7/5)]

theorem D_right_pos (t : ℝ) : 0 < D (9/5) (3/2) t := by
  unfold D
  nlinarith only [sq_nonneg (t+9/10)]

theorem left_small (t : ℝ) (ht : 0 ≤ t) : left t ≤ 32/25 := by
  unfold left D
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [ht,sq_nonneg t]

theorem right_large (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 7/10) :
    10/13 ≤ right t := by
  unfold right D
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [hu,mul_nonneg ht (sub_nonneg.mpr hu)]

set_option maxHeartbeats 600000 in
theorem left_delta (t h p : ℝ) (ht : -(1/3) ≤ t) (hh : 0 < h) (hh' : h ≤ 7/10)
    (hp : 0 ≤ p) (hp' : p ≤ 1/3) :
    h * (1 - (p*t*left t + (1-p)*(t+h)*left (t+h))) <
      left t - left (t+h) := by
  have h1 : 0 < 21/100+(2/5*t-19/50*t^2+2/5*t^3) := by
    by_cases h0 : 0 ≤ t
    · nlinarith only [h0,mul_nonneg h0 (sq_nonneg (t-1/2)),sq_nonneg t]
    · have h' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h0)
        (show 0 ≤ t+1/3 by linarith)
      nlinarith only [ht,h',mul_nonneg (show 0 ≤ t+1/3 by linarith) (sq_nonneg t)]
  have h2 : 0 ≤ h*(23/15-5/6*h + t*(34/75) + (2/5)*p*h*t) := by
    apply mul_nonneg hh.le
    have hu : p*h ≤ 7/30 := by linarith only [mul_le_mul hp' hh' hh.le (by norm_num)]
    linarith only [ht,hh',hu,mul_le_mul_of_nonneg_left ht (mul_nonneg hp hh.le)]
  have h4 : 0 ≤ h*t^2*(2/5) := by positivity
  have h5 : 0 ≤ (1/3-p)*h*(8+5/2*h+5*t) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hp') hh.le) (by linarith)
  have h6 : 0 ≤ p*h*t^2*(2/5) := by positivity
  unfold left
  have hD := D_left_pos t
  have hD' := D_left_pos (t+h)
  field_simp
  unfold D
  nlinarith only [mul_pos hh h1, mul_nonneg hh.le h2,
    mul_nonneg hh.le h4, mul_nonneg hh.le h5,mul_nonneg hh.le h6]

theorem right_delta (t h p : ℝ) (ht : -(3/4) ≤ t) (hh : 0 < h) (hh' : h ≤ 7/10)
    (hp : p ≤ 1/3) :
    right t - right (t+h) <
      h * (1 - ((1-p)*t*right t + p*(t+h)*right (t+h))) := by
  have hl : t*right t ≤ (t+h)*right (t+h) := by
    unfold right
    have hD := D_right_pos t
    have hD' := D_right_pos (t+h)
    field_simp
    unfold D
    nlinarith only [hh,mul_le_mul_of_nonneg_right ht hh.le,sq_nonneg h]
  have hw : (1-p)*t*right t+p*(t+h)*right (t+h) ≤
      (2/3)*t*right t+(1/3)*(t+h)*right (t+h) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hl)]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (sub_le_sub_left hw 1) hh.le)
  have h1 : 0 < 51/100 + h^2 - 9/10*t + h*t + 1/2*t^2 := by
    by_cases h0 : 0 ≤ t
    · nlinarith only [sq_nonneg (t-9/10),sq_nonneg h,mul_nonneg h0 hh.le]
    · nlinarith only [h0,mul_le_mul_of_nonpos_left hh' (le_of_not_ge h0),sq_nonneg t,sq_nonneg h]
  unfold right
  have hD := D_right_pos t
  have hD' := D_right_pos (t+h)
  field_simp
  unfold D
  nlinarith only [mul_pos hh h1]

def f (p x : ℝ) : ℝ := if 0 < x then (1-p)*right x else p*left (-x)

def score (p x : ℝ) : ℝ := (p - ind (0 < x)) + x*f p x

private theorem crossing (x y h p : ℝ) (hx : x ≤ 0) (hy : 0 < y)
    (he : y=x+h) (hh : 0 < h) (hh' : h ≤ 7/10) (hp : 0 < p) (hp' : p ≤ 1/3) :
    h*((1-p)*score p x+p*score p y) < f p y - f p x := by
  have hc : p*h*y ≤ 49/300 := by
    have hu : y ≤ 7/10 := by linarith
    have ht := mul_le_mul hp' hh' hh.le (by norm_num)
    linarith only [mul_le_mul ht hu hy.le (by norm_num)]
  have hq : 2/3 ≤ 1-p := by linarith
  have hv := right_large y hy.le (by linarith)
  have hl := left_small (-x) (by linarith)
  have ha := mul_le_mul_of_nonneg_left hl hp.le
  have hb : (2/3)*(10/13)*(1-49/300) ≤ (1-p)*right y*(1-p*h*y) :=
    mul_le_mul (mul_le_mul hq hv (by norm_num) (by linarith)) (by linarith)
      (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have hl' : 0 ≤ left (-x) := by
    have hneg : 0 ≤ -x := by linarith
    unfold left D
    positivity
  have hx' := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg hh.le (show 0 ≤ 1-p by linarith)) (mul_nonneg hp.le hl')) hx
  simp only [score,f,ind,hx.not_gt,hy,ite_true,ite_false]
  linarith only [hp',ha,hb,hx']

/-- The two endpoint weights match those of the Bernoulli coordinate.
The atom at zero belongs to the lower branch, giving strict exceedance. -/
theorem finite_difference (x h p : ℝ) (hh : 0 < h) (hh' : h ≤ 7/10)
    (hp : 0 < p) (hp' : p ≤ 1/3) :
    h*((1-p)*score p x+p*score p (x+h)) < f p (x+h) - f p x := by
  by_cases hx : 0 < x
  · have hy : 0 < x+h := by positivity
    simp only [score,f,ind,hx,hy,ite_true]
    have hq : 0 < 1-p := by linarith
    linarith only [mul_lt_mul_of_pos_left (right_delta x h p (by linarith) hh hh' hp') hq]
  by_cases hy : 0 < x+h
  · exact crossing _ _ _ _ (le_of_not_gt hx) hy rfl hh hh' hp hp'
  have ht := left_delta (-(x+h)) h p (by linarith) hh hh' hp.le hp'
  rw [show -(x+h)+h = -x by ring] at ht
  simp only [score,f,ind,hx,hy,ite_false]
  linarith only [mul_lt_mul_of_pos_left ht hp]

end
end ManickamMiklosSinghi.Stein
