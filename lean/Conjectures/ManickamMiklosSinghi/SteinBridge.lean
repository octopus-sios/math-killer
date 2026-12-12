import Conjectures.ManickamMiklosSinghi.SteinScalar

/-!
Between two separated thresholds the desired test has no constant
term: we need to compare a positive function to its two endpoint
scores. A rational function on one side and a polynomial on the other
give enough growth. Here and below negative arguments are allowed.
-/
namespace ManickamMiklosSinghi.Stein
noncomputable section

def N (x : ℝ) := (1+x^2/4)^2
def U (x : ℝ) := 1-x^2/6
def J (x : ℝ) := if x ≤ 0 then N x else 1/(U x)^3

theorem N_pos (x : ℝ) : 0 < N x := by unfold N; positivity

theorem N_mono {x y : ℝ} (h : x^2 ≤ y^2) : N x ≤ N y := by
  unfold N
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem U_pos {x : ℝ} (h : x ≤ 11/6) (h' : -(11/6) ≤ x) : 0 < U x := by
  unfold U
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]

theorem N_U {x : ℝ} (hx : 0 < U x) : N x ≤ 1/(U x)^3 := by
  rw [le_div_iff₀ (by positivity)]
  let d := x^2/6
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : d ≤ 1 := by unfold d; unfold U at hx; linarith
  have h : 0 ≤ 15-5*d-15*d^2+9*d^3 := by
    have hh : 0 ≤ 11+6*d-9*d^2 := by
      nlinarith only [hd',mul_nonneg hd (sub_nonneg.mpr hd')]
    linarith only [mul_nonneg (sub_nonneg.mpr hd') hh]
  rw [show N x = (1+3/2*d)^2 by unfold N d; ring,show U x = 1-d from rfl]
  linarith only [mul_nonneg h (sq_nonneg d)]

theorem J_lower {x : ℝ} (hx : x ≤ 11/6) : N x ≤ J x := by
  unfold J
  split
  · exact le_rfl
  · exact N_U (U_pos hx (by linarith))

theorem J_pos {x : ℝ} (hx : x ≤ 11/6) : 0 < J x :=
  (N_pos x).trans_le (J_lower hx)

private theorem cayley (x y : ℝ) (hxy : x < y) (hy : y ≤ 11/6)
    (hu : (y^2-x^2)/4 ≤ 3/5) :
    (1+(y^2-x^2)/4)*J x ≤ (1-(y^2-x^2)/4)*J y := by
  let d := (y^2-x^2)/4
  have hd : d ≤ 3/5 := hu
  change (1+d)*J x ≤ (1-d)*J y
  have h0 := J_pos hy
  have h1 := J_pos (hxy.le.trans hy)
  by_cases hn : 1+d ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hn h1.le).trans (mul_nonneg (by linarith) h0.le)
  have h2 : 0 ≤ 1+d := by linarith
  have h3 : 0 < 1-d := by linarith
  rcases le_total d 0 with h|h
  · have hx : x ≤ 0 := by
      by_contra! h'
      unfold d at h
      nlinarith only [h,mul_pos (sub_pos.mpr hxy) (show 0 < y+x by linarith)]
    have hb : (1+x^2/4) ≤ (1-d)*(1+y^2/4) := by
      have ha : x^2 = y^2-4*d := by unfold d; ring
      linarith only [ha,mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg y)]
    rw [J,ite_eq_left hx]
    apply le_trans _ (mul_le_mul_of_nonneg_left (J_lower hy) h3.le)
    have hc : N x ≤ (1-d)^2 * N y := by
      unfold N; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hb _
    apply (mul_le_mul_of_nonneg_left hc h2).trans
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg d) h3.le) (N_pos y).le]
  · have hy' : 0 < y := by
      by_contra! h'
      unfold d at h
      nlinarith only [h,mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (show y+x < 0 by linarith)]
    have hu' : 0 < U y := U_pos hy (by linarith)
    have hu : 0 < U x := by unfold d at h; unfold U at hu' ⊢; linarith
    have hh : J x ≤ 1/(U x)^3 := by
      unfold J; split
      · exact N_U hu
      · exact le_rfl
    apply (mul_le_mul_of_nonneg_left hh h2).trans
    rw [J,ite_eq_right hy'.not_ge]
    have hb : U y ≤ (1-2/3*d)*U x := by
      have ha : y^2 = x^2+4*d := by unfold d; ring
      unfold U
      linarith only [ha,mul_nonneg h (sq_nonneg x)]
    have hC : (1+d)*(1-2/3*d)^3 ≤ 1-d := by
      have hm : 0 ≤ 18-28*d+8*d^2 := by linarith only [hd,sq_nonneg d]
      linarith only [mul_nonneg hm (sq_nonneg d)]
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu'.le hb 3) h2
    linarith only [hc,mul_le_mul_of_nonneg_right hC (pow_nonneg hu.le 3)]

theorem J_step (p x h : ℝ) (hp : 0 < p) (hp' : p ≤ 1/3)
    (hh : 0 < h) (hh' : h ≤ 7/10) (hy : x+h ≤ 11/6) :
    (1+(1-p)*h*x)*J x < (1-p*h*(x+h))*J (x+h) := by
  let d := ((x+h)^2-x^2)/4
  have hd : d ≤ 3/5 := by
    unfold d
    nlinarith only [hh',mul_le_mul_of_nonneg_right hy hh.le,sq_nonneg (h-7/10)]
  have he := cayley x (x+h) (by linarith) hy hd
  have hdiff : 0 < (1-2*p)*(4+(2*x+h)^2)-h*(2*x+h) := by
    have h1 : h^2 ≤ 1 := by nlinarith only [mul_le_mul hh' hh' hh.le (by norm_num)]
    linarith only [h1,sq_nonneg (2*x+h-3/2*h),mul_nonneg
      (show 0 ≤ 1/3-p by linarith) (show 0 ≤ 4+(2*x+h)^2 by positivity)]
  have h2 : (1+(1-p)*h*x)*(1-d) < (1-p*h*(x+h))*(1+d) := by
    unfold d
    linarith only [mul_pos (sq_pos_of_pos hh) hdiff]
  have h3 : 0 ≤ 1-p*h*(x+h) := by
    have h0 := mul_le_mul hp' hh' hh.le (by norm_num)
    linarith only [h0,mul_le_mul_of_nonneg_left hy (mul_nonneg hp.le hh.le)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1-d by linarith)
  unfold d at *
  linarith only [mul_lt_mul_of_pos_right h2 (J_pos (by linarith : x ≤ 11/6)),
    mul_le_mul_of_nonneg_left he h3]

end
end ManickamMiklosSinghi.Stein
