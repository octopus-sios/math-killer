import Conjectures.ManickamMiklosSinghi.TripleBound

/-!
Comparison in odds coordinates r=p/(1-p). Write d=a-t for the
first-hit margin. The four terms with a hit on the first coordinate
are compared by their losses, the others by their wins.
-/
namespace ManickamMiklosSinghi.Triple
noncomputable section

def oddsScore (F : ℝ → ℝ) (t d b c r : ℝ) : ℝ :=
  F t / r + F (t-b) + F (t-c) + r*F (t-b-c) +
    F (-d) + r*F (-d-b) + r*F (-d-c) + r^2*F (-d-b-c) - (1+r)^2

variable {F : ℝ → ℝ} {a b c p r t d : ℝ}

theorem win_of_odds (hp : 0 < p) (hu : p < 1) (hr : r = p/(1-p))
    (ht : t = p*(a+b+c)) (hd : d = a-t)
    (h : 0 < oddsScore F t d b c r) : p < mix F p a b c := by
  have hq : 0 < 1-p := by linarith
  have eq : mix F p a b c - p = p*(1-p)^2 * oddsScore F t d b c r := by
    unfold mix oddsScore
    rw [← ht,hd,neg_sub,hr]
    field_simp
    ring
  rw [← sub_pos,eq]
  exact mul_pos (by positivity) h

theorem credit_pair (h : Credit p F) (hp : 1/4 < p) (hu : p < 1/3)
    (hc : 0 < c) (hb : c ≤ b) (ha : b ≤ a) (ht : t = p*(a+b+c))
    (hd : d = a-t) (hr : (1-p)*r = p) :
    r*(1-F (-d)) ≤ F (t-b) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1-p := by linarith
  have he : p ≤ (1-p)*F (t-b)+p*F (t-a) := by
    rcases le_or_gt t b with hy|hy
    · have h1 := h.central.trans (h.mono (sub_nonpos.mpr (hy.trans ha)))
      have h2 := h.central.trans (h.mono (sub_nonpos.mpr hy))
      linarith only [mul_le_mul_of_nonneg_left h1 hp0.le,mul_le_mul_of_nonneg_left h2 hq.le]
    let u := (t-b)/p
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy.le) hp0.le
    have hu' : p*u = t-b := mul_div_cancel₀ _ hp0.ne'
    have hda : t-a ≤ t-b-u := by
      apply le_of_mul_le_mul_left _ hp0
      rw [mul_sub p (t-b),hu',ht]
      linarith only [mul_le_mul_of_nonneg_right hu.le (show 0 ≤ 2*b+c by linarith),hb]
    have h2 := h.opposite u hu0
    rw [hu'] at h2
    exact h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.mono hda) hp0.le))
  apply le_of_mul_le_mul_left _ hq
  rw [← mul_assoc,hr,hd,neg_sub]
  linarith only [he]

set_option maxHeartbeats 800000 in
theorem odds_lower (h : Credit p F) (hle : ∀ t, F t ≤ 1)
    {x y s u T B C P D E G H : ℝ}
    (hx : 0 ≤ x) (hxr : x ≤ r) (hy : r ≤ y) (hy' : y ≤ 1/2)
    (hp : 2*x/3 ≤ p) (hr : 0 < r)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hu : 0 ≤ u)
    (hcr : r*(1-F (-d)) ≤ F (t-b))
    (hT : t ≤ T) (hB : t-b ≤ B) (hC : t-c ≤ C) (hP : t-b-c ≤ P)
    (hD : -d ≤ D) (hD' : D ≤ 0) (hE : -d-b ≤ E) (hG : -d-c ≤ G) (hH : -d-b-c ≤ H) :
    (4-4*y)*F T + (1-s)*F B + F C + x*F P +
      (1-x*s)*F D + y*F E + y*F G + y^2*F H - (1+y)^2 +
      s*x + u*(2*x/3-F D) ≤ oddsScore F t d b c r := by
  have h1 : (4-4*y)*F T ≤ F t / r := by
    have hi : (4-4*y)*r ≤ 1 := by
      linarith only [sq_nonneg (1-2*r),mul_le_mul_of_nonneg_right hy hr.le]
    rw [le_div_iff₀ hr, mul_right_comm]
    exact (mul_le_of_le_one_left (h.nn _) hi).trans (h.mono hT)
  have h2 : (1-s)*F B + (1-x*s)*F D + s*x ≤ F (t-b) + F (-d) := by
    have hc := (mul_le_mul_of_nonneg_right hxr (sub_nonneg.mpr (hle (-d)))).trans hcr
    have hv : 0 ≤ 1-x*s := by
      linarith only [mul_le_of_le_one_right hx hs',hxr,hy,hy']
    linarith only [mul_le_mul_of_nonneg_left hc hs,
      mul_le_mul_of_nonneg_left (h.mono hB) (sub_nonneg.mpr hs'),
      mul_le_mul_of_nonneg_left (h.mono hD) hv]
  have h3 := mul_le_mul hxr (h.mono hP) (h.nn _) hr.le
  have h4 {z v i j : ℝ} (hz : z ≤ v) (hi : 0 ≤ i) (hij : i ≤ j) :
      j*F v-j ≤ i*F z-i := by
    linarith only [mul_le_mul_of_nonneg_left (h.mono hz) hi,
      mul_nonneg (sub_nonneg.mpr hij) (sub_nonneg.mpr (hle v))]
  have h5 := mul_nonpos_of_nonneg_of_nonpos hu
    (sub_nonpos.mpr (hp.trans (h.central.trans (h.mono hD'))))
  unfold oddsScore
  linarith only [h1,h2,h.mono hC,h3,h4 hE hr.le hy,h4 hG hr.le hy,
    h4 hH (sq_nonneg r) (pow_le_pow_left₀ hr.le hy 2),h5]

end
end ManickamMiklosSinghi.Triple
