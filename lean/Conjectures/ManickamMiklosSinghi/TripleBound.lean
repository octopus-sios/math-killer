import Conjectures.ManickamMiklosSinghi.TripleCredit

/-! A variance test in the three-coordinate reduction.
No regularity of the residual weights is needed. -/
namespace ManickamMiklosSinghi.Triple
noncomputable section

variable {F : ℝ → ℝ} {a b c p s t : ℝ}

def Lower (F : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ x u : ℝ, 0 ≤ u → u*s ≤ x → u^2/(1+u^2) ≤ F (-x)

theorem weighted (h : Credit p F) (hp : 1/4 ≤ p) (hu : p < 1/3)
    (hc : 0 ≤ c) (hb : c ≤ b) (ha : b ≤ a) (ht : t = p*(a+b+c)) :
    p + (1-2*p)*F (t-a) ≤ (1-p)*(F (t-a)+F (t-b)+F (t-c)) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1-p := by linarith
  have he : p ≤ (1-p)*F (t-b)+p*F (t-a) := by
    rcases le_or_gt t b with hy|hy
    · have h1 := h.central.trans (h.mono (sub_nonpos.mpr (hy.trans ha)))
      have h2 := h.central.trans (h.mono (sub_nonpos.mpr hy))
      linarith only [mul_le_mul_of_nonneg_left h1 hp0.le,mul_le_mul_of_nonneg_left h2 hq]
    let d := (t-b)/p
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hy.le) hp0.le
    have hd' : p*d = t-b := mul_div_cancel₀ _ hp0.ne'
    have hda : t-a ≤ t-b-d := by
      apply le_of_mul_le_mul_left _ hp0
      rw [mul_sub p (t-b),hd',ht]
      linarith only [mul_le_mul_of_nonneg_right hu.le (show 0 ≤ 2*b+c by linarith),hb]
    have h2 := h.opposite d hd
    rw [hd'] at h2
    exact h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.mono hda) hp0.le))
  linarith only [he,mul_nonneg hq (h.nn (t-c))]

theorem single_small (h : Credit p F) (hp : 1/4 ≤ p) (hu : p < 1/3)
    (hc : 0 ≤ c) (hb : c ≤ b) (ha : b ≤ a) (ht : t = p*(a+b+c))
    (hs : 0 < s) (hL : Lower F s) (hb' : 8*s ≤ b) :
    1-2*p+p*(1/10) < (1-p)*(F (t-a)+F (t-b)+F (t-c)) := by
  have hq : 0 ≤ 1-p := by linarith
  have h12 : 2*p ≤ F (t-a) + F (t-b) := by
    rw [ht]
    exact first_two h (by linarith) hu hc hb ha
  rcases le_or_gt t c with hl|hl
  · have h3 := h.central.trans (h.mono (sub_nonpos.mpr hl))
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h12 h3) hq, hp,
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hu.le)]
  rcases le_or_gt (31/100) p with hp'|hp'
  · linarith only [mul_le_mul_of_nonneg_left (add_le_add h12 (h.nn (t-c))) hq,
      hp',mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hu.le)]
  apply lt_of_lt_of_le _ (weighted h hp hu hc hb ha ht)
  have he : (1-3*p)*b ≤ (1-p)*(a-t) := by
    linarith only [ht,mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-2*p by linarith),
      mul_lt_mul_of_pos_left hl (show 0 < p by linarith)]
  have he' := (mul_le_mul_of_nonneg_left hb' (show 0 ≤ 1-3*p by linarith)).trans he
  have h2p : 0 ≤ 1-2*p := by linarith
  rw [← neg_sub a t]
  rcases le_or_gt p (3/10) with h'|h'
  · have hd : 8/7*s ≤ a-t := by
      apply le_of_mul_le_mul_left _ (show 0 < 1-p by linarith)
      linarith only [he',mul_le_mul_of_nonneg_right h' hs.le]
    linarith only [hp,mul_le_mul_of_nonneg_left (hL _ _ (by norm_num) hd) h2p]
  have hd : 4/5*s ≤ a-t := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-p by linarith)
    linarith only [he',mul_le_mul_of_nonneg_right hp'.le hs.le,hs]
  linarith only [h',mul_le_mul_of_nonneg_left (hL _ _ (by norm_num) hd) h2p]

theorem combine (h : Credit p F) (hp : 1/4 ≤ p) (hu : p < 1/3)
    (ht : t = p*(a+b+c)) {z : ℝ}
    (h1 : 1-2*p+p*z < (1-p)*(F (t-a)+F (t-b)+F (t-c)))
    (h2 : (1-F (t-b-c))+(1-F (t-a-c))+(1-F (t-a-b))+(1-F (t-a-b-c))/2 ≤ z)
    (h3 : F (t-a-b-c) ≤ 1) : p < mix F p a b c := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1-p := by linarith
  have hh := mul_lt_mul_of_pos_left h1 (mul_pos hp0 hq)
  have hl := mul_le_mul_of_nonneg_left h2 (show 0 ≤ p^2*(1-p) by positivity)
  have hx := mul_nonneg (show 0 ≤ p^2*(1-3*p) from
    mul_nonneg (sq_nonneg _) (by linarith)) (sub_nonneg.mpr h3)
  unfold mix
  rw [← ht]
  linarith only [hh,hl,hx,mul_nonneg (pow_nonneg hq.le 3) (h.nn t)]

/-- If the second exposed coordinate is at least eight residual standard
deviations, a losing example has to have a large *first* margin. -/
theorem separated (h : Credit p F) (hp : 1/4 ≤ p) (hu : p < 1/3)
    (hc : 0 ≤ c) (hb : c ≤ b) (ha : b ≤ a) (ht : t = p*(a+b+c))
    (hs : 0 < s) (hL : Lower F s) (hle : ∀ x, F x ≤ 1)
    (hb' : 8*s ≤ b) (hd : a-t ≤ 33/8*s) :
    p < mix F p a b c := by
  have h1 : b-c ≤ 3*(a-t) := by
    linarith only [ht,mul_le_mul_of_nonneg_right hu.le
      (show 0 ≤ a+b+c by linarith),ha]
  have h2 : 2*t ≤ a-t+b+c := by
    linarith only [ht,mul_le_mul_of_nonneg_right hu.le
      (show 0 ≤ a+b+c by linarith)]
  have h3 : 0 ≤ a-t := by linarith
  have hlow (u x : ℝ) (hu' : 0 ≤ u) (hx : u*s ≤ -x) :
      1-F x ≤ 1/(1+u^2) := by
    have hh := hL _ u hu' hx
    rw [neg_neg] at hh
    rw [sub_le_comm]
    exact le_trans (le_of_eq (by field_simp; ring)) hh
  have hAB := hlow 8 (t-a-b) (by norm_num) (by linarith)
  have hABC := hlow 8 (t-a-b-c) (by norm_num) (by linarith)
  rcases le_or_gt (a-t) (3/2*s) with hd'|hd'
  · refine combine h hp hu ht (single_small h hp hu hc hb ha ht hs hL hb') ?_ (hle _)
    linarith only [hAB,hABC,hlow 5 (t-b-c) (by norm_num) (by linarith),
      hlow 5 (t-a-c) (by norm_num) (by linarith)]
  refine combine h hp hu ht (z:=3/8) ?_ ?_ (hle _)
  · apply lt_of_lt_of_le _ (weighted h hp hu hc hb ha ht)
    rw [← neg_sub a t]
    linarith only [hp,mul_le_mul_of_nonneg_left (hL _ _ (by norm_num) hd'.le)
      (show 0 ≤ 1-2*p by linarith)]
  linarith only [hAB,hABC,hlow (31/16) (t-b-c) (by norm_num) (by linarith),
    hlow (8/3) (t-a-c) (by norm_num) (by linarith)]

end
end ManickamMiklosSinghi.Triple
