import Conjectures.YiboGaoWeylConvexBalance.Interpolation

namespace YiboGaoWeylConvexBalance.Caps

/-! Two pointwise inequalities for projected caps. -/

open MeasureTheory Set Real
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι] (Q : Set (ι → ℝ)) (i : ι)

def cap (s : ℝ) := Q ∩ {x | x i ≤ s}

def fraction (s : ℝ) := volume.real (cap Q i s) / volume.real Q

def nth (p : ℝ) (n : ℕ) := p ^ (n⁻¹ : ℝ)

def root (s : ℝ) := nth (volume.real (cap Q i s)) (Fintype.card ι) /
  nth (volume.real Q) (Fintype.card ι)

lemma root_pow (s : ℝ) : fraction Q i s = root Q i s ^ Fintype.card ι := by
  unfold fraction root nth
  rw [div_pow,rpow_inv_natCast_pow measureReal_nonneg Fintype.card_pos.ne',
    rpow_inv_natCast_pow measureReal_nonneg Fintype.card_pos.ne']

variable {Q i}

lemma cap_compact (k : IsCompact Q) (i : ι) (s : ℝ) : IsCompact (cap Q i s) :=
  k.inter_right (isClosed_le (continuous_apply i) continuous_const)

lemma cap_convex (cv : Convex ℝ Q) (i : ι) (s : ℝ) : Convex ℝ (cap Q i s) := by
  intro x hx y hy a b ha hb sum
  refine ⟨cv hx.1 hy.1 ha hb sum,?_⟩
  change a * x i + b * y i ≤ s
  exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
    (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by rw [← add_mul,sum,one_mul])

lemma secant (bm : BM ι) (k : IsCompact Q) (cv : Convex ℝ Q)
    {l : ℝ} (low : ∃ x ∈ Q, x i = l) (a b : ℝ)
    (la : l ≤ a) (an : a < 0) (bp : 0 < b) :
    b * root Q i a - a * root Q i b ≤ (b-a)*root Q i 0 := by
  let n := Fintype.card ι
  let U (s : ℝ) := nth (volume.real (cap Q i s)) n
  let v := nth (volume.real Q) n
  let u := b / (b-a)
  let t := -a / (b-a)
  have p : 0 < b-a := by linarith
  have up : 0 ≤ u := by unfold u; positivity
  have tp : 0 ≤ t := div_nonneg (by linarith) p.le
  have sum : u+t = 1 := by unfold u t; field_simp <;> ring
  have eq : u*a+t*b = 0 := by unfold u t; field_simp <;> ring
  have nn (s) : 0 ≤ U s := rpow_nonneg measureReal_nonneg _
  have E (s) : U s ^ n = volume.real (cap Q i s) :=
    rpow_inv_natCast_pow measureReal_nonneg Fintype.card_pos.ne'
  have ne (s) (h : l ≤ s) : (cap Q i s).Nonempty := by
    obtain ⟨x,hx,e⟩ := low
    exact ⟨x,hx,e.trans_le h⟩
  have est : (u * U a + t * U b) ^ n ≤ U 0 ^ n := by
    rw [E 0]
    refine interpolation bm (cap_compact k i a) (cap_compact k i b) (cap_compact k i 0)
      (cap_convex cv _ _) (cap_convex cv _ _) (cap_convex cv _ _)
      (ne _ la) (ne b (by linarith)) up tp sum (nn _) (nn _) (E _) (E _) ?_
    intro x hx y hy
    refine ⟨cv hx.1 hy.1 up tp sum,?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 up)
      (mul_le_mul_of_nonneg_left hy.2 tp)).trans_eq eq
  have w : u*U a+t*U b ≤ U 0 := by
    by_contra! h
    exact est.not_gt (pow_lt_pow_left₀ h (nn 0) Fintype.card_pos.ne')
  have num : b * U a - a * U b ≤ (b-a) * U 0 := by
    unfold u t at w
    field_simp at w
    linarith
  change b*(U a/v)-a*(U b/v) ≤ (b-a)*(U 0/v)
  rw [← mul_div_assoc,← mul_div_assoc a,← sub_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right num (rpow_nonneg measureReal_nonneg _)

lemma dilation (k : IsCompact Q) (cv : Convex ℝ Q) (p : 0 < volume.real Q)
    (high : ∃ x ∈ Q, x i = 1) (s t : ℝ) (_ : 0 ≤ s)
    (st : s ≤ t) (t1 : t ≤ 1) (s1 : s < 1) :
    (1-fraction Q i s) * ((1-t)/(1-s))^Fintype.card ι ≤ 1-fraction Q i t := by
  let R (z : ℝ) := Q \ {x | x i ≤ z}
  have eq (z : ℝ) : 1 - fraction Q i z = volume.real (R z) / volume.real Q := by
    have e : volume.real (cap Q i z) + volume.real (R z) = volume.real Q :=
      measureReal_inter_add_sdiff (measurableSet_le (measurable_pi_apply i)
        measurable_const) k.measure_lt_top.ne
    unfold fraction
    field_simp
    linarith
  rw [eq,eq]
  let d := (1-t)/(1-s)
  have non : 0 ≤ d := div_nonneg (by linarith) (by linarith)
  have pos : 0 < 1-s := by linarith
  have le : d ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  have bound : d ^ Fintype.card ι * volume.real (R s) ≤ volume.real (R t) := by
    rcases non.eq_or_lt with h|h
    · rw [← h,zero_pow Fintype.card_pos.ne',zero_mul]
      exact measureReal_nonneg
    obtain ⟨x,hx,e⟩ := high
    apply shrink (ne_of_lt ((measure_mono sdiff_subset).trans_lt k.measure_lt_top)) x non
    rintro y ⟨hy,off⟩
    refine ⟨cv hx hy (sub_nonneg.mpr le) non (sub_add_cancel _ _),?_⟩
    have n : s < y i := lt_of_not_ge off
    change ¬ (1-d)*x i + d*y i ≤ t
    have g : d * (1-s) = 1-t := div_mul_cancel₀ _ pos.ne'
    rw [e]
    linarith [mul_lt_mul_of_pos_left n h]
  rw [mul_comm,← mul_div_assoc]
  exact div_le_div_of_nonneg_right bound p.le

end

end YiboGaoWeylConvexBalance.Caps
