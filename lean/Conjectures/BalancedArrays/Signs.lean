import Conjectures.BalancedArrays.Sectors

/-! Comparing two heights at a root. -/
namespace BalancedArrays
noncomputable section
open Finset Polynomial
variable {n d r m : ℕ} {T L : ℝ}

/-- The coefficient ratio g, extended by one off support. -/
def share (p q : ℝ[X]) (j : ℕ) :=
  if q.coeff j = 0 then (1:ℝ) else p.coeff j / q.coeff j

structure Loss (p q : ℝ[X]) (x : ℝ) : Prop where
  nn : 0 ≤ x
  deg : p.natDegree ≤ q.natDegree
  id : ∀ i, p.coeff i = share p q i * q.coeff i
  low : ∀ i, 1 - x*i ≤ share p q i
  high : ∀ i, share p q i ≤ 1
  drop : ∀ i < p.natDegree, (1+x)*share p q (i+1) ≤ share p q i

namespace Params

variable (h : Params d r)
include h

theorem miss_linear (n : ℕ) {i : ℕ} (hi : i < D n d r) :
    (1+(d:ℝ)/(n+1)) * R (P n d r) i ≤ R (P (n+1) d r) i := by
  have hn := hi.trans_le (h.d_le n)
  have he : 0 < (n:ℝ)-i := sub_pos.mpr (by exact_mod_cast hn)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (h.rnn n _)) (h.miss n hi)
  exact (linear_factor d (by positivity : 0 < (n:ℝ)+1)).trans
    (factor_anti d he (by linarith [(Nat.cast_nonneg (α:=ℝ) i)]))

theorem loss (n : ℕ) : Loss (P n d r) (P (n+1) d r) (d/(n+1:ℝ)) := by
  have hb (i : ℕ) :
      ((i:ℝ))*a (n+1) d r i ≤ (n+1:ℝ)*((a (n+1) d r i:ℝ)-a n d r i) ∧
      (n+1:ℝ)*((a (n+1) d r i:ℝ)-a n d r i) ≤ (d:ℝ)*i*a (n+1) d r i := by
    have hh := used_bounds n d r i h.dim
    constructor
    · exact_mod_cast hh.1
    exact_mod_cast hh.2
  have hd := (h.d_succ n).1
  refine ⟨by positivity,by rw [h.deg,h.deg]; exact hd,?_,?_,?_,?_⟩
  · intro i
    unfold share
    split
    · rename_i hz
      have hh := (h.support (n+1) i).not.mp (not_lt.mpr hz.le)
      rw [hz,mul_zero,h.off n (by omega)]
    exact (div_mul_cancel₀ _ (by assumption)).symm
  · intro i
    unfold share
    split
    · exact sub_le_self _ (by positivity)
    rename_i hn
    have hp : 0 < (P (n+1) d r).coeff i := lt_of_le_of_ne (h.regular _ |>.nn _) (Ne.symm hn)
    rw [le_div_iff₀ hp,h.coeff,h.coeff]
    field_simp
    linarith [(hb i).2]
  · intro i
    unfold share
    split
    · exact le_rfl
    rename_i hn
    have hp : 0 < (P (n+1) d r).coeff i := lt_of_le_of_ne (h.regular _ |>.nn _) (Ne.symm hn)
    rw [div_le_iff₀ hp,h.coeff,h.coeff,one_mul]
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<n+1 by positivity)
    linarith [(hb i).1, show 0 ≤ (i:ℝ)*a (n+1) d r i by positivity]
  intro i hi
  rw [h.deg] at hi
  have h₁ := (h.support (n+1) i).mpr (hi.le.trans hd)
  have h₂ := (h.support (n+1) (i+1)).mpr (Nat.le_trans hi hd)
  have h₃ := (h.support n i).mpr hi.le
  have hh := h.miss_linear n hi
  unfold R at hh
  simp only [share, ite_eq_right h₁.ne', ite_eq_right h₂.ne']
  field_simp at hh ⊢
  linarith

end Params

variable {p q : ℝ[X]} {x t : ℝ} {i : ℕ}

theorem Loss.dist (h : Loss p q x) (j i : ℕ) :
    |share p q j - share p q i| ≤ x * max (j:ℝ) i := by
  rw [abs_le]
  have H := mul_le_mul_of_nonneg_left (le_max_left (j:ℝ) i) h.nn
  have H' := mul_le_mul_of_nonneg_left (le_max_right (j:ℝ) i) h.nn
  constructor <;> linarith [h.low j,h.low i,h.high j,h.high i]

def diff (p q : ℝ[X]) (t : ℝ) (i j : ℕ) :=
  (share p q j-share p q i) * w q t j

theorem Loss.at_root (h : Loss p q x) (ht : q.eval (-t) = 0) (i : ℕ) :
    p.eval (-t) = alt (diff p q t i) (q.natDegree+1) := by
  have he : alt (w p t) (p.natDegree+1) = alt (w p t) (q.natDegree+1) := by
    apply sum_subset (range_mono (Nat.succ_le_succ h.deg))
    intro j _ hj
    rw [mem_range] at hj
    simp [w,coeff_eq_zero_of_natDegree_lt (p:=p) (n:=j) (by omega)]
  rw [eval_alt,he]
  rw [eval_alt] at ht
  rw [show alt (w p t) (q.natDegree+1) =
    alt (w p t) (q.natDegree+1) - share p q i * alt (w q t) (q.natDegree+1) by rw [ht]; ring]
  unfold alt
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold diff w
  rw [h.id j]
  ring

theorem Test.later (h : Test T L) (hp : Regular p) {s s' : ℕ} (hs : s ≤ p.natDegree) (hs' : s ≤ s')
    (hg : Spaced p s T) {v : ℕ → ℝ} (hv : Initial q s' v) (hw : Window q s' L v)
    (hr : ∀ i < s, R p i ≤ R q i)
    (hc : ∀ i < s, 0 < (-1:ℝ)^i * p.eval (-(v i))) :
    ∃ u, Initial p s u ∧ Window p s L u ∧ ∀ i < s, v i < u i := by
  have ht (i) (hi : i < s) : ∃ t, v i < t ∧ p.eval (-t) = 0 ∧
      1 < L * (t * R p i) ∧ t * R p i < L := by
    have hpos := hp.rpos (hi.trans_le hs)
    have hhi := hi.trans_le hs'
    have hlt : v i < L/R p i := (lt_div_iff₀ hpos).mpr
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hr _ hi) (hv.pos _ hhi).le) (hw.hi _ hhi))
    by_cases h₁ : 1 < L*(v i * R p i)
    · obtain ⟨t, h₁', h₂', he⟩ := root_between hlt.le (hc i hi) (h.signs hp hs hg i hi).2
      have hl : 0 < L := by linarith [h.low]
      exact ⟨t,h₁',he,h₁.trans (mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_right h₁' hpos) hl),(lt_div_iff₀ hpos).mp h₂'⟩
    obtain ⟨t,he,ht,hb⟩ := h.root hp hs hg i hi
    have hl : 0 < L := by linarith [h.low]
    refine ⟨t,?_,he,ht,hb⟩
    exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left ((not_lt.mp h₁).trans_lt ht)
      hl.le) hpos.le
  choose! u hu using ht
  have hh : Window p s L u :=
    ⟨fun i hi => (hu i hi).2.2.1,fun i hi => (hu i hi).2.2.2⟩
  exact ⟨u,h.finish hp hs hg (fun i hi => (hu i hi).2.1) hh,hh,fun i hi => (hu i hi).1⟩

end
end BalancedArrays
