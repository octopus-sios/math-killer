import Conjectures.YiboGaoWeylConvexBalance.Moment

namespace YiboGaoWeylConvexBalance.Gaps

/-! The small moment wall in the actual convex set. In D the start
heights are 2 at both prongs, costing two extra integer units in
the weighted sum. Seven active walls have weight at least twelve. -/

open Finset Cuts Peaks
variable {B W : Type} [Group W] [Fintype B] {M : CoxeterMatrix B}
  {e : ℤ} (m : Model M e) (cs : CoxeterSystem M W)

noncomputable section
open Classical

/-- The selected cut is on a simple wall at a chamber in C. Its
negative values are precisely the chambers on the far side. -/
def Witness (C : Finset W) (x : W) (i : B) (a b : ℤ) :=
  x ∈ C ∧ cs.simple i * x ∈ C ∧
  (∀ y : W, away cs x i y ↔ m.value cs (y*x⁻¹) i < 0) ∧
  (sector cs C x i).Nonempty ∧ 2 * (sector cs C x i).card ≤ C.card ∧
  b * m.moment cs C x i ≤ a * C.card

theorem select [Finite W] {C : Finset W} (cv : Cuts.Convex cs C)
    (hn : 1 < C.card) (bad : ¬AtLeast cs C 6)
    {a b : ℤ} (pick : ∀ x : W, 7 ≤ (active cs C x).card →
      ∃ i ∈ active cs C x, b * m.moment cs C x i ≤ a * C.card) :
    ∃ x i, Witness m cs C x i a b := by
  obtain ⟨x,hx,best⟩ := C.exists_min_image (cost cs C) (card_pos.mp (by omega))
  have small := sector_minority cs cv hx best
  obtain ⟨i,hi,g⟩ := pick x (many_active cs cv hn hx small (by decide : 3 ≤ 6) bad)
  have non := (mem_filter.mp hi).2
  exact ⟨x,i,hx,sector_neighbour cs cv hx i non,fun y =>
    m.toSystem.sign cs m.unit (y*x⁻¹) i,non,small i,g⟩

theorem plain [Finite W] {C : Finset W} (cv : Cuts.Convex cs C)
    (hn : 1 < C.card) (bad : ¬AtLeast cs C 6) (z : e = 0) :
    ∃ x i, Witness m cs C x i 1 1 := by
  apply select m cs cv hn bad
  intro x h
  simpa only [one_mul] using m.light_zero cs z (C := C) (x := x) (card_pos.mp (by omega))

lemma prong_loss (n : ℕ) (S : Finset (Fin (n+1))) :
    2 * (S.card : ℤ) ≤ ∑ i ∈ S, weight n i + 2 := by
  have eq (i : Fin (n+1)) :
      (2 : ℤ) = weight n i + (weight n i * height n i - weight n i) := by
    unfold weight height
    split_ifs <;> norm_num
  have u := sum_congr (s₁ := S) rfl (fun i _ => eq i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at u
  have le : ∑ i ∈ S, (weight n i * height n i - weight n i) ≤
      ∑ i, (weight n i * height n i - weight n i) := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _
    unfold weight height
    split_ifs <;> norm_num
  conv_rhs at le => rw [sum_sub_distrib]
  have extra : ∑ i, weight n i * height n i ≤ ∑ i, weight n i + 2 := (modelD n).excess
  linarith

theorem fork [Finite W] {n : ℕ} (sys : CoxeterSystem (forkD n) W)
    {C : Finset W} (cv : Cuts.Convex sys C) (hn : 1 < C.card)
    (bad : ¬AtLeast sys C 6) :
    ∃ x i, Witness (modelD n) sys C x i 7 6 := by
  apply select _ sys cv hn bad
  intro x h
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (active sys C x).card by omega)
  have b : 6 * (2 : ℤ) ≤ ∑ i ∈ active sys C x, weight n i := by
    have := prong_loss n (active sys C x)
    omega
  obtain ⟨i,hi,t⟩ := (modelD n).light sys (C := C) (x := x) ⟨j,hj⟩ 6 (by decide) b
  exact ⟨i,hi,by omega⟩

end

end YiboGaoWeylConvexBalance.Gaps
