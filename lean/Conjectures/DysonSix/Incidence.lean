import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
A finite-window sum of squares. We need only the four-root, two-tail part
of the ansatz: there is no search assumption on the functions in this file.
All vertex sets here are sets of vertices of the ambient graph.
-/

namespace DysonSix

open Finset
variable {V : Type*} [DecidableEq V]

/-- Number of extensions from a prescribed vertex set to a window. -/
theorem extensions {U S : Finset V} (hS : S ⊆ U) {k : ℕ} (hk : S.card ≤ k) :
    ((U.powersetCard k).filter (fun T => S ⊆ T)).card =
      (U.card - S.card).choose (k - S.card) := by
  calc
    _ = ((U \ S).powersetCard (k-S.card)).card := by
      refine Finset.card_bij' (fun T _ => T \ S) (fun A _ => A ∪ S) ?_ ?_ ?_ ?_
      · intro T hT
        obtain ⟨hT, hST⟩ := Finset.mem_filter.mp hT
        obtain ⟨hTU, hTk⟩ := Finset.mem_powersetCard.mp hT
        exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hTU (fun _ h => h),
          by rw [Finset.card_sdiff_of_subset hST, hTk]⟩
      · intro A hA
        obtain ⟨has, hac⟩ := Finset.mem_powersetCard.mp hA
        have hd : Disjoint A S := Finset.disjoint_left.mpr fun _ ha => (Finset.mem_sdiff.mp (has ha)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.union_subset (has.trans Finset.sdiff_subset) hS,
            by rw [Finset.card_union_of_disjoint hd, hac]; omega⟩, Finset.subset_union_right⟩
      · intro T hT
        have hST := (Finset.mem_filter.mp hT).2
        ext a
        simp only [Finset.mem_union, Finset.mem_sdiff]
        specialize @hST a
        tauto
      · intro A hA
        have hAS := (Finset.mem_powersetCard.mp hA).1
        ext a
        have h := fun (h : a ∈ A) => (Finset.mem_sdiff.mp (hAS h)).2
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
    _ = _ := by rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hS]

/-- Denominator 1640 = lcm (1,40,820). -/
def weight (P Q : Finset V) : ℤ :=
  if (P ∩ Q).card = 0 then 1640 else if (P ∩ Q).card = 1 then 41 else 2

abbrev Kernel (V : Type*) := Finset V → Finset V → Finset V → ℤ

/-- All ordered pairs of two-sets outside a fixed four-set. -/
def score (K : Kernel V) (W : Finset V) : ℤ :=
  ∑ R ∈ W.powersetCard 4, ∑ P ∈ (W \ R).powersetCard 2, ∑ Q ∈ (W \ R).powersetCard 2,
    weight P Q * K R P Q

private theorem restrictSum (f : Finset V → ℤ) {W U : Finset V} (h : W ⊆ U)
    (k : ℕ) :
    ∑ S ∈ W.powersetCard k, f S = ∑ S ∈ U.powersetCard k, if S ⊆ W then f S else 0 := by
  rw [← sum_filter]
  congr 1
  ext s
  simp only [mem_filter, mem_powersetCard]
  exact ⟨fun a => ⟨⟨a.1.trans h, a.2⟩, a.1⟩, fun a => ⟨a.2, a.1.2⟩⟩

private theorem ambient (K : Kernel V) {W U : Finset V} (h : W ⊆ U) :
    score K W =
      ∑ R ∈ U.powersetCard 4, ∑ P ∈ (U \ R).powersetCard 2, ∑ Q ∈ (U \ R).powersetCard 2,
        if R ∪ (P ∪ Q) ⊆ W then weight P Q * K R P Q else 0 := by
  unfold score
  rw [restrictSum _ h]
  apply sum_congr rfl
  intro R _
  simp only [union_subset_iff]
  split_ifs with hr
  · have sub : W \ R ⊆ U \ R := sdiff_subset_sdiff h (fun _ a => a)
    rw [restrictSum _ sub]
    apply sum_congr rfl
    intro P hp
    have aux (S : Finset V) (hs : S ∈ (U \ R).powersetCard 2) :
        S ⊆ W \ R ↔ S ⊆ W := by
      refine ⟨fun h => h.trans sdiff_subset, fun h x hx => mem_sdiff.mpr ⟨h hx, ?_⟩⟩
      exact (mem_sdiff.mp ((mem_powersetCard.mp hs).1 hx)).2
    simp only [aux P hp]
    by_cases hw : P ⊆ W
    · rw [ite_eq_left hw, restrictSum _ sub]
      apply sum_congr rfl
      intro Q hq
      simp only [aux Q hq, hr, hw, true_and]
    · simp [hw]
  · simp [hr]

theorem incidence (K : Kernel V) (U : Finset V) (n : U.card = 47) :
    ∑ W ∈ U.powersetCard 8, score K W =
      1640 * ∑ R ∈ U.powersetCard 4, ∑ P ∈ (U \ R).powersetCard 2,
        ∑ Q ∈ (U \ R).powersetCard 2, K R P Q := by
  calc
    _ = ∑ W ∈ U.powersetCard 8, ∑ R ∈ U.powersetCard 4, ∑ P ∈ (U \ R).powersetCard 2,
        ∑ Q ∈ (U \ R).powersetCard 2,
          if R ∪ (P ∪ Q) ⊆ W then weight P Q * K R P Q else 0 :=
      sum_congr rfl fun _ hw => ambient K (mem_powersetCard.mp hw).1
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro R hr
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro P hp
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro Q hq
      obtain ⟨rs, rc⟩ := mem_powersetCard.mp hr
      obtain ⟨ps, pc⟩ := mem_powersetCard.mp hp
      obtain ⟨qs, qc⟩ := mem_powersetCard.mp hq
      have sub := union_subset ps qs
      have hu := union_subset rs (sub.trans sdiff_subset)
      have hd : Disjoint R (P ∪ Q) := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (sub hy)).2 hx
      have hc : (R ∪ (P ∪ Q)).card + (P ∩ Q).card = 8 := by
        rw [card_union_of_disjoint hd, add_assoc, card_union_add_card_inter, rc, pc, qc]
      have hle := card_le_card (inter_subset_left (s₁ := P) (s₂ := Q))
      rw [← sum_filter, sum_const, nsmul_eq_mul, extensions hu (show _ ≤ 8 by omega),
        n, ← mul_assoc]
      congr 1
      unfold weight
      have : (P ∩ Q).card = 0 ∨ (P ∩ Q).card = 1 ∨ (P ∩ Q).card = 2 := by omega
      rcases this with e|e|e
      · rw [show (R ∪ (P ∪ Q)).card = 8 by omega, e]; decide
      · rw [show (R ∪ (P ∪ Q)).card = 7 by omega, e]; decide
      · rw [show (R ∪ (P ∪ Q)).card = 6 by omega, e]; decide

def gram {I : Type*} [Fintype I] (f : Finset V → Finset V → I → ℤ) : Kernel V :=
  fun R P Q => ∑ i, f R P i * f R Q i

theorem total {I : Type*} [Fintype I] (f : Finset V → Finset V → I → ℤ)
    (U : Finset V) (n : U.card = 47) :
    ∑ W ∈ U.powersetCard 8, score (gram f) W =
      1640 * ∑ R ∈ U.powersetCard 4, ∑ i,
        (∑ P ∈ (U \ R).powersetCard 2, f R P i) ^ 2 := by
  rw [incidence _ _ n]
  congr 1
  apply sum_congr rfl
  intro R _
  unfold gram
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm (s := Finset.univ)]
  apply sum_congr rfl
  intro P _
  rw [sum_comm]

theorem exists_nonneg {I : Type*} [Fintype I] (f : Finset V → Finset V → I → ℤ)
    (U : Finset V) (n : U.card = 47) :
    ∃ W ∈ U.powersetCard 8, 0 ≤ score (gram f) W := by
  by_contra! h
  have hn : (U.powersetCard 8).Nonempty := by
    rw [← card_pos, card_powersetCard, n]; decide
  have hn' : ∑ W ∈ U.powersetCard 8, score (gram f) W < 0 := by
    simpa using sum_lt_sum_of_nonempty hn h
  rw [total _ _ n] at hn'
  exact (not_lt_of_ge (mul_nonneg (by decide) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _))) hn'

end DysonSix
