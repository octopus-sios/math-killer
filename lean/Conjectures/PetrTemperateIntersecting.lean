import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum

/-! The Petr–Turek lightning bound on the upper half, and exact small dimensions. The unrestricted problem in general remains open. -/

namespace PetrTemperateIntersecting

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

def Intersecting (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B

def Temperate (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, (F.filter (· ⊆ A)).card ≤ 1 + A.card

def lightning (p : α) (k : ℕ) : Finset (Finset α) :=
  ((univ.powersetCard k).filter (p ∈ ·) ∪ univ.powersetCard (k+1)) ∪
    ((univ.powersetCard (k+2)).filter (p ∉ ·))

private theorem mem_lightning {A : Finset α} {p : α} {k : ℕ} :
    A ∈ lightning p k ↔
      (A.card = k ∧ p ∈ A) ∨ A.card = k + 1 ∨ (A.card = k + 2 ∧ p ∉ A) := by
  simp [lightning, Finset.mem_powersetCard]

theorem lightning_intersecting (p : α) (k : ℕ) (hn : Fintype.card α = 2*k) :
    Intersecting (lightning p k) := by
  intro A hA B hB hd
  have hle := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint hd, hn] at hle
  rcases mem_lightning.mp hA with hA | hA | hA <;>
    rcases mem_lightning.mp hB with hB | hB | hB
  all_goals first | exact Finset.disjoint_left.mp hd hA.2 hB.2 | omega

theorem lightning_temperate (p : α) {k : ℕ} (hk : 2 ≤ k) :
    Temperate (lightning p k) := by
  intro A hA
  have hpos : 1 ≤ A.card := by
    rcases mem_lightning.mp hA with h | h | h <;> omega
  have hs : (lightning p k).filter (· ⊆ A) ⊆ insert A (A.powersetCard (A.card - 1)) := by
    intro B hB
    obtain ⟨hm, hBA⟩ := Finset.mem_filter.mp hB
    by_cases heq : B = A
    · simp [heq]
    · have hlt : B.card < A.card := Finset.card_lt_card (lt_of_le_of_ne hBA heq)
      apply Finset.mem_insert_of_mem
      apply Finset.mem_powersetCard.mpr
      refine ⟨hBA, ?_⟩
      rcases mem_lightning.mp hA with ha | ha | ha <;>
        rcases mem_lightning.mp hm with hb | hb | hb
      all_goals first | exact False.elim (ha.2 (hBA hb.2)) | omega
  calc
    _ ≤ (insert A (A.powersetCard (A.card - 1))).card := Finset.card_le_card hs
    _ ≤ (A.powersetCard (A.card - 1)).card + 1 := Finset.card_insert_le _ _
    _ = 1 + A.card := by rw [Finset.card_powersetCard, Nat.choose_symm hpos, Nat.choose_one_right]; omega

private theorem avoid_card (p : α) (r : ℕ) :
    ((univ.powersetCard r).filter (p ∉ ·)).card = (Fintype.card α - 1).choose r := by
  have heq : (univ.powersetCard r).filter (p ∉ ·) = (univ.erase p).powersetCard r := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hc, hp⟩
      exact ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hp (h ▸ hx), Finset.mem_univ _⟩, hc⟩
    · rintro ⟨h, hc⟩
      exact ⟨hc, fun hp => (Finset.mem_erase.mp (h hp)).1 rfl⟩
  rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]

theorem lightning_card (p : α) {k : ℕ} (hk : 2 ≤ k) (hn : Fintype.card α = 2*k) :
    (lightning p k).card =
      (2*k).choose k / 2 + (2*k).choose (k+1) + (2*k-1).choose (k+2) := by
  let L := (univ.powersetCard k).filter (p ∈ ·)
  let M := (univ : Finset α).powersetCard (k+1)
  let H := ((univ : Finset α).powersetCard (k+2)).filter (p ∉ ·)
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset α).powersetCard k) (fun a => p ∈ a)
  rw [avoid_card, Finset.card_powersetCard, Finset.card_univ, hn] at hsplit
  have hsame : (2*k-1).choose (k-1) = (2*k-1).choose k := by
    have h := Nat.choose_symm (show k ≤ 2*k-1 by omega)
    rwa [show 2*k-1-k = k-1 by omega] at h
  have hpas : (2*k).choose k = (2*k-1).choose (k-1) + (2*k-1).choose k := by
    have h := Nat.choose_succ_succ (2*k-1) (k-1)
    simpa only [Nat.succ_eq_add_one, show 2*k-1+1 = 2*k by omega,
      show k-1+1 = k by omega] using h
  have hL : L.card = (2*k).choose k / 2 := by dsimp [L]; omega
  have dLM : Disjoint L M := Finset.disjoint_left.mpr (by
    intro a ha hb
    have h1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ha).1).2
    have h2 := (Finset.mem_powersetCard.mp hb).2
    omega)
  have dLH : Disjoint (L ∪ M) H := Finset.disjoint_left.mpr (by
    intro a ha hb
    have h3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hb).1).2
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
    · have h2 := (Finset.mem_powersetCard.mp ha).2
      omega)
  change ((L ∪ M) ∪ H).card = _
  rw [Finset.card_union_of_disjoint dLH, Finset.card_union_of_disjoint dLM, hL]
  simp [M, H, avoid_card, hn]

theorem lightning_lower_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ F : Finset (Finset (Fin (2*k))), Intersecting F ∧ Temperate F ∧
      F.card = (2*k).choose k / 2 + (2*k).choose (k+1) + (2*k-1).choose (k+2) := by
  let p : Fin (2*k) := ⟨0, by omega⟩
  exact ⟨lightning p k, lightning_intersecting p k (by simp), lightning_temperate p hk,
    lightning_card p hk (by simp)⟩

theorem upper_four (F : Finset (Finset (Fin 4))) (hi : Intersecting F) (ht : Temperate F) :
    F.card ≤ 7 := by
  classical
  by_cases h : univ ∈ F
  · have hh := ht _ h
    simp at hh
    omega
  · have empty_out : (∅ : Finset (Fin 4)) ∉ F := fun H => hi _ H _ H (by simp)
    let G := F.image (fun a => aᶜ)
    have hcard : G.card = F.card := Finset.card_image_of_injective _ compl_injective
    have hd : Disjoint F G := Finset.disjoint_left.mpr (by
      rintro a ha hG
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hG
      exact hi _ hb _ ha disjoint_compl_right)
    have h0 : (∅ : Finset (Fin 4)) ∉ F ∪ G := by
      simp [G, empty_out, h]
    have hle := Finset.card_le_univ (insert (∅ : Finset (Fin 4)) (F ∪ G))
    rw [Finset.card_insert_of_notMem h0, Finset.card_union_of_disjoint hd, hcard] at hle
    norm_num at hle
    omega

end PetrTemperateIntersecting

namespace PetrTemperateIntersecting

open Finset

variable {α : Type*} [DecidableEq α]


/-! ### Incidence counts and the chain average

Instead of introducing a probability space of chains, we average over immediate
predecessors. A summand supported on a strict subset then has exactly the right
binomial coefficient for the next step. -/

theorem above_count {U D : Finset α} (hd : D ⊆ U) {j : ℕ} (hj : D.card ≤ j) :
    ((U.powersetCard j).filter (D ⊆ ·)).card = (U.card-D.card).choose (j-D.card) := by
  have hc := card_sdiff_add_card_eq_card hd
  rw [← show (U \ D).card = U.card-D.card by omega, ← card_powersetCard]
  refine card_bij' (fun A _ => A \ D) (fun B _ => B ∪ D) ?_ ?_ ?_ ?_
  · intro A h
    obtain ⟨hA,hD⟩ := mem_filter.mp h
    obtain ⟨hu,ha⟩ := mem_powersetCard.mp hA
    have := card_sdiff_add_card_eq_card hD
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hu (Subset.refl _), by omega⟩
  · intro B h
    obtain ⟨hb,he⟩ := mem_powersetCard.mp h
    have hdis : Disjoint B D := disjoint_left.mpr fun x hx => (mem_sdiff.mp (hb hx)).2
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hb.trans sdiff_subset) hd,
      by rw [card_union_of_disjoint hdis]; omega⟩, subset_union_right⟩
  · intro A h
    exact sdiff_union_of_subset (mem_filter.mp h).2
  · intro B h
    have hb := (mem_powersetCard.mp h).1
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨h1,h2⟩ => h1.resolve_right h2, fun hx => ⟨Or.inl hx, (mem_sdiff.mp (hb hx)).2⟩⟩

def avgCost (F : Finset (Finset α)) (w : Finset α → ℚ) (A : Finset α) : ℚ :=
  ∑ D ∈ F.filter (· ⊆ A), w D / A.card.choose D.card

theorem avg_top {U : Finset α} {F : Finset (Finset α)}
    (hs : ∀ D ∈ F, D ⊆ U) (v : Finset α → ℚ) :
    avgCost F (fun D => (U.card.choose D.card : ℚ) * v D) U = ∑ D ∈ F, v D := by
  unfold avgCost
  rw [filter_true_of_mem hs]
  apply sum_congr rfl
  intro D hD
  have hp := Nat.choose_pos (card_le_card (hs D hD))
  field_simp

theorem avg_step (F : Finset (Finset α)) (w : Finset α → ℚ) {A : Finset α}
    (ha : A ∉ F) :
    (∑ x ∈ A, avgCost F w (A.erase x)) = A.card * avgCost F w A := by
  unfold avgCost
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro D hD
  by_cases hd : D ⊆ A
  · rw [ite_eq_left hd]
    have hlt : D.card < A.card := card_lt_card (lt_of_le_of_ne hd (by rintro rfl; contradiction))
    have hc : A.card - 1 + 1 = A.card := by omega
    have h0 := Nat.choose_pos (show D.card ≤ A.card - 1 by omega)
    have h1 := Nat.choose_pos hlt.le
    have id := Nat.choose_mul_succ_eq (A.card-1) D.card
    rw [hc] at id
    have eq : A.filter (fun x => D ⊆ A.erase x) = A \ D := by
      ext x
      simp only [mem_filter, mem_sdiff]
      exact and_congr_right fun _ => ⟨fun h hx => (mem_erase.mp (h hx)).1 rfl,
        fun h y hy => mem_erase.mpr ⟨by rintro rfl; contradiction, hd hy⟩⟩
    rw [← sum_filter, eq]
    calc
      _ = ∑ _x ∈ A \ D, w D / (A.card-1).choose D.card := by
        apply sum_congr rfl
        intro x hx
        rw [card_erase_of_mem (mem_sdiff.mp hx).1]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hd]
        have he : (((A.card-1).choose D.card : ℚ) * A.card) =
            (A.card.choose D.card : ℚ) * (↑(A.card - D.card) : ℚ) := by exact_mod_cast id
        field_simp
        linear_combination -w D * he
  · rw [ite_eq_right hd, mul_zero]
    apply sum_eq_zero
    intro x _
    exact ite_eq_right (fun h => hd (h.trans (erase_subset _ _)))

theorem avg_bound (F : Finset (Finset α)) (w : Finset α → ℚ)
    (G : Finset (Finset α)) (v : Finset α → ℚ) (b : ℚ) (t : ℕ) (U : Finset α)
    (base : ∀ A ⊆ U, A.card = t → avgCost F w A ≤ b + avgCost G v A)
    (hit : ∀ A ⊆ U, t < A.card → A ∈ F → avgCost F w A ≤ b + avgCost G v A)
    (g : ∀ D ∈ G, D.card ≤ t) (ht : t ≤ U.card) :
    avgCost F w U ≤ b + avgCost G v U := by
  suffices ∀ A ⊆ U, t ≤ A.card → avgCost F w A ≤ b + avgCost G v A from
    this U (Subset.refl _) ht
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro hU hA
    rcases hA.eq_or_lt with he|hl
    · exact base A hU he.symm
    by_cases h : A ∈ F
    · exact hit A hU hl h
    have h' : A ∉ G := fun ha => not_le.mpr hl (g A ha)
    have hn : (0:ℚ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
    apply le_of_mul_le_mul_left _ hn
    rw [mul_add, ← avg_step F w h, ← avg_step G v h', ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    exact ih _ (erase_ssubset hx) ((erase_subset x A).trans hU) (by rw [card_erase_of_mem hx]; omega)

theorem avg_hit {F : Finset (Finset α)} {A : Finset α} {w : Finset α → ℚ}
    (h : A ∈ F) {m : ℕ} (hm : (F.filter (· ⊆ A)).card ≤ 1 + m)
    {r : ℚ} (hr : 0 ≤ r)
    (strict : ∀ D ∈ F, D ⊂ A → w D / A.card.choose D.card ≤ r) :
    avgCost F w A ≤ w A + m*r := by
  let S := F.filter (· ⊆ A)
  have ha : A ∈ S := mem_filter.mpr ⟨h, Subset.refl _⟩
  have hs : (S.erase A).card ≤ m := by rw [card_erase_of_mem ha]; unfold S; omega
  unfold avgCost
  rw [← sum_erase_add _ _ ha, Nat.choose_self, Nat.cast_one, div_one, add_comm]
  apply add_le_add_right
  refine le_trans (sum_le_card_nsmul _ _ r ?_) ?_
  · intro D hD
    obtain ⟨hne,hd⟩ := mem_erase.mp hD
    obtain ⟨hf,hs⟩ := mem_filter.mp hd
    exact strict D hf (lt_of_le_of_ne hs hne)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hr

end PetrTemperateIntersecting

namespace PetrTemperateIntersecting

open Finset

variable {α : Type*} [DecidableEq α]


/-! ### Squared sums on adjacent layers

Use unnormalized sums, with counting measure on each layer. -/

def liftSum (U : Finset α) (j : ℕ) (f : Finset α → ℚ) (A : Finset α) : ℚ :=
  ∑ D ∈ U.powersetCard j with D ⊆ A, f D

def dropSum (U : Finset α) (j : ℕ) (g : Finset α → ℚ) (D : Finset α) : ℚ :=
  ∑ A ∈ U.powersetCard (j+1) with D ⊆ A, g A

theorem below_eq {U A : Finset α} (ha : A ⊆ U) (j : ℕ) :
    (U.powersetCard j).filter (· ⊆ A) = A.powersetCard j := by
  ext D
  simp only [mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans ha,h.2⟩,h.1⟩⟩

theorem lift_total (U : Finset α) {j i : ℕ} (hj : j ≤ i) (f : Finset α → ℚ) :
    ∑ A ∈ U.powersetCard i, liftSum U j f A =
      ((U.card-j).choose (i-j) : ℚ) * ∑ D ∈ U.powersetCard j, f D := by
  simp only [liftSum, sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro D hD
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hD
  rw [← sum_filter, sum_const, nsmul_eq_mul, above_count hs (hc.trans_le hj), hc]

theorem lift_adj (U : Finset α) (j : ℕ) (f g : Finset α → ℚ) :
    (∑ A ∈ U.powersetCard (j+1), liftSum U j f A * g A) =
      ∑ D ∈ U.powersetCard j, f D * dropSum U j g D := by
  simp only [liftSum, dropSum, sum_mul, mul_sum, sum_filter]
  rw [sum_comm]
  simp only [ite_mul, mul_ite, mul_zero, zero_mul]

private theorem incidence_sq {β γ : Type*} (S : Finset β) (T : Finset γ)
    (R : β → γ → Prop) [∀ x, DecidablePred (R x)] (f : β → ℚ) :
    (∑ y ∈ T, (∑ x ∈ S, if R x y then f x else 0)^2) =
      ∑ x ∈ S, ∑ z ∈ S, ((T.filter fun y => R x y ∧ R z y).card : ℚ) * (f x * f z) := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases h : R x y <;> simp [h, mul_comm]

private theorem common_count {U D E : Finset α} {j : ℕ}
    (hd : D ∈ U.powersetCard (j+1)) (he : E ∈ U.powersetCard (j+1)) :
    (((U.powersetCard (j+2)).filter fun A => D ⊆ A ∧ E ⊆ A).card : ℚ) =
      ((U.powersetCard j).filter fun A => A ⊆ D ∧ A ⊆ E).card +
      if D = E then (U.card : ℚ) - 2 * (j+1) else 0 := by
  obtain ⟨ds,dc⟩ := mem_powersetCard.mp hd
  obtain ⟨es,ec⟩ := mem_powersetCard.mp he
  have sm : D ∪ E ⊆ U := union_subset ds es
  have hu := card_le_card ds
  have hi := card_le_card (inter_subset_left (s₁ := D) (s₂ := E))
  have hs := card_union_add_card_inter D E
  simp only [← union_subset_iff, ← subset_inter_iff]
  rw [below_eq (inter_subset_left.trans ds), card_powersetCard]
  by_cases h : D = E
  · subst E
    rw [union_idempotent, inter_self, above_count ds (by omega), dc]
    simp only [ite_true, show j+2-(j+1) = 1 by omega, Nat.choose_one_right,
      Nat.choose_succ_self_right, Nat.cast_sub (show j+1 ≤ U.card by omega), Nat.cast_add, Nat.cast_one]
    ring
  rw [ite_eq_right h, add_zero]
  have hl : (D ∩ E).card < j+1 := by
    by_contra! hle
    exact h ((eq_of_subset_of_card_le inter_subset_left (dc.trans_le hle)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (ec.trans_le hle)))
  by_cases h0 : (D ∩ E).card = j
  · have hc : (D ∪ E).card = j+2 := by omega
    rw [above_count sm hc.le, hc, h0, Nat.choose_self, Nat.sub_self, Nat.choose_zero_right]
  · have hq : j+2 < (D ∪ E).card := by omega
    have hz : (U.powersetCard (j+2)).filter (D ∪ E ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      obtain ⟨ha,hb⟩ := mem_filter.mp hA
      exact hq.not_ge ((card_le_card hb).trans_eq (mem_powersetCard.mp ha).2)
    rw [hz, card_empty, Nat.choose_eq_zero_of_lt (by omega)]

theorem norm_identity (U : Finset α) (j : ℕ) (f : Finset α → ℚ) :
    (∑ A ∈ U.powersetCard (j+2), (liftSum U (j+1) f A)^2) =
      (∑ D ∈ U.powersetCard j, (dropSum U j f D)^2) +
      ((U.card : ℚ) - 2 * (j+1)) * ∑ D ∈ U.powersetCard (j+1), (f D)^2 := by
  simp only [liftSum, dropSum, sum_filter]
  rw [incidence_sq _ (U.powersetCard (j+2)) (fun x y => x ⊆ y) f,
    incidence_sq _ (U.powersetCard j) (fun x y => y ⊆ x) f,
    mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  calc
    _ = ∑ z ∈ U.powersetCard (j+1),
        ((((U.powersetCard j).filter fun y => y ⊆ x ∧ y ⊆ z).card : ℚ) * (f x * f z) +
         (if x = z then ((U.card : ℚ) - 2 * (j+1)) * (f x * f z) else 0)) := by
      apply sum_congr rfl
      intro z hz
      rw [common_count hx hz, add_mul, ite_mul, zero_mul]
    _ = _ := by rw [sum_add_distrib]; simp [hx, sq]

theorem centered (U : Finset α) (j : ℕ) (hj : j < U.card) (f : Finset α → ℚ)
    (hf : ∑ D ∈ U.powersetCard j, f D = 0) :
    ∑ A ∈ U.powersetCard (j+1), (liftSum U j f A)^2 ≤
      (j : ℚ) * (U.card - (j : ℚ) - 1) * ∑ D ∈ U.powersetCard j, (f D)^2 := by
  induction j generalizing f with
  | zero =>
    simp [powersetCard_zero] at hf
    simp [liftSum, sum_filter, powersetCard_zero, hf]
  | succ j ih =>
    let g := dropSum U j f
    have hg : ∑ D ∈ U.powersetCard j, g D = 0 := by
      have hh := lift_adj U j (fun _ => 1) f
      simp only [one_mul] at hh
      rw [← show (∑ A ∈ U.powersetCard (j+1), liftSum U j (fun _ => 1) A * f A) =
          ∑ D ∈ U.powersetCard j, g D from hh]
      rw [← mul_zero (↑(j+1) : ℚ), ← hf, mul_sum]
      apply sum_congr rfl
      intro A hA
      obtain ⟨hu,ha⟩ := mem_powersetCard.mp hA
      simp [liftSum, below_eq hu, card_powersetCard, ha]
    have hn := ih (by omega) g hg
    have hc := sum_mul_sq_le_sq_mul_sq (U.powersetCard (j+1)) (liftSum U j g) f
    rw [lift_adj] at hc
    change (∑ D ∈ U.powersetCard j, g D * g D)^2 ≤ _ at hc
    simp only [← sq] at hc
    have hs : 0 ≤ ∑ D ∈ U.powersetCard (j+1), (f D)^2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have hl : (∑ D ∈ U.powersetCard j, (g D)^2) ≤
        (j : ℚ) * (U.card - (j : ℚ) - 1) * ∑ D ∈ U.powersetCard (j+1), (f D)^2 := by
      by_cases h : 0 < ∑ D ∈ U.powersetCard j, (g D)^2
      · apply le_of_mul_le_mul_left _ h
        rw [← sq]
        exact hc.trans ((mul_le_mul_of_nonneg_right hn hs).trans_eq (by ring))
      · have : (j:ℚ) + 1 ≤ U.card := by exact_mod_cast hj.le
        exact (not_lt.mp h).trans (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hs)
    rw [norm_identity]
    change (∑ D ∈ U.powersetCard j, (g D)^2) + _ ≤ _
    push_cast
    linarith only [hl]

end PetrTemperateIntersecting

namespace PetrTemperateIntersecting

open Finset

variable {α : Type*} [DecidableEq α]


omit [DecidableEq α] in
private theorem center_sq (S : Finset α) (f : α → ℚ) (a : ℚ)
    (h : ∑ x ∈ S, (f x - a) = 0) :
    ∑ x ∈ S, (f x - a)^2 = (∑ x ∈ S, (f x)^2) - a * ∑ x ∈ S, f x := by
  rw [← sub_zero ((∑ x ∈ S, (f x)^2) - _), ← mul_zero a, ← h, mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem raw_bound (U : Finset α) (j : ℕ) (hj : j < U.card) (f : Finset α → ℚ)
    (r : ℚ) (h0 : 0 ≤ ∑ D ∈ U.powersetCard j, f D)
    (hr : ∑ D ∈ U.powersetCard j, f D ≤ r * (U.powersetCard j).card) :
    ∑ A ∈ U.powersetCard (j+1), (liftSum U j f A)^2 ≤
      (j : ℚ) * (U.card - (j : ℚ) - 1) * (∑ D ∈ U.powersetCard j, (f D)^2) +
      U.card * r * ∑ D ∈ U.powersetCard j, f D := by
  let a := (∑ D ∈ U.powersetCard j, f D) / (U.powersetCard j).card
  have hp : (0:ℚ) < (U.powersetCard j).card := by
    rw [card_powersetCard]
    exact_mod_cast Nat.choose_pos hj.le
  have ha : a ≤ r := (div_le_iff₀ hp).mpr hr
  have hf : ∑ D ∈ U.powersetCard j, (f D - a) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold a
    field_simp
    ring
  have hb : ∀ A ∈ U.powersetCard (j+1), liftSum U j (fun D => f D - a) A =
      liftSum U j f A - (j+1)*a := by
    intro A hA
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp hA
    simp [liftSum, sum_sub_distrib, below_eq hu, card_powersetCard, hc]
  have hz : ∑ A ∈ U.powersetCard (j+1), (liftSum U j f A - (j+1)*a) = 0 := by
    rw [← sum_congr rfl hb, lift_total U (show j ≤ j+1 by omega), hf, mul_zero]
  have hc := centered U j hj (fun D => f D - a) hf
  rw [sum_congr rfl (fun A hA => congrArg (· ^ 2) (hb A hA)),
    center_sq _ _ _ hz, center_sq _ f a hf, lift_total U (show j ≤ j+1 by omega),
    Nat.add_sub_cancel_left, Nat.choose_one_right, Nat.cast_sub hj.le] at hc
  linarith only [hc, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℚ) U.card)) h0]

def shadowCount (M : Finset (Finset α)) (A : Finset α) : ℚ :=
  (M.filter (· ⊆ A)).card

theorem double_lift (U : Finset α) (k : ℕ) (M : Finset (Finset α))
    (hm : M ⊆ U.powersetCard k) {A : Finset α} (ha : A ∈ U.powersetCard (k+2)) :
    liftSum U (k+1) (liftSum U k (fun D => if D ∈ M then 1 else 0)) A =
      2 * shadowCount M A := by
  obtain ⟨hu,hc⟩ := mem_powersetCard.mp ha
  unfold liftSum
  rw [below_eq hu]
  calc
    _ = ∑ B ∈ A.powersetCard (k+1), liftSum A k (fun D => if D ∈ M then 1 else 0) B := by
      apply sum_congr rfl
      intro B hB
      have h := (mem_powersetCard.mp hB).1
      rw [liftSum, below_eq (h.trans hu), below_eq h]
    _ = _ := by
      rw [lift_total A (show k ≤ k+1 by omega), hc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
        Nat.choose_one_right, sum_boole]
      have he : (A.powersetCard k).filter (· ∈ M) = M.filter (· ⊆ A) := by
        ext D
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨h.2,h.1.1⟩, fun h => ⟨⟨h.2,(mem_powersetCard.mp (hm h.1)).2⟩,h.1⟩⟩
      simp [he, shadowCount]

theorem shadow_energy (U : Finset α) (k : ℕ) (hk : 3 ≤ k) (hn : U.card = 2*k)
    (M : Finset (Finset α)) (hm : M ⊆ U.powersetCard k)
    (hc : 2*M.card ≤ (2*k).choose k) :
    4 * (∑ A ∈ U.powersetCard (k+2), (shadowCount M A)^2) ≤
      (k : ℚ)^2*(k+1)*(k-1)*M.card := by
  let f : Finset α → ℚ := fun D => if D ∈ M then 1 else 0
  have hs : ∑ D ∈ U.powersetCard k, f D = (M.card : ℚ) := by
    have hh : (U.powersetCard k).filter (· ∈ M) = M := by
      ext D
      simp only [mem_filter, and_iff_right_iff_imp]
      exact @hm D
    unfold f
    rw [sum_boole, hh]
  have ht : ∑ D ∈ U.powersetCard k, (f D)^2 = (M.card : ℚ) := by
    rw [← hs]
    apply sum_congr rfl
    intro D _
    simp [f, ite_pow]
  have hl := raw_bound U k (by omega) f (1/2) (by rw [hs]; positivity)
    (by rw [hs,card_powersetCard,hn]; linarith [show (2:ℚ)*M.card ≤ (↑((2*k).choose k) : ℚ)
        by exact_mod_cast hc])
  rw [ht,hs,hn] at hl
  push_cast at hl
  have hp : ∑ A ∈ U.powersetCard (k+1), liftSum U k f A = (k:ℚ)*M.card := by
    rw [lift_total U (show k ≤ k+1 by omega), hn, hs, show 2*k-k = k by omega, Nat.add_sub_cancel_left,
      Nat.choose_one_right]
  have hx : ∑ A ∈ U.powersetCard (k+1), liftSum U k f A ≤
      (((k:ℚ)+1)/2) * (U.powersetCard (k+1)).card := by
    rw [hp,card_powersetCard,hn]
    have hb := Nat.choose_succ_right_eq (2*k) k
    rw [show 2*k-k = k by omega] at hb
    have he : (↑((2*k).choose (k+1)) : ℚ) * (k+1) = ((2*k).choose k : ℚ) * k := by
      exact_mod_cast hb
    have hh : (2:ℚ)*M.card*k ≤ ((2*k).choose k : ℚ)*k := by
      exact_mod_cast Nat.mul_le_mul_right k hc
    linarith
  have hu := raw_bound U (k+1) (by omega) (liftSum U k f) (((k:ℚ)+1)/2)
    (by rw [hp]; positivity) hx
  have he : ∀ A ∈ U.powersetCard (k+2), (liftSum U (k+1) (liftSum U k f) A)^2 =
      4 * (shadowCount M A)^2 := by
    intro A hA
    rw [show liftSum U (k+1) (liftSum U k f) A = _ from double_lift U k M hm hA]
    ring
  rw [sum_congr rfl he, ← mul_sum, hp, hn] at hu
  push_cast at hu
  have hpos : (0:ℚ) ≤ (k+1:ℚ)*(2*k-((k:ℚ)+1)-1) :=
    mul_nonneg (by positivity) (by linarith [show (3:ℚ) ≤ k by exact_mod_cast hk])
  linarith only [hu, mul_le_mul_of_nonneg_left hl hpos]

end PetrTemperateIntersecting

namespace PetrTemperateIntersecting

open Finset

variable {α : Type*} [DecidableEq α]


/-! ### Charges for the upper tail -/

def N (k j : ℕ) : ℚ := (2*k).choose j

def ratio (k : ℕ) : ℚ := ((k : ℚ)-1)/(k+1)

def rate (k : ℕ) : ℚ := 4 / ((k : ℚ)*(k+1))

def coeff (k : ℕ) (c : ℚ) (d : ℕ) : ℚ :=
  if d < k then 0 else if d = k then 2 * ratio k else if d = k+1 then c else 1

def price (k : ℕ) (c : ℚ) (d : ℕ) : ℚ := N k d * coeff k c d

theorem N_pos {k j : ℕ} (hj : j ≤ 2*k) : 0 < N k j := by
  unfold N
  exact_mod_cast Nat.choose_pos hj

theorem N_step {k j : ℕ} (hj : j ≤ 2*k) :
    N k (j+1) * (j+1) = N k j * (2*(k : ℚ)-j) := by
  unfold N
  have he : (↑((2*k).choose (j+1)) : ℚ) * (j+1) = ((2*k).choose j : ℚ) * ↑(2*k-j) := by
    exact_mod_cast Nat.choose_succ_right_eq (2*k) j
  rw [Nat.cast_sub hj] at he
  push_cast at he
  exact he

theorem N_decr {k j i : ℕ} (hj : k ≤ j) (hi : j ≤ i) (hu : i ≤ 2*k) :
    N k i ≤ N k j := by
  induction i, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ i h ih =>
    refine le_trans ?_ (ih (by omega))
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < i+1 by positivity)
    rw [N_step (by omega)]
    apply mul_le_mul_of_nonneg_left _ (N_pos (by omega)).le
    linarith [show (k : ℚ) ≤ i by exact_mod_cast hj.trans h]

theorem charge_step {a d : ℕ} (hd : d ≤ a) (w : ℚ) :
    w / ((a+1).choose d : ℚ) * (a+1) = w / (a.choose d : ℚ) * (↑(a+1-d) : ℚ) := by
  have h0 := Nat.choose_pos hd
  have h1 := Nat.choose_pos (show d ≤ a+1 by omega)
  have he : (a.choose d : ℚ) * (a+1) = ((a+1).choose d : ℚ) * (↑(a+1-d) : ℚ) := by
    exact_mod_cast Nat.choose_mul_succ_eq a d
  field_simp
  linear_combination w * he

theorem charge_later {a d b : ℕ} {w r : ℚ} (hd : 1 ≤ d) (ha : d ≤ a)
    (hb : a < b) (hw : 0 ≤ w)
    (h : w / (a.choose d : ℚ) * (↑(a+1-d) : ℚ) ≤ r) :
    w / (b.choose d : ℚ) ≤ r / b := by
  refine (le_div_iff₀ (show (0:ℚ) < b by exact_mod_cast (show 0 < b by omega))).mpr ?_
  induction b, hb using Nat.le_induction with
  | base =>
    rw [Nat.cast_succ, charge_step ha]
    exact h
  | succ b hb ih =>
    rw [Nat.cast_succ, charge_step (by omega)]
    exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show b+1-d ≤ b by omega))
      (by positivity)) ih

theorem last_charge {a d n : ℕ} (ha : a ≤ n) (hd : d < a) :
    (n.choose d : ℚ) / a.choose d ≤ (n.choose (a-1) : ℚ) / a := by
  -- The quotient increases with d; cancel the common top binomial.
  have hm : (n.choose d : ℚ) * a ≤ (n.choose (a-1) : ℚ) * a.choose d := by
    have hh := Nat.choose_mul (n := n) (k := a-1) (show d ≤ a-1 by omega)
    have hq := Nat.choose_mul (n := a) (k := a-1) (show d ≤ a-1 by omega)
    rw [Nat.choose_symm (show 1 ≤ a by omega), Nat.choose_one_right] at hq
    have hu := Nat.choose_le_choose (a-1-d) (show a-d ≤ n-d by omega)
    have hu' : ((a-d).choose (a-1-d) : ℚ) ≤ (n-d).choose (a-1-d) := by exact_mod_cast hu
    have := Nat.choose_pos (show d ≤ a-1 by omega)
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < (a-1).choose d by positivity)
    have he1 : (n.choose (a-1) : ℚ) * (a-1).choose d =
        (n.choose d : ℚ) * (n-d).choose (a-1-d) := by exact_mod_cast hh
    have he2 : (a : ℚ) * (a-1).choose d =
        (a.choose d : ℚ) * (a-d).choose (a-1-d) := by exact_mod_cast hq
    linarith only [congrArg (fun x : ℚ => (n.choose d : ℚ) * x) he2,
      congrArg (fun x : ℚ => (a.choose d : ℚ) * x) he1,
      mul_le_mul_of_nonneg_left hu' (show (0:ℚ) ≤ n.choose d * (a.choose d : ℚ) by positivity)]
  have := Nat.choose_pos hd.le
  exact (div_le_div_iff₀ (by positivity) (by exact_mod_cast (show 0 < a by omega))).mpr hm

theorem price_mid {k : ℕ} (hk : 3 ≤ k) (c : ℚ) :
    price k c k / (k+2).choose k = N k (k+2) * rate k := by
  have h := Nat.choose_mul (n := 2*k) (show k ≤ k+2 by omega)
  rw [show 2*k-k = k by omega, Nat.add_sub_cancel_left] at h
  have he : N k (k+2) * (k+2).choose k = N k k * k.choose 2 := by
    unfold N
    exact_mod_cast h
  have hc : (k.choose 2 : ℚ)*2 = k*((k:ℚ)-1) := by
    have hb := Nat.choose_succ_right_eq k 1
    rw [Nat.choose_one_right] at hb
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub (show 1 ≤ k by omega)]
    exact_mod_cast hb
  have hp := Nat.choose_pos (show k ≤ k+2 by omega)
  have hn : 0 < k := by omega
  simp only [price, coeff, lt_self_iff_false, ↓reduceIte, rate, ratio]
  field_simp
  linarith only [he, congrArg (fun x : ℚ => N k k * x) hc]

theorem price_face {k : ℕ} (hk : 3 ≤ k) (c : ℚ) :
    price k c (k+1) / (k+2).choose (k+1) = N k (k+2) * c / ((k:ℚ)-1) := by
  have h := N_step (k := k) (j := k+1) (by omega)
  have hk' : (1:ℚ) < k := by exact_mod_cast (show 1 < k by omega)
  simp only [price, coeff, show ¬ k+1 < k by omega, show k+1 ≠ k by omega, ↓reduceIte,
    Nat.choose_succ_self_right]
  push_cast at *
  field_simp
  linear_combination -c * h

end PetrTemperateIntersecting

namespace PetrTemperateIntersecting

open Finset

variable {α : Type*} [DecidableEq α]


def level (F : Finset (Finset α)) (j : ℕ) := F.filter fun A => A.card = j

def low (F : Finset (Finset α)) (k : ℕ) := F.filter fun A => A.card < k

def rebate (k : ℕ) (M : Finset (Finset α)) (A : Finset α) :=
  N k (k+2) * (rate k / 2 * shadowCount M A)^2

section
variable {k : ℕ} {c : ℚ}

theorem early_charge (hk : 3 ≤ k) (hc : rate k * (k-1) ≤ c) {d : ℕ} (hd : d < k+2) :
    price k c d / (k+2).choose d ≤ N k (k+1) * c / (k+2) := by
  have hn := N_pos (k := k) (j := k+1) (by omega)
  have hk' : (1:ℚ) < k := by exact_mod_cast (show 1 < k by omega)
  have hr : 0 ≤ rate k := by unfold rate; positivity
  have hc' : 0 ≤ c := le_trans (mul_nonneg hr (by linarith)) hc
  by_cases h : d < k
  · simp only [price, coeff, h, ↓reduceIte, mul_zero, zero_div]
    positivity
  have he : N k (k+1) * c / (k+2) = N k (k+2) * c / ((k:ℚ)-1) := by
    simpa [price, coeff, add_assoc] using price_face hk c
  rw [he]
  rcases show d = k ∨ d = k+1 by omega with rfl|rfl
  · rw [price_mid hk, le_div_iff₀ (by linarith : 0 < (d:ℚ)-1), mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (N_pos (by omega)).le
  · exact (price_face hk c).le

theorem late_charge (hk : 3 ≤ k) (hc : 0 ≤ c) (hc' : c ≤ 1) {d a : ℕ}
    (hd : d < a) (ha : k+2 < a) (hu : a ≤ 2*k) :
    price k c d / a.choose d ≤ N k (k+2) / a := by
  have hp := N_pos (k := k) (j := k+2) (by omega)
  have hk' : (3:ℚ) ≤ k := by exact_mod_cast hk
  by_cases h : d < k
  · simp only [price, coeff, h, ↓reduceIte, mul_zero, zero_div]
    positivity
  by_cases ht : k+2 ≤ d
  · have hh : coeff k c d = 1 := by simp [coeff, h, show d ≠ k by omega, show d ≠ k+1 by omega]
    rw [price, hh, mul_one]
    exact (last_charge hu hd).trans
      (div_le_div_of_nonneg_right (N_decr (by omega) (by omega) (by omega)) (by positivity))
  apply charge_later (by omega) (by omega) ha
  · have hn := N_pos (k := k) (j := d) (by omega)
    have hr : 0 ≤ ratio k := div_nonneg (by linarith) (by positivity)
    unfold price coeff
    split_ifs <;> positivity
  rcases show d = k ∨ d = k+1 by omega with h|h <;> subst d
  · rw [price_mid hk, show k+2+1-k = 3 by omega, mul_assoc]
    apply mul_le_of_le_one_right hp.le
    unfold rate
    norm_num
    field_simp
    nlinarith
  · rw [price_face hk, show k+2+1-(k+1) = 2 by omega, div_mul_eq_mul_div,
      div_le_iff₀ (by linarith : 0 < (k:ℚ)-1), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    norm_num
    linarith

private theorem miss_base {F : Finset (Finset α)} {A : Finset α} (hk : 3 ≤ k)
    (hc : 0 ≤ c) (ha : A.card = k+2) (h : A ∉ F) :
    avgCost F (fun D => price k c D.card) A ≤
    N k (k+1)*c + N k (k+2) + rebate k (level F k) A := by
  let S := F.filter (· ⊆ A)
  let r := N k (k+1) * c / (k+2)
  have hr : 0 ≤ r := div_nonneg (mul_nonneg (N_pos (by omega)).le hc) (by positivity)
  have eq : S.filter (fun D => D.card = k) = (level F k).filter (· ⊆ A) := by
    ext D; simp [S, level, and_right_comm]
  have hs : (S.filter fun D => D.card = k+1).card ≤ k+2 := by
    have hu : (S.filter fun D => D.card = k+1) ⊆ A.powersetCard (k+1) := by
      intro D hD
      obtain ⟨hd,hc⟩ := mem_filter.mp hD
      exact mem_powersetCard.mpr ⟨(mem_filter.mp hd).2,hc⟩
    simpa [card_powersetCard,ha] using card_le_card hu
  calc
    _ = ∑ D ∈ S, ((if D.card = k then N k (k+2) * rate k else 0) +
        (if D.card = k+1 then r else 0)) := by
      unfold avgCost
      apply sum_congr rfl
      intro D hD
      obtain ⟨hf,hs⟩ := mem_filter.mp hD
      have hl := card_lt_card (lt_of_le_of_ne hs (show D ≠ A by rintro rfl; contradiction))
      rw [ha]
      rcases show D.card = k ∨ D.card = k+1 ∨ D.card < k by omega with he|he|he
      · simp [he,price_mid hk]
      · simp [he,price,coeff,r,add_assoc]
      · simp [price,coeff,he,he.ne,show D.card ≠ k+1 by omega]
    _ ≤ shadowCount (level F k) A * (N k (k+2)*rate k) + N k (k+1)*c := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter, eq, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      apply add_le_add_right
      exact (mul_le_mul_of_nonneg_right (show (↑((S.filter fun D => D.card = k+1).card) : ℚ)
        ≤ k+2 by exact_mod_cast hs) hr).trans_eq (by unfold r; field_simp)
    _ ≤ _ := by
      unfold rebate
      have hn := N_pos (k := k) (j := k+2) (by omega)
      linarith only [mul_nonneg hn.le (sq_nonneg (1 - rate k / 2 * shadowCount (level F k) A))]

theorem tail_charge {U : Finset α} {F : Finset (Finset α)} (hk : 3 ≤ k)
    (hn : U.card = 2*k) (ht : Temperate F)
    (hc : rate k * (k-1) ≤ c) (hc' : c ≤ 1)
    (large : ∀ A ∈ F, k+2 < A.card → N k A.card ≤ N k (k+1) * c) :
    avgCost F (fun D => price k c D.card) U ≤
      N k (k+1)*c + N k (k+2) +
      avgCost (U.powersetCard (k+2)) (rebate k (level F k)) U := by
  have hr : 0 ≤ rate k := by unfold rate; positivity
  have hc0 : 0 ≤ c := le_trans (mul_nonneg hr (by
    linarith [show (3:ℚ) ≤ k by exact_mod_cast hk])) hc
  have hp := N_pos (k := k) (j := k+2) (by omega)
  have hv : ∀ A, 0 ≤ avgCost (U.powersetCard (k+2)) (rebate k (level F k)) A := by
    intro A
    exact sum_nonneg fun D _ => by unfold rebate; positivity
  have he : ∀ d, k+2 ≤ d → price k c d = N k d := by
    intro d hd
    simp [price, coeff, show ¬ d < k by omega, show d ≠ k by omega, show d ≠ k+1 by omega]
  apply avg_bound _ _ _ _ _ (k+2) _ _ _ (fun D hD => (mem_powersetCard.mp hD).2.le) (by omega)
  · intro A hU ha
    by_cases h : A ∈ F
    · have h1 := N_pos (k := k) (j := k+1) (by omega)
      refine le_trans (avg_hit h (ht _ h)
        (show 0 ≤ N k (k+1)*c / (k+2) by positivity) ?_) ?_
      · intro D _ hd
        rw [ha]
        exact early_charge hk hc ((card_lt_card hd).trans_eq ha)
      · rw [ha, he _ le_rfl]
        refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (hv A))
        push_cast
        field_simp
        ring
    · rw [show avgCost (U.powersetCard (k+2)) (rebate k (level F k)) A =
          rebate k (level F k) A by
        unfold avgCost
        rw [below_eq hU, ← ha, powersetCard_self, sum_singleton, Nat.choose_self,
          Nat.cast_one, div_one]]
      exact miss_base hk hc0 ha h
  · intro A hU ha h
    have hu := card_le_card hU
    have ha' : 0 < A.card := by omega
    refine le_trans (avg_hit h (ht _ h) (show 0 ≤ N k (k+2)/A.card by positivity) ?_) ?_
    · intro D _ hd
      exact late_charge hk hc0 hc' (card_lt_card hd) ha (by omega)
    · rw [he _ ha.le, mul_div_cancel₀ _ (by positivity : (A.card : ℚ) ≠ 0)]
      exact (add_le_add_left (large A h ha) _).trans (le_add_of_nonneg_right (hv A))

end
end PetrTemperateIntersecting

namespace PetrTemperateIntersecting

open Finset

variable {α : Type*} [DecidableEq α]


def target (k : ℕ) := (2*k).choose k / 2 + (2*k).choose (k+1) + (2*k-1).choose (k+2)

theorem half_middle {k : ℕ} (hk : 3 ≤ k) :
    (2*k).choose k = 2 * (2*k-1).choose k := by
  rw [Nat.choose_mul_right (by omega : k ≠ 0),
    Nat.choose_symm_of_eq_add (show 2*k-1 = (k-1)+k by omega)]

theorem mid_cost {k : ℕ} (hk : 3 ≤ k) (m : ℕ) (hm : 2*m ≤ (2*k).choose k) :
    (1-ratio k)*m + N k (k+1) + N k (k+2) ≤ (target k : ℚ) := by
  have hh := half_middle hk
  have he := Nat.choose_succ_succ' (2*k-1) (k+1)
  rw [show 2*k-1+1 = 2*k by omega] at he
  have hj := Nat.choose_succ_right_eq (2*k-1) k
  rw [show 2*k-1-k = k-1 by omega] at hj
  have hs : (↑((2*k-1).choose (k+1)) : ℚ) = ratio k * ((2*k-1).choose k : ℚ) := by
    have hu : (↑((2*k-1).choose (k+1)) : ℚ) * (k+1) =
        ((2*k-1).choose k : ℚ) * (↑(k-1) : ℚ) := by exact_mod_cast hj
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at hu
    unfold ratio
    field_simp
    linarith
  have hr : 0 ≤ 1 - ratio k := sub_nonneg.mpr (by unfold ratio; field_simp; linarith)
  have hc : (m:ℚ) ≤ (2*k-1).choose k := by exact_mod_cast (show m ≤ (2*k-1).choose k by omega)
  unfold target N
  rw [hh, Nat.mul_div_cancel_left _ (by decide : 0 < 2), he]
  push_cast
  linarith only [hs,mul_le_mul_of_nonneg_left hc hr]

theorem rebate_bound {U : Finset α} {k : ℕ} (hk : 3 ≤ k) (hn : U.card = 2*k)
    {M : Finset (Finset α)} (hm : M ⊆ U.powersetCard k) (hc : 2*M.card ≤ (2*k).choose k) :
    avgCost (U.powersetCard (k+2)) (rebate k M) U ≤ ratio k * M.card := by
  have he := shadow_energy U k hk hn M hm hc
  have h0 := Nat.choose_pos (show k+2 ≤ 2*k by omega)
  have hk' : 0 < k := by omega
  calc
    _ = (rate k / 2)^2 * ∑ A ∈ U.powersetCard (k+2), (shadowCount M A)^2 := by
      unfold avgCost
      rw [filter_true_of_mem (fun D hD => (mem_powersetCard.mp hD).1), mul_sum]
      apply sum_congr rfl
      intro A hA
      rw [hn, (mem_powersetCard.mp hA).2, rebate, N, mul_pow]
      field_simp
    _ ≤ _ := by
      unfold rate ratio
      field_simp
      linarith only [he]

theorem price_total {U : Finset α} {F : Finset (Finset α)} (hs : ∀ D ∈ F, D ⊆ U)
    {k : ℕ} (hn : U.card = 2*k) (c : ℚ) :
    avgCost F (fun D => price k c D.card) U =
      (F.card : ℚ) - (low F k).card + (2*ratio k - 1)*(level F k).card +
        (c-1)*(level F (k+1)).card := by
  have he := avg_top hs (fun D => coeff k c D.card)
  rw [hn] at he
  change avgCost F (fun D => price k c D.card) U = _ at he
  rw [he]
  unfold low level
  rw [← sum_boole (fun A => A.card < k) F (R := ℚ), ← sum_boole (fun A => A.card = k) F (R := ℚ),
    ← sum_boole (fun A => A.card = k+1) F (R := ℚ), show (F.card : ℚ) = ∑ _ ∈ F, (1:ℚ) by simp,
    mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro D _
  unfold coeff
  split_ifs <;> first | omega | ring

omit [DecidableEq α] in
theorem level_sub {U : Finset α} {F : Finset (Finset α)} (hs : ∀ D ∈ F, D ⊆ U) (j : ℕ) :
    level F j ⊆ U.powersetCard j :=
  fun _ h => mem_powersetCard.mpr ⟨hs _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩

omit [DecidableEq α] in
theorem level_bound [Fintype α] (F : Finset (Finset α)) (j : ℕ) :
    (level F j).card ≤ (Fintype.card α).choose j := by
  simpa [card_powersetCard] using card_le_card (level_sub (F := F)
    (fun D _ => subset_univ D) j)

/-- The weighted deficit estimate, allowing a different discount if there are no
members above level k+2. No intersection hypothesis is needed here. -/
theorem weighted_deficit [Fintype α] {F : Finset (Finset α)} (ht : Temperate F)
    {k : ℕ} (hk : 3 ≤ k) (hn : Fintype.card α = 2*k)
    (hm : 2*(level F k).card ≤ (2*k).choose k)
    {c : ℚ} (hc : rate k * (k-1) ≤ c) (hc' : c ≤ 1)
    (large : ∀ A ∈ F, k+2 < A.card → N k A.card ≤ N k (k+1)*c) :
    (F.card : ℚ) ≤ target k + (low F k).card -
      (1-c) * (N k (k+1) - (level F (k+1)).card) := by
  have hu : (univ : Finset α).card = 2*k := card_univ.trans hn
  have hs := tail_charge hk hu ht hc hc' large
  rw [price_total (fun D _ => subset_univ D) hu] at hs
  have hr := rebate_bound hk hu (level_sub (fun D _ => subset_univ D) _) hm
  linarith only [hs,hr,mid_cost hk _ hm]

def discount (k : ℕ) : ℚ := max (rate k * (k-1)) (N k (k+3) / N k (k+1))

theorem discount_lt {k : ℕ} (hk : 3 ≤ k) : discount k < 1 := by
  have hk' : (3:ℚ) ≤ k := by exact_mod_cast hk
  apply max_lt
  · unfold rate
    field_simp
    nlinarith
  · have hp := N_pos (k := k) (j := k+1) (by omega)
    rw [div_lt_iff₀ hp, one_mul]
    refine lt_of_le_of_lt (N_decr (j := k+2) (by omega) (by omega) (by omega)) ?_
    have he := N_step (k := k) (j := k+1) (by omega)
    push_cast at he
    apply lt_of_mul_lt_mul_right _ (show (0:ℚ) ≤ k+1+1 by positivity)
    linarith only [he,hp]

theorem deficit [Fintype α] {F : Finset (Finset α)} (ht : Temperate F)
    {k : ℕ} (hk : 3 ≤ k) (hn : Fintype.card α = 2*k)
    (hm : 2*(level F k).card ≤ (2*k).choose k) :
    (F.card : ℚ) ≤ target k + (low F k).card -
      (1-discount k) * (N k (k+1) - (level F (k+1)).card) := by
  apply weighted_deficit ht hk hn hm (le_max_left _ _) (discount_lt hk).le
  intro A hA ha
  have hu := card_le_univ A
  refine le_trans (N_decr (j := k+3) (by omega) ha (by omega)) ?_
  rw [mul_comm]
  exact (div_le_iff₀ (N_pos (by omega))).mp (le_max_right _ _)

end PetrTemperateIntersecting

namespace PetrTemperateIntersecting

open Finset

variable {α : Type*} [DecidableEq α]


variable [Fintype α]

def paired (F : Finset (Finset α)) := F ∪ F.image (fun A => Aᶜ)

theorem mem_paired {F : Finset (Finset α)} {A : Finset α} :
    A ∈ paired F ↔ A ∈ F ∨ Aᶜ ∈ F := by
  simp [paired, compl_eq_comm]

theorem compl_mem_paired {F : Finset (Finset α)} {A : Finset α} :
    Aᶜ ∈ paired F ↔ A ∈ paired F := by simp [mem_paired, or_comm]

theorem level_pair {F : Finset (Finset α)} (hi : Intersecting F)
    {i j : ℕ} (h : Fintype.card α = i+j) :
    (level (paired F) i).card = (level F i).card + (level F j).card := by
  have he : level (paired F) i = level F i ∪ (level F j).image (fun A => Aᶜ) := by
    ext A
    simp only [level, mem_filter, mem_paired, mem_union, mem_image]
    constructor
    · rintro ⟨ha|ha,hc⟩
      · exact Or.inl ⟨ha,hc⟩
      · right
        exact ⟨Aᶜ,⟨ha,by rw [card_compl,h,hc]; omega⟩,compl_compl A⟩
    · rintro (ha|⟨B,⟨hb,hc⟩,rfl⟩)
      · exact ⟨Or.inl ha.1,ha.2⟩
      · exact ⟨Or.inr (by simpa using hb),by rw [card_compl,h,hc]; omega⟩
  have hd : Disjoint (level F i) ((level F j).image (fun A => Aᶜ)) := by
    apply disjoint_left.mpr
    intro A ha hb
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
    exact hi _ (mem_filter.mp hB).1 _ (mem_filter.mp ha).1 disjoint_compl_right
  rw [he,card_union_of_disjoint hd,card_image_of_injective _ compl_injective]

theorem middle_cap {F : Finset (Finset α)} (hi : Intersecting F)
    {k : ℕ} (hn : Fintype.card α = 2*k) :
    2*(level F k).card ≤ (2*k).choose k := by
  have h := level_bound (paired F) k
  rwa [level_pair hi (show Fintype.card α = k+k by omega), ← two_mul, hn] at h

theorem paired_budget {F : Finset (Finset α)} (hi : Intersecting F) (ht : Temperate F)
    {A : Finset α} (ha : A ∈ paired F) : (F.filter (· ⊆ A)).card ≤ 1 + A.card := by
  rcases mem_paired.mp ha with h|h
  · exact ht A h
  · have he : F.filter (· ⊆ A) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro D hd
      obtain ⟨hf,hs⟩ := mem_filter.mp hd
      exact hi _ hf _ h (Disjoint.mono_left hs disjoint_compl_right)
    simp [he]

private theorem cap_four {F : Finset (Finset α)} (ht : Temperate F)
    (hn : Fintype.card α = 4) (hm : 2*(level F 2).card ≤ Nat.choose 4 2) :
    F.card ≤ 7 + (low F 2).card := by
  have hu : (univ : Finset α).card = 4 := card_univ.trans hn
  by_cases h : univ ∈ F
  · have := ht _ h
    simp [hn] at this
    omega
  have hs : F ⊆ (low F 2 ∪ level F 2) ∪ level F 3 := by
    intro A ha
    have hc := card_lt_card (lt_of_le_of_ne (subset_univ A)
      (show A ≠ univ by rintro rfl; contradiction))
    simp [level, low, ha]
    omega
  have he := level_bound F 3
  rw [hn] at he
  have h1 := card_le_card hs
  have h2 := card_union_le (low F 2 ∪ level F 2) (level F 3)
  have h3 := card_union_le (low F 2) (level F 2)
  norm_num [Nat.choose] at he hm
  omega

/-- Temperance and a cap on the middle layer suffice on the upper half. -/
theorem upper_half_cap {F : Finset (Finset α)} (ht : Temperate F)
    {k : ℕ} (hk : 2 ≤ k) (hn : Fintype.card α = 2*k)
    (hm : 2*(level F k).card ≤ (2*k).choose k) :
    F.card ≤ (2*k).choose k / 2 + (2*k).choose (k+1) + (2*k-1).choose (k+2) +
      (F.filter fun A => A.card < k).card := by
  change F.card ≤ target k + (low F k).card
  rcases hk.eq_or_lt with rfl|hl
  · exact cap_four ht hn hm
  have hh := level_bound F (k+1)
  rw [hn] at hh
  have he : 0 ≤ N k (k+1) - (level F (k+1)).card := sub_nonneg.mpr (by unfold N; exact_mod_cast hh)
  exact_mod_cast (deficit ht hl hn hm).trans (sub_le_self _
    (mul_nonneg (sub_nonneg.mpr (discount_lt hl).le) he))

/-- The Petr–Turek upper bound with at most one member below rank k. -/
theorem upper_half {F : Finset (Finset α)} (hi : Intersecting F) (ht : Temperate F)
    {k : ℕ} (hk : 2 ≤ k) (hn : Fintype.card α = 2*k)
    (hl : (F.filter fun A => A.card < k).card ≤ 1) :
    F.card ≤ (2*k).choose k / 2 + (2*k).choose (k+1) + (2*k-1).choose (k+2) := by
  change F.card ≤ target k
  have hm := middle_cap hi hn
  rcases hk.eq_or_lt with rfl|hk
  · by_cases h : univ ∈ F
    · have h' := ht _ h
      simp [hn] at h'
      exact le_trans h' (by decide)
    have he : (∅ : Finset α) ∉ F := fun h0 => hi _ h0 _ h0 (by simp)
    have h' := card_le_univ (insert (∅ : Finset α) (paired F))
    have hd : Disjoint F (F.image (fun a => aᶜ)) := by
      apply disjoint_left.mpr
      intro A ha hb
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
      exact hi _ hB _ ha disjoint_compl_right
    rw [card_insert_of_notMem (by simp [mem_paired,he,h]), paired, card_union_of_disjoint hd,
      card_image_of_injective _ compl_injective] at h'
    norm_num [hn] at h'
    exact le_trans (show F.card ≤ 7 by omega) (by decide)
  by_cases hem : (low F k).Nonempty
  · obtain ⟨D,hD⟩ := hem
    obtain ⟨hd,hc⟩ := mem_filter.mp hD
    obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr
      (show k+1 ≤ Dᶜ.card by rw [card_compl,hn]; omega)
    have hss := level_sub (F := F) (fun D _ => subset_univ D) (k+1)
    have hlt : level F (k+1) ⊂ (univ : Finset α).powersetCard (k+1) := by
      refine ⟨hss, fun h => ?_⟩
      obtain ⟨hs,ha⟩ := mem_powersetCard.mp hA
      have hh := h (mem_powersetCard.mpr ⟨subset_univ A,ha⟩)
      exact hi _ hd _ (mem_filter.mp hh).1 (Disjoint.mono_right hs disjoint_compl_right)
    have h1 := card_lt_card hlt
    rw [card_powersetCard,card_univ,hn] at h1
    have he : 0 < N k (k+1) - (level F (k+1)).card := sub_pos.mpr (by unfold N; exact_mod_cast h1)
    have h2 : (F.card : ℚ) < target k + (low F k).card :=
      lt_of_le_of_lt (deficit ht hk hn hm) (sub_lt_self _
        (mul_pos (sub_pos.mpr (discount_lt hk)) he))
    have h3 : F.card < target k + (low F k).card := by exact_mod_cast h2
    change (low F k).card ≤ 1 at hl
    omega
  · have h := upper_half_cap ht (by omega) hn hm
    change F.card ≤ target k + (low F k).card at h
    simpa [not_nonempty_iff_eq_empty.mp hem] using h

end PetrTemperateIntersecting

namespace PetrTemperateIntersecting

open Finset

variable {α : Type*} [DecidableEq α]


variable [Fintype α]

private theorem incidence_low {F : Finset (Finset α)} (hi : Intersecting F) (ht : Temperate F)
    {k : ℕ} (hk : 6 ≤ k) (hn : Fintype.card α = 2*k) :
    (↑((k+1).choose 2) : ℚ) * (level F (k-1)).card ≤
      ((k:ℚ)+1) * (level F (k+1)).card +
      (↑((k+1).choose 2) : ℚ) * (N k (k+1) - (level (paired F) (k+1)).card) := by
  let S := (univ : Finset α).powersetCard (k+1)
  let M := level F (k-1)
  let L := level F (k+1)
  let G := level (paired F) (k+1)
  have hc : S.card = (2*k).choose (k+1) := by simp [S,card_powersetCard,hn]
  have hs : G ⊆ S := level_sub (fun D _ => subset_univ D) _
  have he : ∑ A ∈ S, (M.filter (· ⊆ A)).card = (k+1).choose 2 * M.card := by
    simp only [card_filter]
    rw [sum_comm]
    have hf : ∀ D ∈ M, ∑ A ∈ S, (if D ⊆ A then 1 else 0 : ℕ) = (k+1).choose 2 := by
      intro D hD
      have hd := (mem_filter.mp hD).2
      change D.card = k-1 at hd
      unfold S
      rw [← card_filter, above_count (subset_univ D) (by omega), card_univ,hn,hd,
        show 2*k-(k-1) = k+1 by omega, show k+1-(k-1) = 2 by omega]
    rw [sum_congr rfl hf, sum_const, smul_eq_mul, mul_comm]
  have hp : ∀ A ∈ S, (M.filter (· ⊆ A)).card ≤
      (if A ∈ L then k+1 else 0) + (if A ∈ S \ G then (k+1).choose 2 else 0) := by
    intro A hA
    have hc := (mem_powersetCard.mp hA).2
    by_cases h : A ∈ F
    · have hL : A ∈ L := mem_filter.mpr ⟨h,hc⟩
      have ht' := ht A h
      rw [ite_eq_left hL]
      have hsub : insert A (M.filter (· ⊆ A)) ⊆ F.filter (· ⊆ A) := by
        intro D hD
        rcases mem_insert.mp hD with rfl|hd
        · exact mem_filter.mpr ⟨h,Subset.refl _⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
      have hh := card_le_card hsub
      rw [card_insert_of_notMem (by simp [M,level,hc]; omega)] at hh
      omega
    by_cases g : A ∈ G
    · have ha := (mem_paired.mp (mem_filter.mp g).1).resolve_left h
      have hz : M.filter (· ⊆ A) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro D hD
        obtain ⟨hd,hs⟩ := mem_filter.mp hD
        exact hi _ (mem_filter.mp hd).1 _ ha (Disjoint.mono_left hs disjoint_compl_right)
      simp [hz]
    · have hu : M.filter (· ⊆ A) ⊆ A.powersetCard (k-1) :=
        fun _ h => mem_powersetCard.mpr ⟨(mem_filter.mp h).2,(mem_filter.mp (mem_filter.mp h).1).2⟩
      rw [ite_eq_left (show A ∈ S \ G from mem_sdiff.mpr ⟨hA,g⟩)]
      refine le_trans (card_le_card hu) (le_trans ?_ (Nat.le_add_left _ _))
      rw [card_powersetCard,hc,Nat.choose_symm_of_eq_add (show k+1 = (k-1)+2 by omega)]
  have hu := sum_le_sum hp
  have hl : L ⊆ S := level_sub (fun D _ => subset_univ D) _
  rw [he,sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hl,filter_mem_eq_inter,inter_eq_right.mpr sdiff_subset,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm L.card,mul_comm (S \ G).card] at hu
  have hx : (↑((k+1).choose 2) : ℚ)*M.card ≤ ((k:ℚ)+1)*L.card +
      (↑((k+1).choose 2) : ℚ)*(S \ G).card := by exact_mod_cast hu
  rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),hc] at hx
  exact hx

/-- Additive bound for the four ranks k-1 through k+2. -/
theorem four_ranks {F : Finset (Finset α)} (hi : Intersecting F) (ht : Temperate F)
    {k : ℕ} (hk : 6 ≤ k) (hn : Fintype.card α = 2*k)
    (ranks : ∀ A ∈ F, k-1 ≤ A.card ∧ A.card ≤ k+2) :
    (F.card : ℚ) ≤ (target k : ℚ) +
      (8*((k:ℚ)-1)/(k^2*(k+1))) * ((2*k).choose (k+1) : ℚ) := by
  let c := rate k * ((k:ℚ)-1)
  have hk' : (6:ℚ) ≤ k := by exact_mod_cast hk
  have h0 : 0 < k := by omega
  have h1 : 0 ≤ c := mul_nonneg (by unfold rate; positivity) (by linarith)
  have h2 : c ≤ 1/2 := by
    unfold c rate
    field_simp
    nlinarith
  have h := weighted_deficit ht (by omega) hn (middle_cap hi hn) (le_refl c)
    (by linarith) (fun A hA ha => False.elim (ha.not_ge (ranks A hA).2))
  have hl : low F k = level F (k-1) := by
    ext A
    simp only [low,level,mem_filter]
    exact and_congr_right (fun h => by have := (ranks A h).1; omega)
  rw [hl] at h
  let e := N k (k+1) - (level (paired F) (k+1)).card
  have he : 0 ≤ e := by
    apply sub_nonneg.mpr
    have hu := level_bound (paired F) (k+1)
    rw [hn] at hu
    unfold N
    exact_mod_cast hu
  have hf : ((level F (k+1)).card : ℚ) ≤ N k (k+1) := by
    have hu := level_bound F (k+1)
    rw [hn] at hu
    unfold N
    exact_mod_cast hu
  have hx : e = N k (k+1) - (level F (k+1)).card - (level F (k-1)).card := by
    unfold e
    rw [level_pair hi (show Fintype.card α = k+1+(k-1) by omega), Nat.cast_add]
    ring
  have ha : ((level F (k-1)).card : ℚ) ≤ e + 2*N k (k+1)/k := by
    have hb := incidence_low hi ht hk hn
    have hh : (↑((k+1).choose 2) : ℚ)*2 = ((k:ℚ)+1)*k := by
      have hu := Nat.choose_succ_right_eq (k+1) 1
      rw [Nat.choose_one_right,Nat.add_sub_cancel] at hu
      exact_mod_cast hu
    change _ ≤ _ + (↑((k+1).choose 2) : ℚ) * e at hb
    field_simp
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < k+1 by positivity)
    linarith only [hb,mul_le_mul_of_nonneg_left hf (show (0:ℚ) ≤ k+1 by positivity),
      congrArg (fun x : ℚ => x*e) hh, congrArg (fun x : ℚ => x*(level F (k-1)).card) hh]
  have hi' : (F.card : ℚ) ≤ target k + c*(2*N k (k+1)/k) := by
    linarith only [h, hx, congrArg (fun x : ℚ => c*x) hx,
      mul_le_mul_of_nonneg_left ha h1, mul_le_mul_of_nonneg_right h2 he]
  refine hi'.trans_eq ?_
  unfold c rate N
  field_simp
  ring

end PetrTemperateIntersecting
