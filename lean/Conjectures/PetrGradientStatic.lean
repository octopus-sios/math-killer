import Conjectures.PetrGradientFree
import Conjectures.PetrGradientSwap

/-! Face prices. All weights τ are extended by zero off rank k+2.
All sums on complementary (k−1)-sets are counted using the same fixed
marker exchange as in PetrGradientSwap. -/
namespace PetrTemperateIntersecting.Gradient
open Finset
open PetrTemperateIntersecting.Slice

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {k : ℕ} {F : Finset (Finset α)} {X S : Finset α}

def emptyFaces (F : Finset (Finset α)) (k : ℕ) :=
  freeFaces F k \ freeHit F k

theorem mem_emptyFaces :
    X ∈ emptyFaces F k ↔ X.card = k+1 ∧ X ∉ F ∧ Xᶜ ∉ F ∧ ¬ ContainsMember F X := by
  simp only [emptyFaces,mem_sdiff,freeHit,mem_filter,mem_freeFaces]
  tauto

theorem emptyFaces_card (F : Finset (Finset α)) (k : ℕ) :
    (freeHit F k).card + (emptyFaces F k).card = (freeFaces F k).card := by
  rw [add_comm]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

theorem compl_sum (hk : 3 ≤ k) (hn : Fintype.card α = 2*k) (f : Finset α → ℚ) :
    ∑ S ∈ univ.powersetCard (k-1), f S =
      ∑ X ∈ univ.powersetCard (k+1), f Xᶜ := by
  refine sum_bij' (fun S _ => Sᶜ) (fun X _ => Xᶜ) ?_ ?_ ?_ ?_ ?_
  · intro S h
    exact mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_compl,hn,(mem_powersetCard.mp h).2]; omega⟩
  · intro X h
    exact mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_compl,hn,(mem_powersetCard.mp h).2]; omega⟩
  · exact fun _ _ => compl_compl _
  · exact fun _ _ => compl_compl _
  · intro S _
    rw [compl_compl]

theorem sum_on {β : Type*} [DecidableEq β] {U A : Finset β} (hs : A ⊆ U)
    (f : β → ℚ) :
    (∑ x ∈ U, if x ∈ A then f x else 0) = ∑ x ∈ A, f x := by
  rw [← sum_filter, filter_mem_eq_inter,inter_eq_right.mpr hs]

theorem reserve_total (hk : 3 ≤ k) (hn : Fintype.card α = 2*k)
    (F : Finset (Finset α)) (τ : Finset α → ℚ) :
    (∑ S ∈ univ.powersetCard (k-1), reserve F τ S) =
      (∑ X ∈ level F (k+1), load τ Xᶜ) + (emptyFaces F k).card := by
  let U := (univ : Finset α).powersetCard (k+1)
  have he (X : Finset α) (hX : X ∈ U) :
      reserve F τ Xᶜ =
      (if X ∈ level F (k+1) then load τ Xᶜ else 0) +
      (if X ∈ emptyFaces F k then 1 else 0) := by
    have hc : X.card = k+1 := (mem_powersetCard.mp hX).2
    simp only [reserve,compl_compl,level,mem_filter,mem_emptyFaces,hc,and_true,true_and,
      ContainsMember]
    split_ifs <;> first | tauto | ring
  have hs : emptyFaces F k ⊆ U := fun _ h =>
    mem_powersetCard.mpr ⟨subset_univ _,(mem_emptyFaces.mp h).1⟩
  rw [compl_sum hk hn, sum_congr rfl he, sum_add_distrib,
    sum_on (level_sub (F := F) (fun A _ => subset_univ A) (k+1)),
    sum_on hs,sum_const,nsmul_eq_mul,mul_one]

def uniques (F : Finset (Finset α)) (k : ℕ) (S : Finset α) : ℚ :=
  ((singleFaces F k S).card : ℚ)

theorem single_cost (hk : 3 ≤ k) (hn : Fintype.card α = 2*k)
    {τ : Finset α → ℚ} (ht : ∀ T, 0 ≤ τ T) (ht' : ∀ T, τ T ≤ 1)
    (hs : ∀ T, 0 < τ T → ∀ X ⊆ T, X.card = k+1 → (∃ A ∈ F, A ⊆ X) → X ∈ F) :
    (∑ S ∈ level F (k-1), uniques F k S * load τ S) ≤
    ((k+1).choose 2 : ℚ) * ((∑ X ∈ level F (k+1), load τ Xᶜ) + (emptyFaces F k).card) := by
  rw [← reserve_total hk hn]
  have he (S : Finset α) : singleFaces F k S = (alone F k).filter (S ⊆ ·) := by
    ext Y
    simp only [singleFaces,alone,mem_filter]; tauto
  simp only [uniques,he]
  exact single_total (by omega) ht ht' hs hn

def lowFree (F : Finset (Finset α)) (k : ℕ) : ℚ :=
  ∑ Y ∈ freeFaces F k, shadowCount (level F (k-1)) Y

theorem other_cost (hk : 3 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) :
    (∑ S ∈ level F (k-1), (((k+1).choose 2 : ℚ) - uniques F k S)) =
      lowFree F k + L₂ F k := by
  let L := level F (k-1)
  let U := (univ : Finset α).powersetCard (k+1)
  let B := freeFaces F k
  let C := manyLow F k
  have he (S : Finset α) (hS : S ∈ L) :
      (((k+1).choose 2 : ℚ) - uniques F k S) =
        ((B.filter (S ⊆ ·)).card : ℚ) + (C.filter (S ⊆ ·)).card := by
    have hcard : S.card = k-1 := (mem_filter.mp hS).2
    have hall : (U.filter (S ⊆ ·)).card = (k+1).choose 2 := by
      unfold U
      rw [above_count (subset_univ S) (by omega),card_univ,hn,hcard,
        show 2*k-(k-1)=k+1 by omega, show k+1-(k-1)=2 by omega]
    have hs (Y : Finset α) (h : Y ∈ U.filter (S ⊆ ·)) :
        Y ∈ B ∨ Y ∈ C ∨ Y ∈ singleFaces F k S := by
      obtain ⟨hY,hsub⟩ := mem_filter.mp h
      have hy : Y.card = k+1 := (mem_powersetCard.mp hY).2
      by_cases h : Y ∈ F
      · have hp : 0 < (L.filter (· ⊆ Y)).card :=
          card_pos.mpr ⟨S,mem_filter.mpr ⟨hS,hsub⟩⟩
        by_cases he : (L.filter (· ⊆ Y)).card = 1
        · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨h,hy⟩,hsub,he⟩))
        · right; left
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨h,hy⟩,?_⟩
          unfold shadowCount
          exact_mod_cast (show 2 ≤ (L.filter (· ⊆ Y)).card by omega)
      · exact Or.inl (mem_freeFaces.mpr ⟨hy,h,
          fun hbad => hi _ (mem_filter.mp hS).1 _ hbad (disjoint_compl_right.mono_left hsub)⟩)
    have hsum : (U.filter (S ⊆ ·)).card =
        (B.filter (S ⊆ ·)).card + (C.filter (S ⊆ ·)).card + (singleFaces F k S).card := by
      have hB : B.filter (S ⊆ ·) ⊆ U.filter (S ⊆ ·) :=
        fun _ h => mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
          (mem_freeFaces.mp (mem_filter.mp h).1).1⟩,(mem_filter.mp h).2⟩
      have hC : C.filter (S ⊆ ·) ⊆ U.filter (S ⊆ ·) :=
        fun _ h => mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
          (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2⟩,(mem_filter.mp h).2⟩
      have hD : singleFaces F k S ⊆ U.filter (S ⊆ ·) := fun _ h =>
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
          (mem_filter.mp (mem_filter.mp h).1).2⟩,(mem_filter.mp h).2.1⟩
      have hu : U.filter (S ⊆ ·) =
          B.filter (S ⊆ ·) ∪ C.filter (S ⊆ ·) ∪ singleFaces F k S := by
        apply Subset.antisymm _ (union_subset (union_subset hB hC) hD)
        intro Y h
        have hsub := (mem_filter.mp h).2
        rcases hs Y h with hb|hc|hd
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hb,hsub⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hc,hsub⟩))
        · exact mem_union_right _ hd
      have hd : Disjoint (B.filter (S ⊆ ·)) (C.filter (S ⊆ ·)) := by
        apply disjoint_left.mpr
        intro Y hb hc
        exact (mem_freeFaces.mp (mem_filter.mp hb).1).2.1
          (mem_filter.mp (mem_filter.mp (mem_filter.mp hc).1).1).1
      have hd' : Disjoint (B.filter (S ⊆ ·) ∪ C.filter (S ⊆ ·)) (singleFaces F k S) := by
        apply disjoint_left.mpr
        intro Y hb hY
        rcases mem_union.mp hb with hb|hc
        · exact (mem_freeFaces.mp (mem_filter.mp hb).1).2.1
            (mem_filter.mp (mem_filter.mp hY).1).1
        · have hl := (mem_filter.mp (mem_filter.mp hc).1).2
          have he := (mem_filter.mp hY).2.2
          unfold shadowCount at hl
          norm_num [he] at hl
      rw [hu,card_union_of_disjoint hd',card_union_of_disjoint hd]
    rw [hall] at hsum
    unfold uniques
    rw [hsum]
    push_cast
    ring
  have swap (G : Finset (Finset α)) :
      (∑ S ∈ L, ((G.filter (S ⊆ ·)).card : ℚ)) = ∑ Y ∈ G, shadowCount L Y := by
    unfold shadowCount
    simp only [← sum_boole (R := ℚ),sum_filter]
    rw [sum_comm]
  rw [sum_congr rfl he,sum_add_distrib,swap,swap]
  rfl

end PetrTemperateIntersecting.Gradient
