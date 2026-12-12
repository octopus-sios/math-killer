import Conjectures.ManickamMiklosSinghi.ProfileMix
import Conjectures.ManickamMiklosSinghi.SevenKNormalize
import Conjectures.ManickamMiklosSinghi.SevenKExposure

/-! Splitting off the two lowest entries; stratification of the remainder. -/

namespace ManickamMiklosSinghi.Eighteen
open Finset Profile SevenK
noncomputable section

abbrev I := Fin 18
abbrev Sub := Finset I

def density (A B : Sub) (k : ℕ) (f : Sub → ℝ) (j : ℕ) :=
  av (pick A B j (k-j)) (fun u => f (u.1 ∪ u.2))

def mass (m k : ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (min m k + 1), (m.choose j:ℝ)*((16-m).choose (k-j):ℝ)*p j

theorem mem_pick {A B : Sub} {i j : ℕ} {u : Pair I}
    (hu : u ∈ pick A B i j) :
    u.1 ⊆ A ∧ u.2 ⊆ B ∧ u.1.card=i ∧ u.2.card=j :=
  let hl := mem_powersetCard.mp (mem_product.mp hu).1
  let hr := mem_powersetCard.mp (mem_product.mp hu).2
  ⟨hl.1,hr.1,hl.2,hr.2⟩

theorem fiber (U A : Sub) (ha : A ⊆ U) (k j : ℕ) (hj : j ≤ k) (f : Sub → ℝ) :
    ∑ u ∈ pick A (U \ A) j (k-j), f (u.1 ∪ u.2) =
    ∑ T ∈ (U.powersetCard k).filter (fun T => (T ∩ A).card = j), f T := by
  have inv (u : Pair I) (hu : u ∈ pick A (U \ A) j (k-j)) :
      Disjoint u.1 u.2 ∧ (u.1 ∪ u.2) ∩ A = u.1 ∧ (u.1 ∪ u.2) \ A = u.2 := by
    obtain ⟨hl,hr,_,_⟩ := mem_pick hu
    have he (i) (hi : i ∈ u.2) : i ∉ A := (mem_sdiff.mp (hr hi)).2
    refine ⟨disjoint_left.mpr (fun i hi hi' => he i hi' (hl hi)),?_,?_⟩
    · ext i
      simp only [mem_inter,mem_union]
      exact ⟨fun ⟨h,h'⟩ => h.resolve_right fun hi => he i hi h',
        fun h => ⟨.inl h,hl h⟩⟩
    · ext i
      simp only [mem_sdiff,mem_union]
      exact ⟨fun ⟨h,h'⟩ => h.resolve_left fun hi => h' (hl hi),
        fun h => ⟨.inr h,he i h⟩⟩
  apply sum_bij (fun u _ => u.1 ∪ u.2)
  · intro u hu
    obtain ⟨hl,hr,h1,h2⟩ := mem_pick hu
    obtain ⟨hd,h3,_⟩ := inv u hu
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hl.trans ha) (hr.trans sdiff_subset),
      by rw [card_union_of_disjoint hd,h1,h2,Nat.add_sub_of_le hj]⟩,by rw [h3,h1]⟩
  · intro u hu v hv he
    apply Prod.ext
    · rw [← (inv u hu).2.1,he,(inv v hv).2.1]
    · rw [← (inv u hu).2.2,he,(inv v hv).2.2]
  · intro T hT
    obtain ⟨hK,hA⟩ := mem_filter.mp hT
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp hK
    refine ⟨(T ∩ A,T \ A),mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,hA⟩,
      mem_powersetCard.mpr ⟨?_,?_⟩⟩, (union_comm _ _).trans (sdiff_union_inter T A)⟩
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨ht h1,h2⟩
    · have := card_sdiff_add_card_inter T A
      change (T \ A).card = _
      omega
  · intro _ _; rfl

theorem stratify {U A : Sub} (hu : U.card=16) (ha : A ⊆ U) (k : ℕ) (f : Sub → ℝ) :
    mass A.card k (density A (U \ A) k f) = ∑ T ∈ U.powersetCard k, f T := by
  have hm (T) (hT : T ∈ U.powersetCard k) :
      (T ∩ A).card ∈ range (min A.card k + 1) := by
    have h1 : (T ∩ A).card ≤ A.card := card_le_card inter_subset_right
    have h2 : (T ∩ A).card ≤ T.card := card_le_card inter_subset_left
    have h3 := (mem_powersetCard.mp hT).2
    rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to (g:=fun T : Sub => (T ∩ A).card) hm f,mass]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  let P := pick A (U \ A) j (k-j)
  have hc : (P.card:ℝ) = (A.card.choose j:ℝ)*((16-A.card).choose (k-j):ℝ) := by
    simp [P,pick,card_powersetCard,card_sdiff_of_subset ha,hu]
  rw [← hc,← fiber U A ha k j (by omega),density]
  change (P.card:ℝ)*av P _ = ∑ u ∈ P, f (u.1 ∪ u.2)
  by_cases hn : P.Nonempty
  · exact mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr hn).ne' : (P.card:ℝ) ≠ 0)
  · simp [not_nonempty_iff_eq_empty.mp hn,av]

theorem score_nn (x : I → ℝ) (S : Sub) : 0 ≤ score x S := by
  unfold score nonnegInd
  split <;> norm_num

theorem score_le (x : I → ℝ) (S : Sub) : score x S ≤ 1 := by
  unfold score nonnegInd
  split <;> norm_num

def credit (x : I → ℝ) (i : I) (S : Sub) := score x (insert i S)

theorem split_score (x : I → ℝ) (U : Sub) (i : I) (hi : i ∈ U) :
    (∑ T ∈ (U.erase i).powersetCard 7, credit x i T) +
      (∑ T ∈ (U.erase i).powersetCard 8, score x T) =
      ∑ S ∈ U.powersetCard 8, score x S := by
  rw [show (∑ T ∈ (U.erase i).powersetCard 7, credit x i T) =
      ∑ T ∈ (U.erase i).powersetCard 7, score x (insert i T) from rfl,
    sum_insert_slice U i 7 hi,powersetCard_erase_eq]
  simp only [sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun S _ => by by_cases h : i ∈ S <;> simp [h]

theorem count_ge (x : I → ℝ) (i j : I) (h : i ≠ j) :
    let U := (univ.erase j).erase i
    (∑ S ∈ U.powersetCard 8, score x S) + (∑ S ∈ U.powersetCard 7, credit x i S) +
      (∑ S ∈ U.powersetCard 7, credit x j S) ≤ (nonnegKSubsets 18 8 x).card := by
  let V := (univ : Sub).erase j
  let U := V.erase i
  have h1 : i ∈ V := mem_erase.mpr ⟨h,mem_univ _⟩
  have he : ((nonnegKSubsets 18 8 x).card:ℝ) =
      ∑ S ∈ univ.powersetCard 8, score x S := by
    simp [nonnegKSubsets,good,score,nonnegInd,← sum_filter]
  have hs : U.powersetCard 7 ⊆ V.powersetCard 7 := fun T ht =>
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans (erase_subset _ _),
      (mem_powersetCard.mp ht).2⟩
  have hl := sum_le_sum_of_subset_of_nonneg (f:=credit x j) hs
    (fun S _ _ => score_nn x (insert j S))
  have hV := split_score x univ j (mem_univ _)
  have hU := split_score x V i h1
  dsimp only
  linarith only [he,hl,hU,hV]

theorem complement (U : Sub) (h : U.card=16) (f : Sub → ℝ) :
    ∑ T ∈ U.powersetCard 8, f (U \ T) = ∑ T ∈ U.powersetCard 8, f T := by
  have hc (T) (ht : T ∈ U.powersetCard 8) : U \ T ∈ U.powersetCard 8 :=
    mem_powersetCard.mpr ⟨sdiff_subset,by rw [rem_card ht,h]⟩
  have hd (T) (ht : T ∈ U.powersetCard 8) : U \ (U \ T) = T := by
    have hv := (mem_powersetCard.mp ht).1
    ext i
    simp only [mem_sdiff]
    have hi : i ∈ T → i ∈ U := fun ht => hv ht
    tauto
  apply sum_bij (fun T _ => U \ T)
  · exact hc
  · intro S hs T ht he
    rw [← hd _ hs,he,hd _ ht]
  · exact fun T ht => ⟨_,hc T ht,hd T ht⟩
  · intro _ _; rfl

end
end ManickamMiklosSinghi.Eighteen
