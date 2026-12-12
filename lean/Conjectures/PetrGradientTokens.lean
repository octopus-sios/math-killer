import Conjectures.PetrGradientFree

/-! Distribute the linear shadow loss of a chosen (k+2)-set to
its missing faces. The part not covered by the face price is
bounded by the weighted endpoint charges. -/
namespace PetrTemperateIntersecting.Gradient
open Finset
open PetrTemperateIntersecting.Slice

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {k : ℕ} {F : Finset (Finset α)} {K T X : Finset α} {i : α}
variable {M : Finset α → Finset α}

def Good (F : Finset (Finset α)) (k : ℕ) (M : Finset α → Finset α) :=
  ∀ T ∈ level F (k+2), M T ⊆ T ∧ (∀ i ∈ M T, T.erase i ∉ F) ∧
    ((M T).card : ℚ) = shadowCount (virtualLayer F k) T

theorem choose_missing (hf : Filled F) (ht : Temperate F) (k : ℕ) :
    ∃ M, Good F k M := by
  have he (T : Finset α) : ∃ U : Finset α, T ∈ level F (k+2) →
      U ⊆ T ∧ (∀ i ∈ U, T.erase i ∉ F) ∧
        (U.card : ℚ) = shadowCount (virtualLayer F k) T := by
    by_cases hT : T ∈ level F (k+2)
    swap
    · exact ⟨∅,fun h => False.elim (hT h)⟩
    obtain ⟨h,hc⟩ := mem_filter.mp hT
    let B := T.filter fun i => T.erase i ∈ F
    let D := (virtualLayer F k).filter (· ⊆ T)
    let G := B.image (T.erase ·)
    have hG : G.card = B.card := by
      refine card_image_of_injOn ?_
      intro i hi j hj he
      change T.erase i = T.erase j at he
      by_contra hn
      have hh : i ∈ T.erase j := mem_erase.mpr ⟨hn,(mem_filter.mp hi).1⟩
      rw [← he] at hh
      exact notMem_erase _ _ hh
    have hg {A} (hA : A ∈ G) : A ∈ F ∧ A ⊆ T ∧ A.card = k+1 := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hA
      exact ⟨(mem_filter.mp hi).2,erase_subset _ _,by
        rw [card_erase_of_mem (mem_filter.mp hi).1,hc]; omega⟩
    have hd {A} (hA : A ∈ D) : A ∈ F ∧ A ⊆ T ∧ A.card = k := by
      obtain ⟨hv,hs⟩ := mem_filter.mp hA
      exact ⟨middle_inside hf h hv hs,hs,(mem_virtualLayer.mp hv).1⟩
    have hdis : Disjoint G D := disjoint_left.mpr fun _ h₁ h₂ =>
      Nat.succ_ne_self k ((hg h₁).2.2.symm.trans (hd h₂).2.2)
    have hout : T ∉ G ∪ D := by
      intro hx
      rcases mem_union.mp hx with hx|hx
      · have := (hg hx).2.2; omega
      · have := (hd hx).2.2; omega
    have hs : insert T (G ∪ D) ⊆ F.filter (· ⊆ T) := by
      intro A hA
      rcases mem_insert.mp hA with rfl|hu
      · exact mem_filter.mpr ⟨h,Subset.refl _⟩
      rcases mem_union.mp hu with hu|hu
      · exact mem_filter.mpr ⟨(hg hu).1,(hg hu).2.1⟩
      · exact mem_filter.mpr ⟨(hd hu).1,(hd hu).2.1⟩
    have hb := (card_le_card hs).trans (ht T h)
    rw [card_insert_of_notMem hout,card_union_of_disjoint hdis,hG] at hb
    have hl := card_filter_add_card_filter_not (s := T) (fun i => T.erase i ∈ F)
    have hp : D.card ≤ (T.filter fun i => T.erase i ∉ F).card := by
      unfold B at hb
      omega
    obtain ⟨U,hu⟩ := powersetCard_nonempty.mpr hp
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hu
    exact ⟨U,fun _ => ⟨hsub.trans (filter_subset _ _),fun i hi => (mem_filter.mp (hsub hi)).2,
      congrArg Nat.cast hcard⟩⟩
  exact ⟨fun T => Classical.choose (he T),fun T => Classical.choose_spec (he T)⟩

/-- A face below a member is charged at two units if unoccupied,
at the witness count if forced, and at zero otherwise. -/
def faceBill (F : Finset (Finset α)) (k : ℕ) (X : Finset α) : ℚ :=
  if Xᶜ ∈ level F (k-1) then witnessWeight (level F (k-1)) Xᶜ
  else if X ∉ F ∧ ¬ ContainsMember F X then 2 else 0

theorem faceBill_nonneg (F : Finset (Finset α)) (k : ℕ) (X : Finset α) :
    0 ≤ faceBill F k X := by
  unfold faceBill
  split_ifs <;> positivity

theorem two_tokens (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) (hf : Filled F) (hm : Good F k M)
    (hT : T ∈ level F (k+2)) (hK : K ∈ virtualLayer F k)
    (hkt : K ⊆ T) (him : i ∈ M T) :
    2 ≤ faceBill F k (T.erase i) + if i ∈ K then
      ((ends F k M K T i).card : ℚ) else 0 := by
  have hh := (hm T hT).2.1 i him
  by_cases h : (T.erase i)ᶜ ∈ level F (k-1)
  · have hx : i ∈ K := by
      by_contra hn
      have hs : K ⊆ T.erase i := fun x hx =>
        mem_erase.mpr ⟨fun he => hn (he ▸ hx),hkt hx⟩
      exact hi K (middle_inside hf (mem_filter.mp hT).1 hK hkt)
        _ (mem_filter.mp h).1 (disjoint_compl_right.mono_left hs)
    have hc : (insert i Kᶜ).card = k+1 := by
      rw [card_insert_of_notMem (by simpa using hx),card_compl,hn,(mem_virtualLayer.mp hK).1]
      omega
    have hl := singleEnds_bound hk h (low_sub hkt i) hc
    rw [faceBill, ite_eq_left h, ite_eq_left hx, ends, ite_eq_left ⟨him,h⟩]
    exact_mod_cast (show 2 ≤ witnessWeight (level F (k-1)) (T.erase i)ᶜ +
      (singleEnds (level F (k-1)) (T.erase i)ᶜ (insert i Kᶜ)).card by omega)
  · have he : ¬ ContainsMember F (T.erase i) := by
      rintro ⟨A,hA,hsub⟩
      exact hh (hf T (mem_filter.mp hT).1 A hA _ hsub (erase_subset _ _))
    rw [faceBill, ite_eq_right h, ite_eq_left ⟨hh,he⟩]
    apply le_add_of_nonneg_right
    split <;> positivity

theorem raw_nonneg (F : Finset (Finset α)) (k : ℕ) (M : Finset α → Finset α)
    (K T : Finset α) : 0 ≤ selectedRaw F k M K T + freeRaw F k M K T :=
  add_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (freeRaw_nonneg _ _ _ _ _)

theorem one_middle (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) (hf : Filled F) (hm : Good F k M)
    (hT : T ∈ level F (k+2)) (hK : K ∈ virtualLayer F k) (hkt : K ⊆ T) :
    2 * shadowCount (virtualLayer F k) T ≤
      (∑ i ∈ T, faceBill F k (T.erase i)) +
      (selectedRaw F k M K T + freeRaw F k M K T) := by
  have hh := sum_le_sum (s := M T) (fun i him => two_tokens hk hn hi hf hm hT hK hkt him)
  rw [sum_const,nsmul_eq_mul,(hm T hT).2.2,mul_comm,sum_add_distrib,← sum_filter] at hh
  refine hh.trans (add_le_add (sum_le_sum_of_subset_of_nonneg (hm T hT).1
    (fun _ _ _ => faceBill_nonneg _ _ _)) ?_)
  have he : selectedRaw F k M K T + freeRaw F k M K T =
      ∑ i ∈ K, ((ends F k M K T i).card : ℚ) := by
    unfold selectedRaw freeRaw
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : insert i Kᶜ ∈ F <;> simp [h]
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ => Nat.cast_nonneg _)

/-- Average over the virtual middle sets inside T. -/
theorem one_top (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) (hf : Filled F) (hm : Good F k M)
    (hT : T ∈ level F (k+2)) {τ : ℚ} (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    (1-τ) * (2 * shadowCount (virtualLayer F k) T) ≤
      (∑ i ∈ T, (1-τ) * faceBill F k (T.erase i)) +
      ∑ K ∈ virtualLayer F k with K ⊆ T,
        (selectedRaw F k M K T + freeRaw F k M K T) / shadowCount (virtualLayer F k) T := by
  let B := (virtualLayer F k).filter (· ⊆ T)
  let d := shadowCount (virtualLayer F k) T
  have hd : (B.card : ℚ) = d := rfl
  by_cases hp : 0 < d
  · rw [← mul_sum]
    have he := sum_le_sum (s := B) (fun K h =>
      one_middle hk hn hi hf hm hT (mem_filter.mp h).1 (mem_filter.mp h).2)
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul,hd] at he
    have hw : (∑ K ∈ B, (selectedRaw F k M K T + freeRaw F k M K T) / d) =
        (∑ K ∈ B, (selectedRaw F k M K T + freeRaw F k M K T)) / d := by
      simp only [div_eq_mul_inv,sum_mul]
    have hnon := sum_nonneg (s := B) (fun K _ => raw_nonneg F k M K T)
    change (1-τ) * (2*d) ≤ _ + ∑ K ∈ B, (selectedRaw F k M K T + freeRaw F k M K T) / d
    rw [hw]
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
    linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht'),mul_nonneg ht hnon]
  · have he : d = 0 := le_antisymm (not_lt.mp hp) (hd ▸ Nat.cast_nonneg B.card)
    rw [show shadowCount (virtualLayer F k) T = 0 from he,mul_zero,mul_zero]
    exact add_nonneg (sum_nonneg fun _ _ => mul_nonneg (sub_nonneg.mpr ht') (faceBill_nonneg _ _ _))
      (sum_nonneg fun _ _ => div_nonneg (raw_nonneg _ _ _ _ _) le_rfl)

end PetrTemperateIntersecting.Gradient
