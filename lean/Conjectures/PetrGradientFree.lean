import Conjectures.PetrGradientEnds

/-! Charges at unoccupied opposite faces. A marker i on a face Z
records the virtual middle set complementary to Z−i. -/
namespace PetrTemperateIntersecting.Gradient
open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {k : ℕ} {F : Finset (Finset α)} {K T Z : Finset α} {i a : α}
variable {M : Finset α → Finset α}

def markers (F : Finset (Finset α)) (k : ℕ) (Z : Finset α) :=
  Z.filter (fun i => (Z.erase i)ᶜ ∈ virtualLayer F k)

def other (F : Finset (Finset α)) (k : ℕ) (Z : Finset α) :=
  Z \ markers F k Z

def capacity (F : Finset (Finset α)) (k : ℕ) (Z : Finset α) : ℚ :=
  (markers F k Z).card * ((other F k Z).card : ℚ)

theorem marked_out (hi : Intersecting F) (hm : i ∈ markers F k Z) :
    ¬ ContainsMember F (Z.erase i) := by
  obtain ⟨A,hA,hsub⟩ := (mem_virtualLayer.mp (mem_filter.mp hm).2).2
  rintro ⟨B,hB,h⟩
  exact hi B hB A hA (Disjoint.mono h hsub disjoint_compl_right)

theorem mixed_pairs (hi : Intersecting F) (hk : 100 ≤ k) (hc : Z.card = k+1) :
    capacity F k Z + shadowCount (virtualLayer F (k-1)) Z ≤ ((k+1).choose 2 : ℚ) := by
  let R := markers F k Z
  let B := other F k Z
  let U := (virtualLayer F (k-1)).filter (· ⊆ Z)
  let Y := Z.powersetCard (k-1)
  have hs : U ⊆ Y := fun _ h => mem_powersetCard.mpr
    ⟨(mem_filter.mp h).2,(mem_virtualLayer.mp (mem_filter.mp h).1).1⟩
  have hm : (R ×ˢ B).card ≤ (Y \ U).card := by
    refine card_le_card_of_injOn (fun p : α × α => (Z.erase p.1).erase p.2) ?_ ?_
    · rintro ⟨i,a⟩ h
      obtain ⟨h₁,h₂⟩ := mem_product.mp h
      have ha := mem_sdiff.mp h₂
      have hne : a ≠ i := fun e => ha.2 (e.symm ▸ h₁)
      have hz := (mem_filter.mp h₁).1
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans (erase_subset _ _),
        ?_⟩, ?_⟩
      · change ((Z.erase i).erase a).card = k-1
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne,ha.1⟩),card_erase_of_mem hz,hc]
        omega
      · intro hh
        obtain ⟨A,hA,hsub⟩ := (mem_virtualLayer.mp (mem_filter.mp hh).1).2
        exact marked_out hi h₁ ⟨A,hA,hsub.trans (erase_subset _ _)⟩
    · rintro ⟨i,a⟩ h ⟨j,b⟩ h' he
      obtain ⟨hi,ha⟩ := mem_product.mp h
      obtain ⟨hj,hb⟩ := mem_product.mp h'
      change (Z.erase i).erase a = (Z.erase j).erase b at he
      have hij : i = j := by
        by_contra hn
        have hib : i ≠ b := fun e => (mem_sdiff.mp hb).2 (e ▸ hi)
        have hmem : i ∈ (Z.erase j).erase b :=
          mem_erase.mpr ⟨hib,mem_erase.mpr ⟨hn,(mem_filter.mp hi).1⟩⟩
        rw [← he] at hmem
        simp at hmem
      subst j
      have hab : a = b := by
        by_contra hn
        have hai : a ≠ i := fun e => (mem_sdiff.mp ha).2 (e.symm ▸ hi)
        have hmem : a ∈ (Z.erase i).erase b :=
          mem_erase.mpr ⟨hn,mem_erase.mpr ⟨hai,(mem_sdiff.mp ha).1⟩⟩
        rw [← he] at hmem
        simp at hmem
      subst b
      rfl
  have hu := card_sdiff_add_card_eq_card hs
  have hy : Y.card = (k+1).choose 2 := by
    unfold Y
    rw [card_powersetCard,hc,
      Nat.choose_symm_of_eq_add (show k+1=(k-1)+2 by omega)]
  rw [card_product] at hm
  unfold capacity shadowCount
  exact_mod_cast (show R.card * B.card + U.card ≤ (k+1).choose 2 by omega)

theorem capacity_small (F : Finset (Finset α)) (hk : 100 ≤ k) (hc : Z.card = k+1) :
    capacity F k Z ≤ 51/100 * ((k+1).choose 2 : ℚ) := by
  have hs : markers F k Z ⊆ Z := filter_subset _ _
  have he : ((other F k Z).card:ℚ) + (markers F k Z).card = k+1 := by
    exact_mod_cast (card_sdiff_add_card_eq_card hs).trans hc
  have hb : ((k+1).choose 2:ℚ)*2 = ((k:ℚ)+1)*k := by
    have h := Nat.choose_succ_right_eq (k+1) 1
    rw [Nat.choose_one_right,Nat.add_sub_cancel] at h
    exact_mod_cast h
  unfold capacity
  nlinarith only [hb,congrArg (fun x : ℚ => x^2) he,
    sq_nonneg (((markers F k Z).card:ℚ) - (other F k Z).card),
    show (100:ℚ) ≤ k by exact_mod_cast hk,
    mul_le_mul_of_nonneg_right (show (100:ℚ) ≤ k by exact_mod_cast hk) (Nat.cast_nonneg (α := ℚ) k)]

def freeRaw (F : Finset (Finset α)) (k : ℕ) (M : Finset α → Finset α)
    (K T : Finset α) : ℚ :=
  ∑ i ∈ K with insert i Kᶜ ∉ F, ((ends F k M K T i).card : ℚ)

theorem freeRaw_nonneg (F : Finset (Finset α)) (k : ℕ) (M : Finset α → Finset α)
    (K T : Finset α) : 0 ≤ freeRaw F k M K T :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem free_raw_row (hi : Intersecting F) (hn : Fintype.card α = 2*k)
    (hK : K ∈ virtualLayer F k) (hx : i ∈ K) (hz : insert i Kᶜ ∉ F) :
    (∑ T ∈ tops F k K, ((ends F k M K T i).card : ℚ)) ≤
      ∑ Z ∈ freeHit F k, if i ∈ markers F k Z ∧ (Z.erase i)ᶜ = K then
        ((other F k Z).card : ℚ) else 0 := by
  let Z := insert i Kᶜ
  have hnneg (Y : Finset α) (_ : Y ∈ freeHit F k) :
      0 ≤ if i ∈ markers F k Y ∧ (Y.erase i)ᶜ = K then
        ((other F k Y).card : ℚ) else 0 := by split <;> positivity
  by_cases h : ∃ T ∈ tops F k K, (ends F k M K T i).Nonempty
  · obtain ⟨T,ht,a,ha⟩ := h
    have hu : ContainsMember F Z :=
      ⟨_,(mem_filter.mp (end_data ha).2.1).1,low_sub (mem_filter.mp ht).2 i⟩
    have hZ : Z ∈ freeHit F k := by
      have hh : Z.card = k+1 := by
        unfold Z
        rw [card_insert_of_notMem (by simpa using hx),card_compl,hn,(mem_virtualLayer.mp hK).1]
        omega
      exact mem_filter.mpr ⟨mem_freeFaces.mpr ⟨hh,hz,hu.compl_notMem hi⟩,hu⟩
    have hc : (Z.erase i)ᶜ = K := by simp [Z,hx]
    have hm : i ∈ markers F k Z := mem_filter.mpr ⟨mem_insert_self _ _,hc.symm ▸ hK⟩
    refine le_trans ?_ (single_le_sum hnneg hZ)
    rw [ite_eq_left ⟨hm,hc⟩]
    apply count_labels _ (fun T => ends F k M K T i)
    · intro T ht a ha
      exact mem_sdiff.mpr ⟨(end_data ha).2.2.2.1,fun hma => marked_out hi hma
        ⟨_,(mem_filter.mp (end_data ha).2.1).1,end_sub (mem_filter.mp ht).2 hx ha⟩⟩
    · intro T ht T' ht' a ha ha'
      exact end_unique (mem_filter.mp ht).2 (mem_filter.mp ht').2 hx ha ha'
  · refine le_trans ?_ (sum_nonneg hnneg)
    apply sum_nonpos
    intro T ht
    have he := not_nonempty_iff_eq_empty.mp (show ¬ (ends F k M K T i).Nonempty from
      fun ha => h ⟨T,ht,ha⟩)
    simp [he]

/-- Summing over all choices of K and i costs at most r(k+1−r)
on each unoccupied face Z with r markers. -/
theorem free_endpoints (hi : Intersecting F) (hn : Fintype.card α = 2*k)
    (M : Finset α → Finset α) :
    (∑ K ∈ virtualLayer F k, ∑ T ∈ tops F k K,
      freeRaw F k M K T / shadowCount (virtualLayer F k) T) ≤
      ∑ Z ∈ freeHit F k, capacity F k Z := by
  let P := fun (K : Finset α) (i : α) (Z : Finset α) =>
    if i ∈ markers F k Z ∧ (Z.erase i)ᶜ = K then ((other F k Z).card : ℚ) else 0
  calc
    _ ≤ ∑ K ∈ virtualLayer F k, ∑ i : α, ∑ Z ∈ freeHit F k, P K i Z := by
      apply sum_le_sum
      intro K hK
      refine le_trans (b := ∑ T ∈ tops F k K, freeRaw F k M K T) ?_ ?_
      · apply sum_le_sum
        intro T hT
        refine div_le_self (freeRaw_nonneg _ _ _ _ _) ?_
        have hne : ((virtualLayer F k).filter (· ⊆ T)).Nonempty :=
          ⟨K,mem_filter.mpr ⟨hK,(mem_filter.mp hT).2⟩⟩
        unfold shadowCount
        exact_mod_cast (show 1 ≤ ((virtualLayer F k).filter (· ⊆ T)).card from card_pos.mpr hne)
      · unfold freeRaw
        rw [sum_comm]
        refine le_trans (sum_le_sum (fun i h => free_raw_row (M := M) hi hn hK
          (mem_filter.mp h).1 (mem_filter.mp h).2)) ?_
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro i _ _
        exact sum_nonneg fun Z _ => by split <;> positivity
    _ = ∑ Z ∈ freeHit F k, capacity F k Z := by
      simp only [P]
      rw [sum_comm]
      calc
        _ = ∑ i : α, ∑ Z ∈ freeHit F k,
            if i ∈ markers F k Z then ((other F k Z).card : ℚ) else 0 := by
          apply sum_congr rfl
          intro i _
          rw [sum_comm]
          apply sum_congr rfl
          intro Z _
          by_cases h : i ∈ markers F k Z
          · simp only [h,true_and,↓reduceIte]
            have hx : insert i Zᶜ ∈ virtualLayer F k := by simpa using (mem_filter.mp h).2
            simp [eq_comm,hx]
          · simp [h]
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro Z _
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, capacity]


/-- The non-low virtual charges, true lows, and mixed-pair charges
fit simultaneously at every free face that contains a member. -/
theorem capacity_total (hi : Intersecting F) (hk : 100 ≤ k) :
    (∑ Z ∈ freeHit F k, capacity F k Z) +
      (∑ Z ∈ freeFaces F k, shadowCount (virtualGap F (k-1)) Z) +
      (∑ Z ∈ freeFaces F k, shadowCount (level F (k-1)) Z) ≤
      (freeHit F k).card * ((k+1).choose 2 : ℚ) := by
  let L := level F (k-1)
  let D := virtualLayer F (k-1)
  have he (Z : Finset α) : shadowCount (virtualGap F (k-1)) Z + shadowCount L Z =
      shadowCount D Z := by
    have hs : L.filter (· ⊆ Z) ⊆ D.filter (· ⊆ Z) := fun A h =>
      mem_filter.mpr ⟨level_subset_virtual _ _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    have he : (virtualGap F (k-1)).filter (· ⊆ Z) =
        D.filter (· ⊆ Z) \ L.filter (· ⊆ Z) := by
      ext A
      simp only [virtualGap,D,L,mem_filter,mem_sdiff]
      tauto
    unfold shadowCount
    rw [he, ← Nat.cast_add,card_sdiff_add_card_eq_card hs]
  have hs : ∑ Z ∈ freeFaces F k, shadowCount D Z = ∑ Z ∈ freeHit F k, shadowCount D Z := by
    symm
    apply sum_subset (filter_subset _ _)
    intro Y hy hn
    have hem : D.filter (· ⊆ Y) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨hA,hsub⟩ := mem_filter.mp ha
      obtain ⟨B,hB,hba⟩ := (mem_virtualLayer.mp hA).2
      exact hn (mem_filter.mpr ⟨hy,⟨B,hB,hba.trans hsub⟩⟩)
    simp [shadowCount,hem]
  rw [add_assoc, ← sum_add_distrib, sum_congr rfl (fun Z (_ : Z ∈ freeFaces F k) => he Z), hs,
    ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun Z h => mixed_pairs hi hk (mem_freeFaces.mp (mem_filter.mp h).1).1

theorem capacity_total_small (F : Finset (Finset α)) (hk : 100 ≤ k) :
    (∑ Z ∈ freeHit F k, capacity F k Z) ≤
      51/100 * (freeFaces F k).card * ((k+1).choose 2 : ℚ) := by
  have hb := sum_le_card_nsmul (freeHit F k) (capacity F k) (51/100 * ((k+1).choose 2 : ℚ))
    (fun Z h => capacity_small F hk (mem_freeFaces.mp (mem_filter.mp h).1).1)
  rw [nsmul_eq_mul] at hb
  have hs : ((freeHit F k).card : ℚ) ≤ (freeFaces F k).card := Nat.cast_le.mpr
    (card_le_card (filter_subset _ _))
  refine hb.trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_)
  ring

end PetrTemperateIntersecting.Gradient
