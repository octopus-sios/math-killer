import Conjectures.PetrGradientJoin
import Conjectures.PetrWitness
import Conjectures.PetrDeep

/-! Counting degree-one endpoint charges on selected opposite faces. -/
namespace PetrTemperateIntersecting.Gradient
open Finset
open PetrTemperateIntersecting.Slice

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {k : ℕ} {F : Finset (Finset α)} {K T Y : Finset α} {i a : α}

theorem middle_inside (hf : Filled F) (hT : T ∈ F)
    (hK : K ∈ virtualLayer F k) (hst : K ⊆ T) : K ∈ F := by
  obtain ⟨C,hC,h⟩ := (mem_virtualLayer.mp hK).2
  exact hf T hT C hC K h hst

theorem virtual_sub (F : Finset (Finset α)) (k : ℕ) :
    virtualLayer F k ⊆ Slice.layer α k :=
  fun _ h => mem_powersetCard.mpr ⟨subset_univ _,(mem_virtualLayer.mp h).1⟩

omit [Fintype α] in
theorem shadow_mono {D : Finset (Finset α)} (h : Y ⊆ T) :
    shadowCount D Y ≤ shadowCount D T := by
  unfold shadowCount
  apply Nat.cast_le.mpr
  apply card_le_card
  intro X hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h₁,h₂.trans h⟩

/-- If a face Y under T contains a middle set, every middle set there
gives a further selected face, by adjoining the element T−Y. -/
theorem small_shadow (hf : Filled F) (ht : Temperate F)
    (hT : T ∈ level F (k+2)) (hK : K ∈ virtualLayer F k)
    (hKY : K ⊆ Y) (hYT : Y ⊆ T) (hc : Y.card = k+1) :
    2 * shadowCount (virtualLayer F k) Y ≤ (k:ℚ)+1 := by
  obtain ⟨hTf,hTc⟩ := mem_filter.mp hT
  have hn : ¬ T ⊆ Y := by intro h; have := card_le_card h; omega
  obtain ⟨b,hb,hb'⟩ := not_subset.mp hn
  have hY := hf T hTf K (middle_inside hf hTf hK (hKY.trans hYT)) Y hKY hYT
  let L := (virtualLayer F k).filter (· ⊆ Y)
  let G := L.image (insert b)
  have he (X : Finset α) (hX : X ∈ L) : b ∉ X := fun h => hb' ((mem_filter.mp hX).2 h)
  have hG : G.card = L.card := by
    refine card_image_of_injOn ?_
    intro X hx W hw h
    change insert b X = insert b W at h
    simpa [he X hx,he W hw] using congrArg (fun S : Finset α => S.erase b) h
  have hmem {Z : Finset α} (hz : Z ∈ G) : Z ∈ F ∧ Z ⊆ T ∧ Z.card = k+1 ∧ b ∈ Z := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hz
    obtain ⟨hd,hxy⟩ := mem_filter.mp hX
    have hu := insert_subset hb (hxy.trans hYT)
    exact ⟨hf T hTf X (middle_inside hf hTf hd (hxy.trans hYT)) _ (subset_insert _ _) hu,
      hu, by rw [card_insert_of_notMem (he X hX),(mem_virtualLayer.mp hd).1],
      mem_insert_self _ _⟩
  have hx {X : Finset α} (h : X ∈ L) : X.card = k := (mem_virtualLayer.mp (mem_filter.mp h).1).1
  have hdis : Disjoint G L := disjoint_left.mpr fun _ hg hl => he _ hl (hmem hg).2.2.2
  have hy : Y ∉ G ∪ L := by
    intro hy
    rcases mem_union.mp hy with h|h
    · exact hb' (hmem h).2.2.2
    · have := hx h; omega
  have hz : T ∉ insert Y (G ∪ L) := by
    intro hz
    rcases mem_insert.mp hz with h|h
    · rw [h] at hTc; omega
    rcases mem_union.mp h with h|h
    · have := (hmem h).2.2.1; omega
    · have := hx h; omega
  have hs : insert T (insert Y (G ∪ L)) ⊆ F.filter (· ⊆ T) := by
    intro X hX
    rcases mem_insert.mp hX with rfl|h
    · exact mem_filter.mpr ⟨hTf,Subset.refl _⟩
    rcases mem_insert.mp h with rfl|h
    · exact mem_filter.mpr ⟨hY,hYT⟩
    rcases mem_union.mp h with h|h
    · exact mem_filter.mpr ⟨(hmem h).1,(hmem h).2.1⟩
    · have hxt := (mem_filter.mp h).2.trans hYT
      exact mem_filter.mpr ⟨middle_inside hf hTf (mem_filter.mp h).1 hxt,hxt⟩
  have hp := (card_le_card hs).trans (ht T hTf)
  rw [card_insert_of_notMem hz, card_insert_of_notMem hy, card_union_of_disjoint hdis,hG] at hp
  unfold shadowCount
  exact_mod_cast (show 2*L.card ≤ k+1 by omega)

def tops (F : Finset (Finset α)) (k : ℕ) (K : Finset α) :=
  (level F (k+2)).filter (K ⊆ ·)

theorem top_rows (hf : Filled F) (ht : Temperate F)
    (hK : K ∈ virtualLayer F k) (hT : T ∈ tops F k K) :
    K ⊆ T ∧ T.card = k+2 ∧ T \ K ⊆ qRows k (virtualLayer F k) K := by
  obtain ⟨hT,hsub⟩ := mem_filter.mp hT
  refine ⟨hsub,(mem_filter.mp hT).2,?_⟩
  intro a ha
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
  exact mem_filter.mpr ⟨mem_compl.mpr h₂, small_shadow hf ht hT hK
    (subset_insert _ _) (insert_subset h₁ hsub)
    (by rw [card_insert_of_notMem h₂,(mem_virtualLayer.mp hK).1])⟩

/-- M T indexes the missing faces of T chosen to receive a token pair. -/
def ends (F : Finset (Finset α)) (k : ℕ) (M : Finset α → Finset α)
    (K T : Finset α) (i : α) : Finset α :=
  if i ∈ M T ∧ (T.erase i)ᶜ ∈ level F (k-1) then
    singleEnds (level F (k-1)) (T.erase i)ᶜ (insert i Kᶜ)
  else ∅

variable {M : Finset α → Finset α}

theorem end_data (h : a ∈ ends F k M K T i) :
    i ∈ M T ∧ (T.erase i)ᶜ ∈ level F (k-1) ∧ a ∈ T \ K ∧
    a ∈ insert i Kᶜ ∧
    ((level F (k-1)).filter (· ⊆ (insert i Kᶜ).erase a)).card = 1 := by
  unfold ends at h
  split at h
  · rename_i h₀
    obtain ⟨ha,hc⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
    have he : a ∈ T.erase i := by simpa using h₂
    obtain ⟨hne,hat⟩ := mem_erase.mp he
    exact ⟨h₀.1,h₀.2,mem_sdiff.mpr ⟨hat,mem_compl.mp ((mem_insert.mp h₁).resolve_left hne)⟩,
      h₁,hc⟩
  · simp at h

theorem low_sub (hKT : K ⊆ T) (i : α) :
    (T.erase i)ᶜ ⊆ insert i Kᶜ := by
  intro x hx
  by_cases h : x = i
  · exact mem_insert.mpr (Or.inl h)
  · exact mem_insert.mpr (Or.inr (mem_compl.mpr fun hK =>
      mem_compl.mp hx (mem_erase.mpr ⟨h,hKT hK⟩)))

theorem end_sub (hKT : K ⊆ T) (hi : i ∈ K) (h : a ∈ ends F k M K T i) :
    (T.erase i)ᶜ ⊆ (insert i Kᶜ).erase a := by
  intro x hx
  refine mem_erase.mpr ⟨?_,low_sub hKT i hx⟩
  rintro rfl
  obtain ⟨hat,hak⟩ := mem_sdiff.mp (end_data h).2.2.1
  exact mem_compl.mp hx (mem_erase.mpr ⟨fun h => hak (h.symm ▸ hi),hat⟩)

theorem end_unique {T' : Finset α} (ht : K ⊆ T) (ht' : K ⊆ T') (hi : i ∈ K)
    (h : a ∈ ends F k M K T i) (h' : a ∈ ends F k M K T' i) : T = T' := by
  obtain ⟨W,hw⟩ := card_eq_one.mp (end_data h).2.2.2.2
  have hz : (T.erase i)ᶜ = (T'.erase i)ᶜ := by
    have h₁ : (T.erase i)ᶜ ∈ (level F (k-1)).filter (· ⊆ (insert i Kᶜ).erase a) :=
      mem_filter.mpr ⟨(end_data h).2.1,end_sub ht hi h⟩
    have h₂ : (T'.erase i)ᶜ ∈ (level F (k-1)).filter (· ⊆ (insert i Kᶜ).erase a) :=
      mem_filter.mpr ⟨(end_data h').2.1,end_sub ht' hi h'⟩
    rw [hw,mem_singleton] at h₁ h₂
    exact h₁.trans h₂.symm
  exact (insert_erase (ht hi)).symm.trans
    ((congrArg (insert i) (compl_injective hz)).trans (insert_erase (ht' hi)))

theorem end_virtual (hn : Fintype.card α = 2*k) (hK : K ∈ virtualLayer F k)
    (ht : K ⊆ T) (hi : i ∈ K) (h : a ∈ ends F k M K T i) :
    (insert i Kᶜ).erase a ∈ virtualLayer F k := by
  have hx : i ∉ Kᶜ := by simpa using hi
  refine mem_virtualLayer.mpr ⟨?_,_,(mem_filter.mp (end_data h).2.1).1,end_sub ht hi h⟩
  rw [card_erase_of_mem (end_data h).2.2.2.1,card_insert_of_notMem hx,card_compl,
    (mem_virtualLayer.mp hK).1,hn]
  omega


theorem ends_two (hK : K ∈ virtualLayer F k) (hT : T ∈ tops F k K) (i : α) :
    (ends F k M K T i).card ≤ 2 := by
  obtain ⟨hl,ht⟩ := mem_filter.mp hT
  have hs : ends F k M K T i ⊆ T \ K := fun _ h => (end_data h).2.2.1
  exact (card_le_card hs).trans_eq (by rw [card_sdiff_of_subset ht,(mem_filter.mp hl).2,
    (mem_virtualLayer.mp hK).1,Nat.add_sub_cancel_left])

/-- The selected-Z part of the charge before division by d(T). -/
def selectedRaw (F : Finset (Finset α)) (k : ℕ) (M : Finset α → Finset α)
    (K T : Finset α) : ℚ :=
  ∑ i ∈ K with insert i Kᶜ ∈ F, ((ends F k M K T i).card : ℚ)

theorem selectedRaw_two (hK : K ∈ virtualLayer F k) (hT : T ∈ tops F k K)
    (hm : ((M T).card : ℚ) ≤ shadowCount (virtualLayer F k) T) :
    selectedRaw F k M K T ≤ 2 * shadowCount (virtualLayer F k) T := by
  let P := K.filter fun i => insert i Kᶜ ∈ F
  have he : selectedRaw F k M K T =
      ∑ i ∈ P ∩ M T, ((ends F k M K T i).card : ℚ) := by
    symm
    refine sum_subset inter_subset_left ?_
    intro i hi hn
    have hh : i ∉ M T := fun h => hn (mem_inter.mpr ⟨hi,h⟩)
    simp [ends,hh]
  rw [he]
  have hu := sum_le_card_nsmul (P ∩ M T) (fun i => ((ends F k M K T i).card : ℚ))
    2 (fun i _ => by exact_mod_cast ends_two (M := M) hK hT i)
  rw [nsmul_eq_mul] at hu
  have hh : ((P ∩ M T).card : ℚ) ≤ (M T).card := Nat.cast_le.mpr (card_le_card inter_subset_right)
  linarith

theorem ends_raw_row (hk : 200 ≤ k) (hn : Fintype.card α = 2*k)
    (hf : Filled F) (ht : Temperate F)
    (hK : K ∈ virtualLayer F k) (hi : i ∈ K) (hz : insert i Kᶜ ∈ F) :
    ∑ T ∈ tops F k K, ((ends F k M K T i).card : ℚ) ≤ 67/100*(k:ℚ) := by
  let Z := insert i Kᶜ
  let D := virtualLayer F k
  let L := level F (k-1)
  let R := Z.filter fun a => Z.erase a ∈ D
  have hzcard : Z.card = k+1 := by
    unfold Z
    rw [card_insert_of_notMem (by simpa using hi),card_compl,hn,(mem_virtualLayer.mp hK).1]
    omega
  have hz' : Z ∈ level F (k+1) := mem_filter.mpr ⟨hz,hzcard⟩
  have hb := face_budget (k := k) (by omega) (virtual_sub F k) ht hz'
    (fun _ hd hs => middle_inside hf hz hd hs)
  apply endpoint_bound (U := tops F k K) (fun T => ends F k M K T i)
    (R := R) (D.filter (· ⊆ Z)).card (L.filter (· ⊆ Z)).card k _ _ _ _ _ _ hk
  · intro T hT a ha
    exact mem_filter.mpr ⟨(end_data ha).2.2.2.1,end_virtual hn hK (mem_filter.mp hT).2 hi ha⟩
  · intro T hT T' hT' a ha ha'
    exact end_unique (mem_filter.mp hT).2 (mem_filter.mp hT').2 hi ha ha'
  · intro T hT
    exact ends_two hK hT i
  · apply card_le_card_of_injOn (fun T => (T.erase i)ᶜ)
    · intro T hT
      obtain ⟨ht,a,ha⟩ := mem_filter.mp hT
      exact mem_filter.mpr ⟨(end_data ha).2.1,low_sub (mem_filter.mp ht).2 i⟩
    · intro T hT T' hT' he
      change (T.erase i)ᶜ = (T'.erase i)ᶜ at he
      have ha := (mem_filter.mp (mem_filter.mp hT).1).2 hi
      have ha' := (mem_filter.mp (mem_filter.mp hT').1).2 hi
      exact (insert_erase ha).symm.trans
        ((congrArg (insert i) (compl_injective he)).trans (insert_erase ha'))
  · apply card_le_card_of_injOn (fun a => Z.erase a)
    · intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).2,erase_subset _ _⟩
    · intro a ha b hb he
      change Z.erase a = Z.erase b at he
      by_contra hne
      have hu : a ∈ Z.erase b := mem_erase.mpr ⟨hne,(mem_filter.mp ha).1⟩
      rw [← he] at hu
      exact notMem_erase _ _ hu
  · unfold shadowCount at hb
    exact_mod_cast hb

theorem ends_mirror_row (hn : Fintype.card α = 2*k)
    (hK : K ∈ virtualLayer F k) (hi : i ∈ K) :
    (∑ T ∈ tops F k K with shadowCount (virtualLayer F k) T ≤ 10^9,
      ((ends F k M K T i).card : ℚ)) ≤ (mirrorRow (virtualLayer F k) K i).card := by
  apply count_labels _ (fun T => ends F k M K T i)
  · intro T hT a ha
    obtain ⟨ht,hd⟩ := mem_filter.mp hT
    have hu := (mem_filter.mp ht).2
    obtain ⟨hat,hak⟩ := mem_sdiff.mp (end_data ha).2.2.1
    have he : (insert a (K.erase i))ᶜ = (insert i Kᶜ).erase a := by
      ext x
      simp only [mem_compl,mem_insert,mem_erase]
      tauto
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_compl.mpr hak,
      (shadow_mono (insert_subset hat hu)).trans hd⟩,
      by rw [he]; exact end_virtual hn hK hu hi ha⟩
  · intro T hT T' hT' a ha ha'
    exact end_unique (mem_filter.mp (mem_filter.mp hT).1).2
      (mem_filter.mp (mem_filter.mp hT').1).2 hi ha ha'

/-- The selected-face endpoint charges (before division by H) consume
less than half the residual gradient, uniformly over the missing-face
choices. -/
theorem selected_endpoints (hk : 10^18 ≤ k) (hn : Fintype.card α = 2*k)
    (hf : Filled F) (ht : Temperate F) (hi : Intersecting F)
    (hm : ∀ T ∈ level F (k+2), ((M T).card : ℚ) ≤ shadowCount (virtualLayer F k) T) :
    2 * ∑ K ∈ virtualLayer F k, ∑ T ∈ tops F k K,
      selectedRaw F k M K T / shadowCount (virtualLayer F k) T ≤
      94/100 * V k (virtualLayer F k) := by
  apply selected_cost hk hn (virtual_sub F k) (virtual_intersecting hi k)
    (U := tops F k) (cost := selectedRaw F k M)
  · exact fun _ hK _ hT => top_rows hf ht hK hT
  · exact fun _ _ _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  · exact fun _ hK _ hT => selectedRaw_two hK hT (hm _ (mem_filter.mp hT).1)
  · intro K hK
    unfold selectedRaw
    rw [sum_comm]
    have hb := sum_le_card_nsmul (K.filter fun i => insert i Kᶜ ∈ F)
      (fun i => ∑ T ∈ tops F k K, ((ends F k M K T i).card : ℚ))
      (67/100*(k:ℚ)) fun i hh =>
        ends_raw_row (by omega) hn hf ht hK (mem_filter.mp hh).1 (mem_filter.mp hh).2
    rw [nsmul_eq_mul] at hb
    have hs : ((K.filter fun i => insert i Kᶜ ∈ F).card : ℚ) ≤ k :=
      Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (mem_virtualLayer.mp hK).1)
    exact hb.trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by ring))
  · intro K hK
    unfold selectedRaw
    rw [sum_comm,mirrorCount_eq]
    refine le_trans (sum_le_sum (fun i hh =>
      ends_mirror_row (M := M) hn hK (mem_filter.mp hh).1)) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)

end PetrTemperateIntersecting.Gradient
