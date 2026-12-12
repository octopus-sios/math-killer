import Conjectures.PetrTemperateIntersecting

/-! Witness and endpoint counts for the Petr–Turek problem. -/

namespace PetrTemperateIntersecting

open Finset

variable {α : Type*} [DecidableEq α]

/-- Points outside S giving another low in the one-point extension. -/
def witnessPts [Fintype α] (L : Finset (Finset α)) (S : Finset α) :=
  (Sᶜ).filter fun a => 2 ≤ (L.filter (· ⊆ insert a S)).card

/-- At most two tokens per low. -/
def witnessWeight [Fintype α] (L : Finset (Finset α)) (S : Finset α) :=
  min 2 (witnessPts L S).card

/-- Degree-one endpoints of the edge corresponding to S in the low graph on Y. -/
def singleEnds (L : Finset (Finset α)) (S Y : Finset α) :=
  (Y \ S).filter fun a => (L.filter (· ⊆ Y.erase a)).card = 1

variable [Fintype α] {F L : Finset (Finset α)} {k : ℕ} {S Y : Finset α}

private theorem nonwitness_count (hS : S ∈ L) {a : α} (ha : a ∉ S)
    (hw : a ∉ witnessPts L S) :
    (L.filter (· ⊆ insert a S)).card = 1 := by
  have hp := card_pos.mpr (show (L.filter (· ⊆ insert a S)).Nonempty from
    ⟨S, mem_filter.mpr ⟨hS, subset_insert _ _⟩⟩)
  have hn : ¬2 ≤ (L.filter (· ⊆ insert a S)).card :=
    fun h => hw (mem_filter.mpr ⟨mem_compl.mpr ha, h⟩)
  omega

omit [Fintype α] in
private theorem erase_left_pair {a b : α} (ha : a ∉ S) (hne : a ≠ b) :
    (insert a (insert b S)).erase a = insert b S := by
  exact erase_insert (by simp [ha, hne])

theorem singleEnds_bound (hk : 100 ≤ k) (hS : S ∈ level F (k-1))
    (hSY : S ⊆ Y) (hy : Y.card = k+1) :
    2 - witnessWeight (level F (k-1)) S ≤ (singleEnds (level F (k-1)) S Y).card := by
  have hs : S.card = k-1 := (mem_filter.mp hS).2
  obtain ⟨a, b, hab, h⟩ := card_eq_two.mp
    (show (Y \ S).card = 2 by rw [card_sdiff_of_subset hSY]; omega)
  have ha := mem_sdiff.mp (show a ∈ Y \ S by simp [h])
  have hb := mem_sdiff.mp (show b ∈ Y \ S by simp [h])
  have he : Y = insert a (insert b S) := by
    rw [← sdiff_union_of_subset hSY, h]
    simp
  let L := level F (k-1)
  have h₁ : b ∉ witnessPts L S → a ∈ singleEnds L S Y := by
    intro hn
    refine mem_filter.mpr ⟨mem_sdiff.mpr ha, ?_⟩
    rw [he, erase_left_pair ha.2 hab]
    exact nonwitness_count hS hb.2 hn
  have h₂ : a ∉ witnessPts L S → b ∈ singleEnds L S Y := by
    intro hn
    refine mem_filter.mpr ⟨mem_sdiff.mpr hb, ?_⟩
    rw [he, insert_comm, erase_left_pair hb.2 hab.symm]
    exact nonwitness_count hS ha.2 hn
  have two {A : Finset α} (h : a ∈ A) (h' : b ∈ A) : 2 ≤ A.card := by
    by_contra hn
    exact hab (card_le_one.mp (show A.card ≤ 1 by omega) _ h _ h')
  have pos {A : Finset α} {x : α} (hx : x ∈ A) : 0 < A.card :=
    card_pos.mpr ⟨x,hx⟩
  change 2 - min 2 (witnessPts L S).card ≤ (singleEnds L S Y).card
  by_cases aw : a ∈ witnessPts L S
  · by_cases bw : b ∈ witnessPts L S
    · have := two aw bw
      omega
    · have h₃ := pos aw
      have h₄ := pos (h₁ bw)
      omega
  · by_cases bw : b ∈ witnessPts L S
    · have h₃ := pos bw
      have h₄ := pos (h₂ aw)
      omega
    · have := two (h₁ bw) (h₂ aw)
      omega

private def manyAbove (L : Finset (Finset α)) (k : ℕ) (S : Finset α) :=
  (univ.powersetCard (k+1)).filter fun Y => S ⊆ Y ∧ 2 ≤ (L.filter (· ⊆ Y)).card

private def mixedAbove (L : Finset (Finset α)) (k : ℕ) (S : Finset α) :=
  (manyAbove L k S).filter fun Y => (singleEnds L S Y).Nonempty

/-- Add one point of A and one outside A. If A is the full witness set,
there is also a degree-one endpoint. -/
private theorem rectangle (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hS : S ∈ L) (hs : S.card = k-1) {A : Finset α} (ha : A ⊆ witnessPts L S)
    (Q : Finset (Finset α)) (hq : ∀ Y ∈ manyAbove L k S,
      (A = witnessPts L S → (singleEnds L S Y).Nonempty) → Y ∈ Q) :
    A.card * (k+1-A.card) ≤ Q.card := by
  have hc : (Sᶜ).card = k+1 := by rw [card_compl, hs, hn]; omega
  have ha' : A ⊆ Sᶜ := ha.trans (filter_subset _ _)
  let P := A ×ˢ (Sᶜ \ A)
  have size : P.card = A.card * (k+1-A.card) := by
    unfold P
    rw [card_product, card_sdiff_of_subset ha', hc]
  rw [← size]
  apply card_le_card_of_injOn (fun p : α × α => insert p.1 (insert p.2 S))
  · rintro ⟨a,b⟩ hp
    obtain ⟨haA, hb⟩ := mem_product.mp hp
    obtain ⟨hbc, hbA⟩ := mem_sdiff.mp hb
    have han := mem_compl.mp (ha' haA)
    have hbn := mem_compl.mp hbc
    have hab : a ≠ b := fun he => hbA (he ▸ haA)
    change insert a (insert b S) ∈ Q
    apply hq
    · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        (subset_insert _ _).trans (subset_insert _ _), ?_⟩
      · rw [card_insert_of_notMem (by simp [han, hab]), card_insert_of_notMem hbn, hs]
        omega
      · have hle : insert a S ⊆ insert a (insert b S) :=
          insert_subset_insert a (subset_insert _ _)
        exact (mem_filter.mp (ha haA)).2.trans (card_le_card (by
          intro D hD
          obtain ⟨hl, hd⟩ := mem_filter.mp hD
          exact mem_filter.mpr ⟨hl, hd.trans hle⟩))
    · intro he
      refine ⟨a, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_self _ _, han⟩, ?_⟩⟩
      rw [erase_left_pair han hab]
      exact nonwitness_count hS hbn (he ▸ hbA)
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq' he
    obtain ⟨haA,hb⟩ := mem_product.mp hp
    obtain ⟨hcA,hd⟩ := mem_product.mp hq'
    obtain ⟨hbc,hbA⟩ := mem_sdiff.mp hb
    obtain ⟨hdc,hdA⟩ := mem_sdiff.mp hd
    change insert a (insert b S) = insert c (insert d S) at he
    have haS := mem_compl.mp (ha' haA)
    have hbS := mem_compl.mp hbc
    have had : a ≠ d := fun h => hdA (h ▸ haA)
    have hbc' : b ≠ c := fun h => hbA (h.symm ▸ hcA)
    have h₁ : a ∈ insert c (insert d S) := he ▸ mem_insert_self _ _
    have h₂ : b ∈ insert c (insert d S) := by rw [← he]; simp
    simp [haS,had] at h₁
    simp [hbS,hbc'] at h₂
    exact Prod.ext h₁ h₂

omit [Fintype α] [DecidableEq α] in
private theorem choose_size {U : Finset α} {n : ℕ} (h : n ≤ U.card) :
    ∃ B ⊆ U, B.card = n := by
  have hp : 0 < (U.powersetCard n).card := by
    rw [card_powersetCard]
    exact Nat.choose_pos h
  obtain ⟨B,hB⟩ := card_pos.mp hp
  exact ⟨B,mem_powersetCard.mp hB⟩

/-- The selected faces above S in which S is the unique low. -/
def singleFaces (F : Finset (Finset α)) (k : ℕ) (S : Finset α) :=
  (level F (k+1)).filter fun Y =>
    S ⊆ Y ∧ ((level F (k-1)).filter (· ⊆ Y)).card = 1

/-- Two distinct witnesses cover at least 2(k-1) faces; one covers at least k-1. -/
theorem witnessWeight_faces (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hS : S ∈ level F (k-1)) :
    (k-1) * witnessWeight (level F (k-1)) S ≤
      (k+1).choose 2 - (singleFaces F k S).card := by
  let L := level F (k-1)
  have hs : S.card = k-1 := (mem_filter.mp hS).2
  obtain ⟨A, ha, hc⟩ := choose_size
    (show witnessWeight L S ≤ (witnessPts L S).card from min_le_right _ _)
  have h₁ := rectangle hk hn (show S ∈ L from hS) hs ha (manyAbove L k S)
    (fun _ h _ => h)
  have h₂ : (k-1)*witnessWeight L S ≤ (manyAbove L k S).card := by
    have hu : A.card ≤ 2 := hc.trans_le (min_le_left _ _)
    rw [← hc, mul_comm]
    exact (Nat.mul_le_mul_left A.card (show k-1 ≤ k+1-A.card by omega)).trans h₁
  let U := (univ.powersetCard (k+1)).filter fun Y : Finset α => S ⊆ Y
  have hu : U.card = (k+1).choose 2 := by
    unfold U
    rw [above_count (subset_univ S) (by omega : S.card ≤ k+1), card_univ, hn, hs,
      show 2*k-(k-1) = k+1 by omega, show k+1-(k-1) = 2 by omega]
  have sub : manyAbove L k S ∪ singleFaces F k S ⊆ U := by
    intro Y hY
    rcases mem_union.mp hY with h|h
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    · obtain ⟨hm,hsub,hc'⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hm).2⟩,hsub⟩
  have dis : Disjoint (manyAbove L k S) (singleFaces F k S) := by
    apply disjoint_left.mpr
    intro Y hy hz
    exact (show ¬ 2 ≤ (1 : ℕ) by decide) ((mem_filter.mp hy).2.2.trans_eq
      (mem_filter.mp hz).2.2)
  have hc' := card_le_card sub
  rw [card_union_of_disjoint dis,hu] at hc'
  change (k-1)*witnessWeight L S ≤ _
  omega

private theorem witnessWeight_row (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hS : S ∈ L) (hs : S.card = k-1) :
    k^2 * witnessWeight L S ≤
      8 * (manyAbove L k S).card + 4*k * (mixedAbove L k S).card := by
  have hw : witnessWeight L S ≤ 2 := min_le_left _ _
  have top := Nat.mul_le_mul_left (k^2) hw
  let A := witnessPts L S
  by_cases hh : k/2 ≤ A.card
  · obtain ⟨B,hb,hc⟩ := choose_size hh
    have h := rectangle hk hn hS hs hb (manyAbove L k S) (fun _ h _ => h)
    rw [hc] at h
    have lower : k^2 ≤ 4*((k/2)*(k+1-k/2)) := by
      rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with he|he
      · rw [show k+1-k/2 = k/2+1 by omega]
        nlinarith [congrArg (fun x : ℕ => x^2) he]
      · rw [show k+1-k/2 = k/2+2 by omega]
        nlinarith [congrArg (fun x : ℕ => x^2) he]
    omega
  · by_cases hz : A.card = 0
    · have h : witnessWeight L S = 0 := by change min 2 A.card = 0; simp [hz]
      simp [h]
    · have h := rectangle hk hn hS hs (Subset.refl A) (mixedAbove L k S)
        (fun _ hm h' => mem_filter.mpr ⟨hm,h' rfl⟩)
      have h' := (Nat.mul_le_mul_right (k+1-A.card) (show 1 ≤ A.card by omega)).trans h
      rw [one_mul] at h'
      have hl : k ≤ 2 * (mixedAbove L k S).card := by omega
      nlinarith [Nat.mul_le_mul_left k hl]

private def priceW (L : Finset (Finset α)) (k : ℕ) (S Y : Finset α) : ℕ :=
  (if S ⊆ Y ∧ 2 ≤ (L.filter (· ⊆ Y)).card then 8 else 0) +
  (if (S ⊆ Y ∧ 2 ≤ (L.filter (· ⊆ Y)).card) ∧ (singleEnds L S Y).Nonempty
    then 4*k else 0)

private theorem row_total (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hS : S ∈ L) (hs : S.card = k-1) :
    k^2*witnessWeight L S ≤ ∑ Y ∈ univ.powersetCard (k+1), priceW L k S Y := by
  apply (witnessWeight_row hk hn hS hs).trans
  unfold mixedAbove manyAbove priceW
  rw [filter_filter, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul]
  exact le_of_eq (by ring)

omit [Fintype α] in
private theorem mixed_at_most (L : Finset (Finset α)) (Y : Finset α) :
    ((L.filter (· ⊆ Y)).filter fun S => (singleEnds L S Y).Nonempty).card ≤ Y.card := by
  let Q := (L.filter (· ⊆ Y)).filter fun S => (singleEnds L S Y).Nonempty
  have he (S : Finset α) (h : S ∈ Q) : ∃ v ∈ Y, L.filter (· ⊆ Y.erase v) = {S} := by
    obtain ⟨hl, v, hv⟩ := mem_filter.mp h
    obtain ⟨hv', hc⟩ := mem_filter.mp hv
    obtain ⟨hvy, hvs⟩ := mem_sdiff.mp hv'
    refine ⟨v,hvy,?_⟩
    have hs : S ∈ L.filter (· ⊆ Y.erase v) := by
      obtain ⟨hs, hsub⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨hs, fun x hx => mem_erase.mpr ⟨by rintro rfl; contradiction,hsub hx⟩⟩
    obtain ⟨T, ht⟩ := card_eq_one.mp hc
    rw [ht] at hs ⊢
    rw [mem_singleton.mp hs]
  have sub : Q.image (fun S => ({S} : Finset (Finset α))) ⊆
      Y.image (fun v => L.filter (· ⊆ Y.erase v)) := by
    intro A h
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    obtain ⟨v,hv,heq⟩ := he S hS
    exact mem_image.mpr ⟨v,hv,heq⟩
  have hc := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ (by intro S T h; exact singleton_inj.mp h)] at hc
  exact hc

private theorem col_total (hk : 100 ≤ k) (hi : Intersecting F) (hy : Y.card = k+1) :
    (∑ S ∈ level F (k-1), priceW (level F (k-1)) k S Y) ≤
      (if Y ∉ level (paired F) (k+1) then 10*k^2 else 0) +
      (if Y ∈ level F (k+1) ∧ 2 ≤ ((level F (k-1)).filter (· ⊆ Y)).card then
        6*k*((level F (k-1)).filter (· ⊆ Y)).card else 0) := by
  let L := level F (k-1)
  let A := L.filter (· ⊆ Y)
  let B := A.filter fun S => (singleEnds L S Y).Nonempty
  have hc : B.card ≤ A.card := card_le_card (filter_subset _ _)
  by_cases hm : 2 ≤ A.card
  · have price : (∑ S ∈ L, priceW L k S Y) = A.card * 8 + B.card * (4*k) := by
      change 2 ≤ (L.filter (· ⊆ Y)).card at hm
      simp only [priceW, hm, and_true]
      unfold B A
      rw [filter_filter, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
        smul_eq_mul, smul_eq_mul]
    rw [price]
    by_cases h : Y ∈ level (paired F) (k+1)
    · have hY : Y ∈ level F (k+1) := by
        apply mem_filter.mpr
        refine ⟨?_, hy⟩
        rcases mem_paired.mp (mem_filter.mp h).1 with h|h
        · exact h
        · obtain ⟨S,hS⟩ := card_pos.mp (show 0 < A.card by omega)
          obtain ⟨hl,hs⟩ := mem_filter.mp hS
          exact False.elim (hi S (mem_filter.mp hl).1 _ h
            (disjoint_left.mpr fun x hx hx' => mem_compl.mp hx' (hs hx)))
      rw [ite_eq_right (not_not.mpr h), zero_add, ite_eq_left (And.intro hY hm)]
      change _ ≤ 6*k*A.card
      nlinarith [Nat.mul_le_mul_right (4*k) hc, Nat.mul_le_mul_right A.card hk]
    · rw [ite_eq_left h]
      have hB : B.card ≤ k+1 := (mixed_at_most L Y).trans_eq hy
      have hA : A.card ≤ (k+1).choose 2 := by
        have sub : A ⊆ Y.powersetCard (k-1) := by
          intro S hs
          obtain ⟨hl,hsub⟩ := mem_filter.mp hs
          exact mem_powersetCard.mpr ⟨hsub,(mem_filter.mp hl).2⟩
        have hle := card_le_card sub
        rw [card_powersetCard, hy, Nat.choose_symm_of_eq_add (show k+1 = (k-1)+2 by omega)] at hle
        exact hle
      have hA' : 2*A.card ≤ (k+1)*k := by
        rw [Nat.choose_two_right] at hA
        simp at hA
        omega
      refine le_trans ?_ (Nat.le_add_right _ _)
      nlinarith [Nat.mul_le_mul_right (4*k) hB]
  · change ¬2 ≤ ((level F (k-1)).filter (· ⊆ Y)).card at hm
    simp [priceW,hm]

private theorem witnessWeight_nat (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) :
    k^2*(∑ S ∈ level F (k-1), witnessWeight (level F (k-1)) S) ≤
      10*k^2*((2*k).choose (k+1) - (level (paired F) (k+1)).card) +
      6*k*(∑ Y ∈ (level F (k+1)).filter
        (fun Y => 2 ≤ ((level F (k-1)).filter (· ⊆ Y)).card),
        ((level F (k-1)).filter (· ⊆ Y)).card) := by
  let U := (univ : Finset α).powersetCard (k+1)
  have incl (G : Finset (Finset α)) : level G (k+1) ⊆ U :=
    level_sub (fun D _ => subset_univ D) _
  have free : (U.filter fun Y => Y ∉ level (paired F) (k+1)) =
      U \ level (paired F) (k+1) := by ext; simp
  have sel : U.filter (· ∈ level F (k+1)) = level F (k+1) := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr (incl F)]
  rw [mul_sum]
  refine le_trans (sum_le_sum (s := level F (k-1))
    (fun S h => row_total hk hn h (mem_filter.mp h).2)) ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum (s := U)
    (fun Y hy => col_total hk hi (mem_powersetCard.mp hy).2)) ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, smul_eq_mul,
    free, card_sdiff_of_subset (incl _), ← filter_filter, sel, ← mul_sum]
  have h : U.card = (2*k).choose (k+1) := by unfold U; rw [card_powersetCard,card_univ,hn]
  rw [h, mul_comm _ (10*k^2)]

/-- Unconditional upper bound on the clipped witness sum. -/
theorem witnessWeight_total (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) :
    (∑ S ∈ level F (k-1), (witnessWeight (level F (k-1)) S : ℚ)) ≤
      10*(N k (k+1) - (level (paired F) (k+1)).card) +
      6*(∑ Y ∈ (level F (k+1)).filter (fun Y => 2 ≤ shadowCount (level F (k-1)) Y),
        shadowCount (level F (k-1)) Y) / k := by
  have hn' := witnessWeight_nat hk hn hi
  have hb : (level (paired F) (k+1)).card ≤ (2*k).choose (k+1) := by
    have s : level (paired F) (k+1) ⊆ (univ : Finset α).powersetCard (k+1) := by
      intro Y hy
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hy).2⟩
    have hc := card_le_card s
    rw [card_powersetCard,card_univ,hn] at hc
    exact hc
  have h := (Nat.cast_le (α := ℚ)).mpr hn'
  push_cast [Nat.cast_sub hb] at h
  have hf : (level F (k+1)).filter (fun Y => 2 ≤ shadowCount (level F (k-1)) Y) =
      (level F (k+1)).filter (fun Y => 2 ≤ ((level F (k-1)).filter (· ⊆ Y)).card) := by
    ext Y
    simp only [mem_filter]
    unfold shadowCount
    norm_cast
  rw [hf]
  unfold N shadowCount
  have hp : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  have cancel (x : ℚ) : (k : ℚ)^2*(6*x/k) = 6*k*x := by
    field_simp
  rw [mul_add, cancel]
  linarith only [h]

end PetrTemperateIntersecting
