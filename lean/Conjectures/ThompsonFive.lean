import Conjectures.ThompsonDefects

/-! A five-cycle with a pair of opposite doublets. -/
namespace ThompsonCyclicMatrix
open Finset
variable {ι K : Type*} [Field K] [DecidableEq ι] {u v : ι → K}
  {s t : Finset ι}

lemma fourier_append (a : Layout s) (b : Layout t) (hd : Disjoint s t)
    (w : ι → K) (z : K) :
    (a.append b hd).fourier w z = a.fourier w z + z^#s * b.fourier w z := by
  rw [Layout.fourier, card_union_of_disjoint hd, sum_range_add, Layout.fourier,
    Layout.fourier, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp [Layout.append, mem_range.mp hi]
  · apply sum_congr rfl
    intro i _
    simp [Layout.append, pow_add, mul_left_comm]

omit [DecidableEq ι] in
lemma fourier_const (a : Layout s) {d : K} (hu : ∀ i ∈ s, u i = d) (z : K) :
    a.fourier u z = d * ∑ i ∈ range #s, z^i := by
  rw [Layout.fourier, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [hu _ (a.mem _ (mem_range.mp hi))]

lemma opposite (h2 : (2:K) ≠ 0) (a : Layout s) (b : Layout t) (hs : #s = 2) (ht : #t = 2)
    (hd : Disjoint s t) {i : ι} (hi : Disjoint (s ∪ t) {i}) (e : Layout {i})
    {d : K} (hd0 : d ≠ 0) (hu : ∀ x ∈ s, u x = d) (hu' : ∀ x ∈ t, u x = -d)
    (he : u i = d ∨ u i = -d) (z : K) (hz : z^5 = 1) :
    ((a.append b hd).append e hi).fourier u z ≠ 0 := by
  have he' : ∀ x ∈ ({i} : Finset ι), u x = u i := by simp
  rw [fourier_append, fourier_append, fourier_const a hu, fourier_const b hu',
      fourier_const e he', card_union_of_disjoint hd, hs, ht, card_singleton]
  simp only [show 2 + 2 = 4 from rfl, sum_range_succ, range_zero, sum_empty, zero_add,
    pow_zero, pow_one, mul_one]
  by_cases hn : z = 1
  · rw [hn]
    convert (show u i ≠ 0 by rcases he with h|h <;> simp [h,hd0]) using 1
    ring
  have hg : (1+z) + z^2*(1+z) + z^4 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hn)
    linear_combination hz
  have h1 : 1+z ≠ 0 := by
    intro h
    apply hn
    have e : z^2 = 1 := by linear_combination (z-1)*h
    rw [show (5:ℕ) = 2*2+1 from rfl, pow_succ, pow_mul, e, one_pow, one_mul] at hz
    exact hz
  have h0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  rcases he with h|h <;> rw [h]
  · apply ne_of_eq_of_ne _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2)
      hd0) (pow_ne_zero 2 h0)) h1)
    linear_combination d * hg
  · apply ne_of_eq_of_ne _ (mul_ne_zero (mul_ne_zero h2 hd0) h1)
    linear_combination -d * hg



variable [Fintype ι] [Nonempty ι]

def Signed (w : ι → K) : Prop := ∀ i, w i = 1 ∨ w i = -1

omit [DecidableEq ι] [Fintype ι] [Nonempty ι] in
lemma Signed.split {a : K} (hu : Signed u) (ha : a = 1 ∨ a = -1) (i : ι) :
    u i = a ∨ u i = -a := by
  rcases ha with rfl|rfl
  · exact hu i
  · simpa only [neg_neg] using (hu i).symm

lemma plentiful [DecidableEq K] (h2 : (2 : K) ≠ 0) (hn : (↑(Fintype.card ι) : K) = 2)
    (hu : Signed u) (hu0 : ∑ i, u i = 0) (h : ¬Good u v) {a : K} (ha : a = 1 ∨ a = -1) :
    3 ≤ #((univ : Finset ι).filter (fun i => u i = a)) := by
  let s := (univ : Finset ι).filter (fun i => u i = a)
  have he (i) (hi : u i ≠ -a) : i ∈ s := mem_filter.mpr ⟨mem_univ _, (hu.split ha i).resolve_right hi⟩
  obtain ⟨i,j,hij,hi,hj⟩ := notThin h (-a)
  have hc : 2 ≤ #s := by
    rw [← card_pair hij]
    exact card_le_card (insert_subset (he i hi) (singleton_subset_iff.mpr (he j hj)))
  change 3 ≤ #s
  by_contra ht
  have ht' : #s = 2 := by omega
  have hv : ∑ i, (u i + a) = ∑ _i ∈ s, (a+a) := by
    rw [← sum_filter_add_sum_filter_not univ (fun i => u i = a)]
    rw [sum_eq_zero (s := univ.filter (fun i => ¬u i = a)) (by
      intro i hi
      rw [(hu.split ha i).resolve_left (mem_filter.mp hi).2, neg_add_cancel]), add_zero]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  rw [sum_add_distrib, hu0, zero_add, sum_const, sum_const, card_univ, ht',
    nsmul_eq_mul, nsmul_eq_mul, hn, Nat.cast_ofNat] at hv
  have : a = 0 := by linear_combination -(mul_left_cancel₀ h2 hv)
  rcases ha with hh|hh <;> simp [hh] at this

def cell [DecidableEq K] (u v : ι → K) (a b : K) :=
  univ.filter (fun i => u i = a ∧ v i = b)

lemma neighbor [DecidableEq K] (h2 : (2 : K) ≠ 0) (hn : (↑(Fintype.card ι) : K) = 2)
    (hu : Signed u) (hv : Signed v) (hu0 : ∑ i, u i = 0) (h : ¬Good u v) {a b : K}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hs : ¬ 2 ≤ #(cell u v a b)) : 2 ≤ #(cell u v a (-b)) := by
  have sub : (univ : Finset ι).filter (fun i => u i = a) ⊆
      cell u v a b ∪ cell u v a (-b) := by
    intro i hi
    have hu := (mem_filter.mp hi).2
    rcases hv.split hb i with h|h <;> simp [cell, hu, h]
  have := (plentiful h2 hn hu hu0 h ha).trans ((card_le_card sub).trans (card_union_le _ _))
  omega

lemma doublets [DecidableEq K] (h2 : (2 : K) ≠ 0) (hn : (↑(Fintype.card ι) : K) = 2)
    (hu : Signed u) (hv : Signed v) (hu0 : ∑ i, u i = 0) (hv0 : ∑ i, v i = 0)
    (h : ¬Good u v) :
    ∃ b : K, (b = 1 ∨ b = -1) ∧ 2 ≤ #(cell u v 1 b) ∧ 2 ≤ #(cell u v (-1) (-b)) := by
  have swap (a b : K) : cell v u b a = cell u v a b := by ext; simp [cell, and_comm]
  by_cases hh : 2 ≤ #(cell u v 1 1) ∧ 2 ≤ #(cell u v (-1) (-1))
  · exact ⟨1, .inl rfl, hh⟩
  refine ⟨-1, .inr rfl, ?_⟩
  rw [neg_neg]
  by_cases hp : 2 ≤ #(cell u v 1 1)
  · have hn' := fun hh' => hh ⟨hp,hh'⟩
    constructor
    · simpa only [swap, neg_neg] using neighbor h2 hn hv hu hv0 (reversed h)
        (.inr rfl) (.inr rfl) (by rwa [swap])
    · simpa only [neg_neg] using neighbor h2 hn hu hv hu0 h (.inr rfl) (.inr rfl) hn'
  · refine ⟨neighbor h2 hn hu hv hu0 h (.inl rfl) (.inl rfl) hp, ?_⟩
    rw [← swap]
    exact neighbor h2 hn hv hu hv0 (reversed h) (.inl rfl) (.inl rfl) (by rwa [swap])

theorem signed_good (h2 : (2 : K) ≠ 0) (hn : (↑(Fintype.card ι) : K) = 2)
    (hn' : 5 ≤ Fintype.card ι) (hu : Signed u) (hv : Signed v) (hu0 : ∑ i, u i = 0)
    (hv0 : ∑ i, v i = 0) (ha : Works u (Fintype.card ι - 5)) : Good u v := by
  classical
  by_contra h
  obtain ⟨b,hb,hb1,hb2⟩ := doublets h2 hn hu hv hu0 hv0 h
  obtain ⟨s,hs,hs2⟩ := exists_subset_card_eq hb1
  obtain ⟨t,ht,ht2⟩ := exists_subset_card_eq hb2
  have ds (x) (hx : x ∈ s) := (mem_filter.mp (hs hx)).2
  have dt (x) (hx : x ∈ t) := (mem_filter.mp (ht hx)).2
  have hd : Disjoint s t := by
    refine disjoint_left.mpr fun x hx hy => h2 ?_
    have he := (ds x hx).1.symm.trans (dt x hy).1
    linear_combination he
  have hc : #(s ∪ t) = 4 := by rw [card_union_of_disjoint hd, hs2, ht2]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(s ∪ t)ᶜ by rw [card_compl]; omega)
  have he : Disjoint (s ∪ t) {i} := disjoint_singleton_right.mpr (mem_compl.mp hi)
  let S := (s ∪ t) ∪ {i}
  have hS : #S = 5 := by rw [show S = (s ∪ t) ∪ {i} from rfl, card_union_of_disjoint he, hc, card_singleton]
  let a := ((Layout.any s).append (Layout.any t) hd).append (Layout.any {i}) he
  have hu' : a.fourier u 1 ≠ 0 := opposite h2 _ _ hs2 ht2 hd _ _ one_ne_zero
    (fun x hx => (ds x hx).1) (fun x hx => (dt x hx).1) (hu i) _ (one_pow _)
  rw [Layout.at_one] at hu'
  have hb0 : b ≠ 0 := by rcases hb with hh|hh <;> simp [hh]
  have hv' : ∀ z : K, z^5 = 1 → a.fourier v z ≠ 0 :=
    opposite h2 _ _ hs2 ht2 hd _ _ hb0 (fun x hx => (ds x hx).2)
      (fun x hx => (dt x hx).2) (hv.split hb i)
  have hB := (nz_both (s := S) hu0).mpr hu'
  have hp : 0 < #Sᶜ := card_pos.mpr (nonempty_of_ne_empty (fun e => hB (by rw [e, sum_empty])))
  obtain ⟨c,hc'⟩ := ha Sᶜ (by rw [card_compl, hS]) hB
  apply h
  exact two (s := S) u v a c (by omega) hp hc' (fun z hz _ => hv' z (hS ▸ hz))
    (.inl (by rw [← Layout.at_one a]; exact hv' 1 (one_pow _)))

end ThompsonCyclicMatrix
