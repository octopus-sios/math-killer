import Conjectures.ThompsonDefects

/-! A short packet ensuring a deviation in both coordinates, without
sacrificing nonzero complementary sums. -/
namespace ThompsonCyclicMatrix
open Finset
variable {ι G : Type*} [DecidableEq ι] [Nonempty ι]

lemma compress [AddCommGroup G] [Fintype G] (w : ι → G) (s : Finset ι) :
    ∃ t ⊆ s, #t < Fintype.card G ∧ ∑ i ∈ t, w i = ∑ i ∈ s, w i := by
  classical
  let T := s.powerset.filter (fun t => ∑ i ∈ t, w i = ∑ i ∈ s, w i)
  obtain ⟨t,ht,hm⟩ := exists_min_image T card (show T.Nonempty from ⟨s, by simp [T]⟩)
  obtain ⟨hsub,he⟩ := mem_filter.mp ht
  have hts := mem_powerset.mp hsub
  refine ⟨t,hts,?_,he⟩
  let a := Layout.any t
  let P (i : Fin (#t+1)) := (range i.val).image a.atPos
  have hp (i : Fin (#t+1)) : P i ⊆ t :=
    (image_subset_image (f := a.atPos) (range_mono (Nat.le_of_lt_succ i.isLt))).trans
      a.image.subset
  have hc (i : Fin (#t+1)) : #(P i) = i.val := by
    unfold P
    rw [card_image_of_injOn, card_range]
    intro x hx y hy
    exact a.inj x ((mem_range.mp hx).trans_le (Nat.le_of_lt_succ i.isLt)) y
      ((mem_range.mp hy).trans_le (Nat.le_of_lt_succ i.isLt))
  let p (i) := ∑ x ∈ P i, w x
  have hh (i j) (hij : i < j) : p i ≠ p j := by
    intro e
    have hij' : P i ⊆ P j := image_subset_image (range_mono (show i.val ≤ j.val from hij.le))
    have hd : Disjoint (t \ P j) (P i) := disjoint_of_subset_right hij' sdiff_disjoint
    have h : (t \ P j) ∪ P i ∈ T := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ((union_subset sdiff_subset (hp i)).trans hts), ?_⟩
      rw [sum_union hd, show (∑ x ∈ P i, w x) = ∑ x ∈ P j, w x from e, sum_sdiff (hp j), he]
    have hle := hm _ h
    rw [card_union_of_disjoint hd, card_sdiff_of_subset (hp j), hc, hc] at hle
    omega
  have hi : Function.Injective p := by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (hh i j h e)
    · exact h
    · exact False.elim (hh j i h e.symm)
  simpa using Fintype.card_le_of_injective p hi

variable {F : Type*} [Field F] [Fintype ι]

omit [Nonempty ι] in
private lemma reserve (u v : ι → F) (hu : ∃ i j, i ≠ j ∧ u i ≠ 0 ∧ u j ≠ 0)
    (hv : ∃ i j, i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0) :
    ∃ e : Finset ι, #e ≤ 2 ∧ (∃ i ∈ e, u i ≠ 0) ∧ (∃ j ∈ e, v j ≠ 0) ∧
      (∃ i ∈ eᶜ, u i ≠ 0) ∧ (∃ j ∈ eᶜ, v j ≠ 0) := by
  obtain ⟨i,j,hij,hi,hj⟩ := hu
  obtain ⟨k,l,hkl,hk,hl⟩ := hv
  by_cases h : ∃ x, u x ≠ 0 ∧ v x ≠ 0
  · obtain ⟨x,hx,hx'⟩ := h
    refine ⟨{x}, by simp, ⟨x, by simp, hx⟩, ⟨x, by simp, hx'⟩, ?_, ?_⟩
    · by_cases e : i = x
      · exact ⟨j, by simp [← e, Ne.symm hij], hj⟩
      · exact ⟨i, by simp [e], hi⟩
    · by_cases e : k = x
      · exact ⟨l, by simp [← e, Ne.symm hkl], hl⟩
      · exact ⟨k, by simp [e], hk⟩
  have neq (a b) (ha : u a ≠ 0) (hb : v b ≠ 0) : a ≠ b :=
    fun e => h ⟨a,ha,e.symm ▸ hb⟩
  exact ⟨{i,k}, (card_pair (neq _ _ hi hk)).le, ⟨i, by simp, hi⟩, ⟨k, by simp, hk⟩,
    ⟨j, by simp [Ne.symm hij, neq _ _ hj hk], hj⟩,
    ⟨l, by simp [Ne.symm hkl, Ne.symm (neq _ _ hi hl)], hl⟩⟩

omit [Nonempty ι] [Fintype ι] in
private lemma leave (u v : ι → F) (s : Finset ι)
    (hu : ∃ i ∈ s, u i ≠ 0) (hv : ∃ j ∈ s, v j ≠ 0) :
    ∃ t ⊆ s, (∑ i ∈ t, u i) ≠ 0 ∧ (∑ i ∈ t, v i) ≠ 0 := by
  obtain ⟨i,hi,hu⟩ := hu
  obtain ⟨j,hj,hv⟩ := hv
  by_cases h : v i = 0
  · by_cases h' : u j = 0
    · have he : i ≠ j := by rintro rfl; contradiction
      exact ⟨{i,j}, insert_subset hi (singleton_subset_iff.mpr hj),
        by rwa [sum_pair he,h',add_zero], by rwa [sum_pair he,h,zero_add]⟩
    · exact ⟨{j}, singleton_subset_iff.mpr hj, by simpa, by simpa⟩
  · exact ⟨{i}, singleton_subset_iff.mpr hi, by simpa, by simpa⟩

theorem packet [Fintype F] (u v : ι → F) (hu : ∃ i j, i ≠ j ∧ u i ≠ 0 ∧ u j ≠ 0)
    (hv : ∃ i j, i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0) :
    ∃ e : Finset ι, #e ≤ Fintype.card F ^ 2 + 1 ∧
      (∃ i ∈ e, u i ≠ 0) ∧ (∃ j ∈ e, v j ≠ 0) ∧
      (∑ i ∈ eᶜ, u i) ≠ 0 ∧ (∑ j ∈ eᶜ, v j) ≠ 0 := by
  obtain ⟨e,he,hei,hej,hu',hv'⟩ := reserve u v hu hv
  obtain ⟨t,ht,htu,htv⟩ := leave u v _ hu' hv'
  obtain ⟨r,hr,hc,hs⟩ := compress (fun x => (u x,v x)) (eᶜ \ t)
  rw [Fintype.card_prod, ← sq] at hc
  have hd : Disjoint e r := disjoint_left.mpr fun x hx hx' =>
    mem_compl.mp (mem_sdiff.mp (hr hx')).1 hx
  obtain ⟨i,hi,hi'⟩ := hei
  obtain ⟨j,hj,hj'⟩ := hej
  refine ⟨e ∪ r, by rw [card_union_of_disjoint hd]; omega,
    ⟨i, mem_union_left _ hi, hi'⟩, ⟨j, mem_union_left _ hj, hj'⟩, ?_⟩
  have aux (w : ι → F) (hw : ∑ i ∈ r, w i = ∑ i ∈ eᶜ \ t, w i) :
      ∑ i ∈ (e ∪ r)ᶜ, w i = ∑ i ∈ t, w i := by
    have h := sum_add_sum_compl (e ∪ r) w
    rw [sum_union hd, hw, ← sum_add_sum_compl e] at h
    exact add_left_cancel ((add_assoc _ _ _).symm.trans h) |>
      fun h' => add_left_cancel (h'.trans (sum_sdiff ht).symm)
  have prod (x : Finset ι) : (∑ i ∈ x, (u i,v i)) = (∑ i ∈ x, u i, ∑ i ∈ x, v i) := by
    induction x using Finset.induction_on with
    | empty => simp; rfl
    | @insert a x ha ih => rw [sum_insert ha, sum_insert ha, sum_insert ha, ih]; rfl
  rw [prod, prod, Prod.mk.injEq] at hs
  rw [aux u hs.1, aux v hs.2]
  exact ⟨htu,htv⟩

end ThompsonCyclicMatrix
