import Conjectures.YiboGaoWeylConvexBalance.Components

/-!
# Connected equality for two-sided alternating path heaps

For a path with ordinary ends, both end columns have height one.
After the three-column obstruction there are only a handful of wall
traces. Test just the gap inequalities, not the existence of an
equality point. This lets the result be applied componentwise.
-/

namespace YiboGaoWeylConvexBalance.Path

open Ideals Strip Walls Finset

private def plainCheck (q : ℕ) (s : List Layer) : Bool :=
  let S := wallsOf s
  decide (S.hi q = S.lo q + 1) &&
    (List.range (q+1)).all fun t => (List.range (q+1)).all fun k =>
      decide (Outside (S.front q Cap.plain.weight) (S.cut q Cap.plain.weight t k))

private theorem end_test :
    (List.range 4).all (fun q => (traces q).all (fun s => !plainCheck q s || q == 2)) := by
  decide +kernel

lemma end_rigid {S : Walls} {q : ℕ} (v : S.Valid q) (hq : q ≤ 3)
    (hs : S.Gap q Cap.plain.weight) (he : S.hi q = S.lo q + 1) : q = 2 := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp end_test q
    (List.mem_range.mpr (by omega))) _ (trace_mem v (le_refl _))
  have eq (t : ℕ) (ht : t ≤ q) := read_trace v ht
  have yes : plainCheck q (S.trace q) := by
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,List.all_eq_true.mpr ?_⟩
    · rw [(eq q le_rfl).1,(eq q le_rfl).2,he]
    intro t ht
    have le : t ≤ q := Nat.le_of_lt_succ (List.mem_range.mp ht)
    refine List.all_eq_true.mpr fun k _ => decide_eq_true ?_
    simpa only [cut,front_ext eq le_rfl,front_ext eq le,suffix_ext eq le] using
      hs t le k
  simpa [yes] using check

variable {X : Type} [LinearOrder X] {E : Edges X} {L : X → ℕ}

structure LinearHeap (E : Edges X) (L : X → ℕ) : Prop where
  deps : ∀ x y, E x y = true ↔ x < y ∧ L x ≤ L y + 1 ∧ L y ≤ L x + 1
  both : ∀ x y, x < y → L x = L y →
    (∃ z, x < z ∧ z < y ∧ L z + 1 = L x) ∧ (∃ z, x < z ∧ z < y ∧ L z = L x + 1)

namespace LinearHeap

variable [Fintype X] {q : ℕ} (h : LinearHeap E L)
include h

lemma as_strip (bounds : ∀ x, 0 < L x ∧ L x ≤ q)
    (full : ∀ t, 0 < t → t ≤ q → (col L t).Nonempty) : Strip E L q where
  full := full
  limits := bounds
  deps := h.deps
  left t _ := by
    intro x hx y hy lt
    rw [mem_col] at hx hy
    obtain ⟨z,xz,zy,hz⟩ := (h.both x y lt (hx.trans hy.symm)).2
    exact ⟨z,mem_col.mpr (by omega),xz,zy⟩
  right t _ := by
    intro x hx y hy lt
    rw [mem_col] at hx hy
    obtain ⟨z,xz,zy,hz⟩ := (h.both x y lt (hx.trans hy.symm)).1
    exact ⟨z,mem_col.mpr (by omega),xz,zy⟩

lemma end_card (bounds : ∀ x, 0 < L x ∧ L x ≤ q)
    {t : ℕ} (endpt : t = 1 ∨ t = q) : (col L t).card ≤ 1 := by
  have aux (x y : X) (hx : x ∈ col L t) (hy : y ∈ col L t) : ¬ x < y := by
    intro lt
    rw [mem_col] at hx hy
    obtain ⟨⟨a,_,_,ha⟩,⟨b,_,_,hb⟩⟩ := h.both x y lt (hx.trans hy.symm)
    have := bounds a
    have := bounds b
    omega
  exact card_le_one.mpr fun x hx y hy => le_antisymm (le_of_not_gt (aux y x hy hx))
    (le_of_not_gt (aux x y hx hy))

lemma connected (bounds : ∀ x, 0 < L x ∧ L x ≤ q)
    (full : ∀ t, 0 < t → t ≤ q → (col L t).Nonempty)
    (sparse : Sparse E) [Nonempty X] : SameHeap p₂ E := by
  have strip := h.as_strip bounds full
  obtain ⟨x⟩ := ‹Nonempty X›
  have pos : 0 < q := (bounds x).1.trans_le (bounds x).2
  have endeq : (walls L).hi q = (walls L).lo q + 1 := by
    have := h.end_card bounds (t := q) (.inr rfl)
    have := card_pos.mpr (full q pos le_rfl)
    simp only [walls]; omega
  have eq := end_rigid strip.valid (strip.short sparse) (strip.gaps sparse) endeq
  subst q
  have all : (univ : Finset X) = col L 1 ∪ col L 2 := by
    ext y
    have := bounds y
    simp; omega
  have dis : Disjoint (col L 1) (col L 2) := by
    refine disjoint_left.mpr ?_
    intro z hz hy
    rw [mem_col] at hz hy
    omega
  have n : Fintype.card X = 2 := by
    rw [← card_univ,all,card_union_of_disjoint dis]
    have := card_pos.mpr (full 1 (by decide) (by decide))
    have := card_pos.mpr (full 2 (by decide) (by decide))
    have := h.end_card bounds (t := 1) (.inl rfl)
    have := h.end_card bounds (t := 2) (.inr rfl)
    omega
  let e := Fintype.orderIsoFinOfCardEq X n
  apply same_of_edges e.toEquiv
  intro i j
  apply Bool.eq_iff_iff.mpr
  rw [h.deps]
  have hi := bounds (e i)
  have hj := bounds (e j)
  have b : p₂ i j = true ↔ i < j := by
    have : ∀ i j : Fin 2, p₂ i j = true ↔ i < j := by decide
    exact this i j
  rw [b]
  change i < j ↔ e i < e j ∧ L (e i) ≤ L (e j) + 1 ∧ L (e j) ≤ L (e i) + 1
  rw [e.lt_iff_lt]; omega

end LinearHeap
end YiboGaoWeylConvexBalance.Path
