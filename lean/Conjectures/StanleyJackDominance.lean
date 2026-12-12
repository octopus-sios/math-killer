import Conjectures.StanleyJackGram
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Dominance with rows numbered from bottom. A top set consists
of the first k rows in English convention. We sum all prefix sums
only as a well-founded induction measure, not as a spectral parameter.
-/

namespace StanleyJackNearPieri.Exchange
open Finset Power
open scoped Classical
noncomputable section

variable {N : ℕ}

def Top (s : Finset (Fin N)) := ∀ i ∈ s, ∀ j, i ≤ j → j ∈ s
def Dominated (p q : Rows N) := ∀ s, Top s → ∑ i ∈ s, p i ≤ ∑ i ∈ s, q i
def score (p : Rows N) := ∑ s ∈ univ.filter (Top (N := N)), ∑ i ∈ s, p i

theorem top_all : Top (univ : Finset (Fin N)) := fun _ _ _ _ => mem_univ _

theorem nested {s t : Finset (Fin N)} (hs : Top s) (ht : Top t) :
    s ⊆ t ∨ t ⊆ s := by
  by_cases h : s ⊆ t
  · exact Or.inl h
  obtain ⟨i,hi,hi'⟩ := not_subset.mp h
  exact Or.inr fun j hj => hs i hi j
    (le_of_not_gt fun h' => hi' (ht j hj i h'.le))

theorem top_add (p : Rows N) (s t : Finset (Fin N)) :
    ∑ i ∈ t, addBoxes p s i = (∑ i ∈ t, p i) + (t ∩ s).card := by
  have he (i : Fin N) : addBoxes p s i = p i + if i ∈ s then 1 else 0 := by
    by_cases h : i ∈ s <;> simp [addBoxes,h]
  simp only [he,sum_add_distrib,← sum_filter,filter_mem_eq_inter]
  simp

theorem column_max (p : Rows N) {s t : Finset (Fin N)} (hs : Top s) (h : t.card ≤ s.card) :
    Dominated (addBoxes p t) (addBoxes p s) := by
  intro r hr
  rw [top_add,top_add]
  apply Nat.add_le_add_left
  rcases nested hr hs with h'|h'
  · rw [inter_eq_left.mpr h']
    exact card_le_card inter_subset_left
  · rw [inter_eq_right.mpr h']
    exact (card_le_card inter_subset_right).trans h

theorem strict_score (p q : Rows N) (h : Dominated p q)
    (s : Finset (Fin N)) (hs : Top s) (hlt : ∑ i ∈ s, p i < ∑ i ∈ s, q i) :
    score p < score q := by
  exact sum_lt_sum (fun t ht => h t (mem_filter.mp ht).2)
    ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩,hlt⟩

theorem column_strict (p : Rows N) {s t : Finset (Fin N)}
    (hs : Top s) (he : t.card = s.card) (hne : t ≠ s) :
    score (addBoxes p t) < score (addBoxes p s) := by
  apply strict_score _ _ (column_max p hs he.le) s hs
  rw [top_add,top_add,inter_self]
  apply Nat.add_lt_add_left
  refine card_lt_card ⟨inter_subset_left,fun hh => ?_⟩
  have h : s ⊆ t := Subset.trans hh inter_subset_right
  exact hne (eq_of_subset_of_card_le h he.le).symm

theorem top_rise (p : Rows N) (s : Finset (Fin N)) (hs : Top s) :
    U p s = 1 := by
  unfold U rise tri
  apply prod_eq_one
  intro i _
  apply prod_eq_one
  intro j _
  by_cases h : i < j
  · have he : ¬ (i ∈ s ∧ j ∉ s) := fun hx => hx.2 (hs i hx.1 j h.le)
    simp [h,risePair,he]
  · simp [h]

theorem remove_column (p : Rows N) (hp : Monotone p) (h : p ≠ 0) :
    ∃ (q : Rows N) (s : Finset (Fin N)), Monotone q ∧ Top s ∧
      addBoxes q s = p ∧ score q < score p := by
  let s := univ.filter fun i => 0 < p i
  let q : Rows N := fun i => p i - 1
  have hs : Top s := fun i hi j hj =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 (hp hj)⟩
  have hm : Monotone q := fun i j he => Nat.sub_le_sub_right (hp he) _
  have he : addBoxes q s = p := by
    funext i
    simp [addBoxes,q,s]
    split <;> omega
  have hn : 0 < s.card := by
    by_contra ht
    apply h
    funext i
    have hh : ¬ 0 < p i := fun hi =>
      ht (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    exact Nat.eq_zero_of_not_pos hh
  refine ⟨q,s,hm,hs,he,?_⟩
  rw [← he]
  have hd : Dominated q (addBoxes q s) := fun t _ => by rw [top_add]; omega
  apply strict_score _ _ hd univ top_all
  rw [top_add,univ_inter]
  omega

end
end StanleyJackNearPieri.Exchange
