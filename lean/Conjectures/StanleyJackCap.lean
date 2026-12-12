import Conjectures.StanleyJackBands

/-! Conjugation on padded diagrams. The sum of the first k columns
is the number of cells left after clipping every row at k. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

def cap (p : Rows N) (k : ℕ) := ∑ i, min (p i) k

theorem cap_top (p : Rows N) (k : ℕ) (s : Finset (Fin N))
    (h : ∀ i, i ∈ s ↔ k < p i) :
    cap p k + (∑ i ∈ s, p i) = boxes p + s.card*k := by
  have he (i : Fin N) :
      min (p i) k + (if i ∈ s then p i else 0) = p i + (if i ∈ s then k else 0) := by
    simp only [h]; split <;> omega
  have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => he i)
  simpa [sum_add_distrib,← sum_filter,cap,boxes] using hh

theorem cap_le_top (p : Rows N) (k : ℕ) (s : Finset (Fin N)) :
    cap p k + (∑ i ∈ s, p i) ≤ boxes p + s.card*k := by
  have he (i : Fin N) :
      min (p i) k + (if i ∈ s then p i else 0) ≤ p i + (if i ∈ s then k else 0) := by
    split <;> omega
  simpa [sum_add_distrib,← sum_filter,cap,boxes] using
    sum_le_sum (s := univ) (fun i _ => he i)

theorem cap_anti {p q : Rows N} (hp : Monotone p) (he : boxes p = boxes q)
    (hd : Dominated p q) (k : ℕ) : cap q k ≤ cap p k := by
  let s := univ.filter (fun i => k < p i)
  have ht : Top s := fun i hi j hj =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 (hp hj)⟩
  have := hd s ht
  have := cap_top p k s (by simp [s])
  have := cap_le_top q k s
  omega

theorem cap_step (p : Rows N) (hp : Monotone p) (s : Finset (Fin N)) (hs : Top s)
    (k : ℕ) : cap (addBoxes p s) (k+1) =
      max (cap p (k+1)) (cap p k + s.card) := by
  let t := univ.filter fun i => k < p i
  have ht : Top t := fun i hi j hj =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 (hp hj)⟩
  have he (u : Finset (Fin N)) :
      (∑ i, (min (p i) k + if i ∈ u then 1 else 0)) = cap p k + u.card := by
    simp [sum_add_distrib,cap]
  have hw : cap p (k+1) = cap p k + t.card := by
    rw [← he]
    refine sum_congr rfl fun i _ => ?_
    simp only [t,mem_filter,mem_univ,true_and]
    split <;> omega
  rw [hw]
  rcases nested hs ht with h|h
  · rw [max_eq_left (Nat.add_le_add_left (card_le_card h) _),← he]
    refine sum_congr rfl fun i _ => ?_
    have hf : i ∈ s → k < p i := fun hi => (mem_filter.mp (h hi)).2
    by_cases hi : i ∈ s
    · have := hf hi
      simp only [addBoxes,hi,t,mem_filter,mem_univ,true_and,this,↓reduceIte]
      omega
    · simp only [addBoxes,hi,t,mem_filter,mem_univ,true_and,↓reduceIte]
      split <;> omega
  · rw [max_eq_right (Nat.add_le_add_left (card_le_card h) _),← he]
    refine sum_congr rfl fun i _ => ?_
    have hf : k < p i → i ∈ s := fun hi => h (mem_filter.mpr ⟨mem_univ _,hi⟩)
    by_cases hi : i ∈ s
    · simp only [addBoxes,hi,↓reduceIte]
      omega
    · have : ¬ k < p i := mt hf hi
      simp only [addBoxes,hi,↓reduceIte]
      omega

def flipRows (p : Rows N) : Rows N :=
  fun i => (univ.filter fun j => N-1-i.val < p j).card

theorem flip_mono (p : Rows N) : Monotone (flipRows p) := by
  intro i j h
  unfold flipRows
  apply card_le_card
  intro k hk
  have := (mem_filter.mp hk).2
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem top_card {s : Finset (Fin N)} (hs : Top s) (i : Fin N) :
    i ∈ s ↔ N-1-i.val < s.card := by
  have he : (below i).card = i.val := below_card i
  have hw : (univ : Finset (Fin N)).card = N := by simp
  constructor
  · intro hi
    have hu : univ ⊆ below i ∪ s := by
      intro j _
      rcases lt_or_ge j i with hj | hj
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
      · exact mem_union_right _ (hs i hi j hj)
    have := (card_le_card hu).trans (card_union_le _ _)
    omega
  · intro ht
    by_contra hn
    have he' : insert i (below i) ⊆ univ \ s := by
      intro j hj
      have hh : j ≤ i := by
        rcases mem_insert.mp hj with rfl|h
        · exact le_rfl
        · exact (mem_filter.mp h).2.le
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => hn (hs j h i hh)⟩
    have hh := card_le_card he'
    rw [card_insert_of_notMem (by simp [below]),card_sdiff_of_subset (subset_univ _)] at hh
    omega

theorem flip_cell (p : Rows N) (hp : Monotone p) (i j : Fin N) :
    N-1-i.val < flipRows p j ↔ N-1-j.val < p i := by
  let s := univ.filter (fun i => N-1-j.val < p i)
  have ht : Top s := fun r hr t he =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hr).2 (hp he)⟩
  exact (top_card ht i).symm.trans (by simp [s])

theorem flip_twice (p : Rows N) (hp : Monotone p) (hn : boxes p ≤ N) :
    flipRows (flipRows p) = p := by
  funext i
  have he : flipRows (flipRows p) i ≤ N := by
    exact (card_le_univ _).trans_eq (Fintype.card_fin N)
  have hw : p i ≤ N :=
    (single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hn
  have ht (x : ℕ) (hx : x < N) : x < flipRows (flipRows p) i ↔ x < p i := by
    let j : Fin N := ⟨N-1-x,by omega⟩
    have hj : N-1-j.val = x := by dsimp [j]; omega
    simpa only [hj] using
      (flip_cell _ (flip_mono p) j i).trans (flip_cell p hp i j)
  by_contra h
  rcases lt_or_gt_of_ne h with h'|h'
  · exact lt_irrefl _ ((ht _ (by omega)).mpr h')
  · exact lt_irrefl _ ((ht _ (by omega)).mp h')

theorem flip_prefix (p : Rows N) {s : Finset (Fin N)} (hs : Top s) :
    ∑ i ∈ s, flipRows p i = cap p s.card := by
  have he (i : Fin N) : flipRows p i = ∑ j, if N-1-i.val < p j then 1 else 0 := by
    simp [flipRows,sum_boole]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter]
  let t := s.filter (fun i => N-1-i.val < p j)
  have ht : Top t := by
    intro i hi l hl
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hs i hi l hl,by omega⟩
  have hh : t.card = min (p j) s.card := by
    have hn : s.card ≤ N := by simpa using card_le_univ s
    have hu : t.card ≤ N := by simpa using card_le_univ t
    have hw (x : ℕ) (hx : x < N) : x < t.card ↔ x < min (p j) s.card := by
      let i : Fin N := ⟨N-1-x,by omega⟩
      have hi : N-1-i.val = x := by dsimp [i]; omega
      simpa only [t,mem_filter,top_card hs,hi,lt_min_iff,and_comm] using (top_card ht i).symm
    by_contra h
    rcases lt_or_gt_of_ne h with h'|h'
    · exact lt_irrefl _ ((hw _ (by omega)).mpr h')
    · exact lt_irrefl _ ((hw _ (by omega)).mp h')
  simpa [t] using hh

theorem flip_boxes (p : Rows N) (hn : boxes p ≤ N) : boxes (flipRows p) = boxes p := by
  rw [boxes,flip_prefix p top_all]
  simp only [cap,card_univ,Fintype.card_fin]
  exact sum_congr rfl fun i _ => min_eq_left
    ((single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hn)

end
end StanleyJackNearPieri.Exchange
