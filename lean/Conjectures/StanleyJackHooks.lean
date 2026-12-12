import Conjectures.StanleyJackNorm

/-!
# Identification with cellwise hooks

First pretend every row below a cell contributes to the leg. The rows
which do not reach the cell form an initial segment (bottom first).
Multiplying the two-row corrections over this segment telescopes to
the true hook. We can then read off the up weight from the *unchanged*
rows alone.
-/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

def below (j : Fin N) := univ.filter (fun i => i < j)
def miss (p : Rows N) (j : Fin N) (c : ℕ) :=
  (below j).filter (fun i => p i ≤ c)
def leg (p : Rows N) (j : Fin N) (c : ℕ) :=
  ((below j).filter (fun i => c < p i)).card

theorem below_card (j : Fin N) : (below j).card = j.val := by
  rw [← card_range j.val]
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi; exact mem_range.mpr (mem_filter.mp hi).2
  · intro i _ k _ h; exact Fin.ext h
  · intro t ht
    have h := mem_range.mp ht
    exact ⟨⟨t,by omega⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem miss_leg (p : Rows N) (j : Fin N) (c : ℕ) :
    (miss p j c).card + leg p j c = j.val := by
  rw [← below_card]
  simpa only [miss, leg, not_le] using
    (card_filter_add_card_filter_not (s := below j) (fun i => p i ≤ c))

private theorem initial (p : Rows N) (hp : Monotone p) (j : Fin N) (c : ℕ)
    (t : Fin N) : t ∈ miss p j c ↔ t.val < (miss p j c).card := by
  have h (z : Fin N) (hz : z ∈ miss p j c) : below z ⊆ miss p j c := by
    intro i hi
    have hi' := (mem_filter.mp hi).2
    obtain ⟨hj,hc⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt_trans hi' (mem_filter.mp hj).2⟩,
      (hp hi'.le).trans hc⟩
  constructor
  · intro ht
    rw [← below_card t]
    exact card_lt_card ⟨h t ht,fun hn => lt_irrefl t (mem_filter.mp (hn ht)).2⟩
  · intro ht
    by_contra he
    have hs : miss p j c ⊆ below t := by
      intro i hi
      rcases lt_trichotomy i t with h'|rfl|h'
      · exact mem_filter.mpr ⟨mem_univ _,h'⟩
      · exact (he hi).elim
      · exact (he (h i hi (mem_filter.mpr ⟨mem_univ _,h'⟩))).elim
    exact ht.not_ge ((card_le_card hs).trans_eq (below_card t))

private theorem correct (r j n : ℕ) (h : n ≤ j) :
    cell r j * (∏ i ∈ range n, corr r (j-i)) = cell r (j-n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ih (by omega), mul_comm,
      show j-n = j-(n+1)+1 by omega, corr_step]

theorem cell_decomposition (p : Rows N) (hp : Monotone p) (j : Fin N) (c r : ℕ) :
    cell r (leg p j c) = cell r j.val * ∏ i ∈ miss p j c, corr r (j.val-i.val) := by
  have h := miss_leg p j c
  have he : (∏ i ∈ miss p j c, corr r (j.val-i.val)) =
      ∏ t ∈ range (miss p j c).card, corr r (j.val-t) := by
    refine prod_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; exact mem_range.mpr ((initial p hp j c i).mp hi)
    · intro i _ k _ hh; exact Fin.ext hh
    · intro t ht
      have hh := mem_range.mp ht
      let i : Fin N := ⟨t,by omega⟩
      exact ⟨i,(initial p hp j c i).mpr hh,rfl⟩
  rw [he, correct _ _ _ (by omega), show j.val - (miss p j c).card = leg p j c by omega]

/-- Product of U/L across a row. r is the arm, so the zero-based
column is p j−1−r. -/
def rowHooks (p : Rows N) (j : Fin N) :=
  ∏ r ∈ range (p j), cell r (leg p j (p j-1-r))

private theorem column_of_pairs (p : Rows N) (j : Fin N) :
    (∏ r ∈ range (p j), ∏ i ∈ miss p j (p j-1-r), corr r (j.val-i.val)) =
    ∏ i ∈ below j, twoPart p i j := by
  simp only [miss, prod_filter]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter]
  unfold twoPart
  refine prod_congr ?_ fun _ _ => rfl
  ext r
  simp only [mem_filter, mem_range]
  omega

theorem row_decomposition (p : Rows N) (hp : Monotone p) (j : Fin N) :
    rowHooks p j =
      rowPart p j * (∏ i, if i < j then twoPart p i j else 1) := by
  unfold rowHooks
  simp_rw [cell_decomposition p hp j]
  rw [prod_mul_distrib, column_of_pairs]
  simp only [below, prod_filter, rowPart]

def H (p : Rows N) :=
  ∏ j, ∏ r ∈ range (p j), lin r (leg p j (p j-1-r)+1)

def H' (p : Rows N) :=
  ∏ j, ∏ r ∈ range (p j), lin (r+1) (leg p j (p j-1-r))

theorem H_ne (p : Rows N) : H p ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ => lin_ne _ _ (by omega)

theorem H'_ne (p : Rows N) : H' p ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ => lin_ne _ _ (by omega)

theorem hook_norm (p : Rows N) (hp : Monotone p) :
    monicNorm p = H' p / H p := by
  have he : (∏ j, rowHooks p j) = monicNorm p := by
    simp_rw [row_decomposition p hp]
    rw [prod_mul_distrib]
    unfold monicNorm tri
    rw [prod_comm (f := fun i j => if i < j then twoPart p i j else 1)]
  rw [← he]
  simp only [rowHooks, cell_eq, prod_div_distrib, H, H']

/-- The up coefficient is the product over old cells in unchanged
rows of b(new)/b(old), b = lower / upper. Untouched columns contribute
1, so they need not be filtered out. -/
def hookPieri (p : Rows N) (s : Finset (Fin N)) :=
  ∏ j, if j ∈ s then 1 else rowHooks p j / rowHooks (addBoxes p s) j

private theorem fixed_row (p : Rows N) (s : Finset (Fin N)) (hp : Monotone p)
    (hq : Monotone (addBoxes p s)) (j : Fin N) (hj : j ∉ s) :
    (∏ i, if i < j then risePair α (pos p) s i j else 1) =
    rowHooks p j / rowHooks (addBoxes p s) j := by
  have hn : rowHooks (addBoxes p s) j ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => cell_ne _ _
  apply (eq_div_iff hn).mpr
  rw [row_decomposition p hp, row_decomposition _ hq,
      show rowPart (addBoxes p s) j = rowPart p j by simp [rowPart,addBoxes,hj],
      mul_left_comm, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i < j
  · simpa [h,fallPair,hj] using pair_move p s hp hq i j h
  · simp [h]

theorem up_hooks (p : Rows N) (s : Finset (Fin N)) (hp : Monotone p)
    (hq : Monotone (addBoxes p s)) :
    U p s = hookPieri p s := by
  unfold U rise tri hookPieri
  rw [prod_comm]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ s
  · simp [risePair,hj]
  · rw [ite_eq_right hj, fixed_row p s hp hq j hj]

end
end StanleyJackNearPieri.Exchange
