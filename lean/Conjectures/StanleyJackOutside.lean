import Conjectures.StanleyJackStrips

/-!
# Outside hook factor for a vertical rook strip

An untouched row supplies the upper-hook ratio for its whole length.
On an affected row we multiply the lower-hook ratios only outside the
affected columns. The missing intersections account for one factor
(d−α)/(d+1) for each pair of corners.
-/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section

variable {N : ℕ}

def lowHook (p : Rows N) (j : Fin N) (c : ℕ) :=
  lin (p j-1-c) (leg p j c + 1)

def lows (p : Rows N) (j : Fin N) := ∏ c ∈ range (p j), lowHook p j c

def highs (p : Rows N) (j : Fin N) :=
  ∏ r ∈ range (p j), lin (r+1) (leg p j (p j-1-r))

theorem lows_arm (p : Rows N) (j : Fin N) :
    lows p j = ∏ r ∈ range (p j), lin r (leg p j (p j-1-r)+1) := by
  unfold lows
  rw [← prod_range_reflect]
  refine prod_congr rfl fun r hr => ?_
  have h := mem_range.mp hr
  unfold lowHook
  rw [show p j - 1 - (p j - 1 - r) = r by omega]

theorem H_lows (p : Rows N) : H p = ∏ j, lows p j :=
  prod_congr rfl fun j _ => (lows_arm p j).symm

theorem lows_ne (p : Rows N) (j : Fin N) : lows p j ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => lin_ne _ _ (by omega)

theorem highs_ne (p : Rows N) (j : Fin N) : highs p j ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => lin_ne _ _ (by omega)

theorem row_ratio (p : Rows N) (j : Fin N) :
    rowHooks p j = highs p j / lows p j := by
  rw [lows_arm]
  simp only [rowHooks,cell_eq,prod_div_distrib,highs]

def outsideRow (p : Rows N) (s : Finset (Fin N)) (j : Fin N) :=
  ∏ c ∈ range (p j), if c ∈ s.image p then 1
    else lowHook p j c / lowHook (addBoxes p s) j c

def outsideHooks (p : Rows N) (s : Finset (Fin N)) :=
  ∏ j, if j ∈ s then outsideRow p s j else highs p j / highs (addBoxes p s) j

theorem outside_ne (p : Rows N) (s : Finset (Fin N)) : outsideHooks p s ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j _ => ?_
  split
  · refine prod_ne_zero_iff.mpr fun c _ => ?_
    split
    · exact one_ne_zero
    · exact div_ne_zero (lin_ne _ _ (by omega)) (lin_ne _ _ (by omega))
  · exact div_ne_zero (highs_ne _ _) (highs_ne _ _)

structure Rooks (p : Rows N) (s : Finset (Fin N)) : Prop where
  old : Monotone p
  new : Monotone (addBoxes p s)
  diff : Set.InjOn p (s : Set (Fin N))

theorem Rooks.strict {p : Rows N} {s : Finset (Fin N)} (h : Rooks p s)
    {i j : Fin N} (hi : i ∈ s) (hij : i < j) : p i < p j := by
  by_cases hj : j ∈ s
  · exact lt_of_le_of_ne (h.old hij.le) (fun he => hij.ne (h.diff hi hj he))
  · have hh := h.new hij.le
    simpa [addBoxes,hi,hj] using hh

private theorem new_leg {p : Rows N} {s : Finset (Fin N)} (h : Rooks p s)
    {i j : Fin N} (hi : i ∈ s) (hij : i ≤ j) :
    leg (addBoxes p s) j (p i) = j.val-i.val := by
  have he : miss (addBoxes p s) j (p i) = below i := by
    ext k
    simp only [miss,below,mem_filter,mem_univ,true_and]
    by_cases hk : k < i
    · have hp := h.old hk.le
      by_cases hw : k ∈ s
      · have ht : p k ≠ p i := fun e => hk.ne (h.diff hw hi e)
        simp only [addBoxes,hw,↓reduceIte]
        exact iff_of_true ⟨lt_of_lt_of_le hk hij,by omega⟩ hk
      · simp [addBoxes,hw,hp,hk,lt_of_lt_of_le hk hij]
    · have ht := h.new (le_of_not_gt hk)
      rw [show addBoxes p s i = p i+1 by simp [addBoxes,hi]] at ht
      exact iff_of_false (fun z => by omega) hk
  have ht := miss_leg (addBoxes p s) j (p i)
  rw [he, below_card] at ht
  omega

private theorem old_leg {p : Rows N} {s : Finset (Fin N)} (h : Rooks p s)
    {i j : Fin N} (hi : i ∈ s) (hij : i < j) : leg p j (p i)+1 = j.val-i.val := by
  have he : miss p j (p i) = insert i (below i) := by
    ext k
    simp only [miss, below, mem_insert, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_,hk⟩
      rcases lt_trichotomy k i with ht|ht|ht
      · exact Or.inr ht
      · exact Or.inl ht
      · exact ((h.strict hi ht).not_ge hk).elim
    · rintro (rfl | hk)
      · exact ⟨hij,le_rfl⟩
      · exact ⟨lt_trans hk hij,h.old hk.le⟩
  have ht := miss_leg p j (p i)
  rw [he,card_insert_of_notMem (by simp [below]),below_card] at ht
  omega

def middleFactor (d : Q) := (d-α)/(d+1)

theorem hook_intersection {p : Rows N} {s : Finset (Fin N)} (h : Rooks p s)
    {i j : Fin N} (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) :
    lowHook p j (p i) / lowHook (addBoxes p s) j (p i) =
      middleFactor (pos p j - pos p i) := by
  have ht := h.strict hi hij
  unfold lowHook middleFactor
  rw [old_leg h hi hij,new_leg h hi hij.le, pos_diff p h.old _ _ hij.le,
    show addBoxes p s j = p j+1 by simp [addBoxes,hj],Nat.add_sub_cancel]
  have hw : p j-p i = (p j-1-p i)+1 := by omega
  rw [hw]
  unfold lin
  push_cast
  ring

theorem hook_corner {p : Rows N} {s : Finset (Fin N)} (h : Rooks p s)
    {j : Fin N} (hj : j ∈ s) : lowHook (addBoxes p s) j (p j) = 1 := by
  rw [lowHook,new_leg h hj le_rfl]
  simp [addBoxes,hj,lin]

def insideRow (p : Rows N) (s : Finset (Fin N)) (j : Fin N) :=
  ∏ i ∈ s, if i < j then middleFactor (pos p j-pos p i) else 1

private theorem split_row {p : Rows N} {s : Finset (Fin N)} (h : Rooks p s)
    {j : Fin N} (hj : j ∈ s) :
    lows p j / lows (addBoxes p s) j = outsideRow p s j * insideRow p s j := by
  let G (c : ℕ) := lowHook p j c / lowHook (addBoxes p s) j c
  have ht : lows p j / lows (addBoxes p s) j = ∏ c ∈ range (p j), G c := by
    unfold lows G
    rw [show addBoxes p s j = p j+1 by simp [addBoxes,hj],
      prod_range_succ,hook_corner h hj,mul_one,prod_div_distrib]
  let T := (range (p j)).filter (fun c => c ∈ s.image p)
  have he : insideRow p s j = ∏ c ∈ T, G c := by
    unfold insideRow
    rw [← prod_filter]
    refine prod_bij (fun i _ => p i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hs,hij⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (h.strict hs hij),mem_image_of_mem _ hs⟩
    · intro i hi k hk he
      exact h.diff (mem_filter.mp hi).1 (mem_filter.mp hk).1 he
    · intro c hc
      obtain ⟨hr,hs⟩ := mem_filter.mp hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      exact ⟨i,mem_filter.mpr ⟨hi,lt_of_not_ge (fun hh => (mem_range.mp hr).not_ge
        (h.old hh))⟩,rfl⟩
    · intro i hi
      exact (hook_intersection h (mem_filter.mp hi).1 hj (mem_filter.mp hi).2).symm
  rw [ht,he]
  unfold T outsideRow G
  rw [prod_filter, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by split <;> simp

theorem strip_window {p : Rows N} {s : Finset (Fin N)} (h : Rooks p s) :
    H p / H (addBoxes p s) * U p s =
      outsideHooks p s * ∏ j ∈ s, insideRow p s j := by
  rw [H_lows,H_lows,← prod_div_distrib,up_hooks p s h.old h.new]
  have he : (∏ j ∈ s, insideRow p s j) = ∏ j, if j ∈ s then insideRow p s j else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  rw [he]
  unfold hookPieri outsideHooks
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ s
  · simp [hj,split_row h hj]
  · simp only [hj,↓reduceIte,mul_one,row_ratio]
    have h₁ := lows_ne p j
    have h₂ := lows_ne (addBoxes p s) j
    have h₃ := highs_ne (addBoxes p s) j
    field_simp

end
end StanleyJackNearPieri.Exchange
