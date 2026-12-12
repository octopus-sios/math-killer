import Conjectures.StanleyJackRows
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Detailed balance of the elementary edges

The product is first written in one-row and two-row factors. In these
coordinates each change of a difference of row lengths contributes a
single boundary term. This is the norm for the *monic* normalization.
-/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

def cell (r l : ℕ) := base (α-1) (-1) (lin r l)

def corr (r d : ℕ) := f α (α-1) (-(lin r d))

theorem cell_eq (r l : ℕ) : cell r l = lin (r+1) l / lin r (l+1) := by
  have hn := lin_ne r (l+1) (by omega)
  unfold cell base
  rw [show lin r l - -1 = lin r (l+1) by unfold lin; push_cast; ring]
  field_simp
  unfold lin
  push_cast
  ring

theorem cell_ne (r l : ℕ) : cell r l ≠ 0 := by
  rw [cell_eq]
  exact div_ne_zero (lin_ne _ _ (by omega)) (lin_ne _ _ (by omega))

theorem corr_step (r l : ℕ) : corr r (l+1) * cell r (l+1) = cell r l := by
  have h₁ := lin_ne r (l+1) (by omega)
  have h₂ := lin_ne (r+1) (l+1) (by omega)
  have h₃ := lin_ne r (l+1+1) (by omega)
  rw [corr, f, cell_eq, cell_eq,
    show -(lin r (l+1))-α = -(lin (r+1) (l+1)) by unfold lin; push_cast; ring,
    neg_mul_neg]
  field_simp
  unfold lin
  push_cast
  ring

theorem corr_ne (r d : ℕ) (hd : 0 < d) : corr r d ≠ 0 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  intro he
  have h := corr_step r l
  rw [he, zero_mul] at h
  exact cell_ne r l h.symm

def rowPart (p : Rows N) (i : Fin N) := ∏ r ∈ range (p i), cell r i.val
def twoPart (p : Rows N) (i j : Fin N) :=
  ∏ r ∈ range (p j - p i), corr r (j.val-i.val)

def monicNorm (p : Rows N) := (∏ i, rowPart p i) * tri (twoPart p)

theorem norm_ne (p : Rows N) : monicNorm p ≠ 0 := by
  apply mul_ne_zero
  · exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun r _ => cell_ne r _
  · unfold tri
    refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => ?_
    split
    · rename_i h
      exact prod_ne_zero_iff.mpr fun r _ => corr_ne r _ (Nat.sub_pos_of_lt h)
    · exact one_ne_zero

private theorem row_move (p : Rows N) (s : Finset (Fin N)) :
    (∏ i, rowPart (addBoxes p s) i) =
      (∏ i, rowPart p i) * unary (α-1) (α-1) (pos (addBoxes p s)) s := by
  have hs : s = univ.filter (fun i => i ∈ s) := by simp
  unfold unary
  conv_rhs => rhs; arg 1; rw [hs]
  rw [prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ s
  · rw [ite_eq_left h, rowPart, addBoxes, ite_eq_left h, prod_range_succ, pos_add]
    simp only [shift,h,↓reduceIte,rowPart,cell,base,pos]
    ring
  · simp [rowPart,addBoxes,h]

theorem pos_diff (p : Rows N) (hp : Monotone p) (i j : Fin N) (h : i ≤ j) :
    pos p j - pos p i = lin (p j-p i) (j.val-i.val) := by
  unfold pos lin
  rw [Nat.cast_sub (hp h), Nat.cast_sub h]
  ring

theorem pair_move (p : Rows N) (s : Finset (Fin N)) (hp : Monotone p)
    (hq : Monotone (addBoxes p s)) (i j : Fin N) (h : i < j) :
    risePair α (pos p) s i j * twoPart (addBoxes p s) i j =
      twoPart p i j * fallPair α (pos (addBoxes p s)) s i j := by
  unfold risePair fallPair
  rw [pos_diff p hp _ _ h.le, pos_diff _ hq _ _ h.le]
  have hk := hp h.le
  have ht := hq h.le
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp only [twoPart, addBoxes, hi, hj, not_true_eq_false, not_false_eq_true,
      and_true, and_false, ↓reduceIte, Nat.add_sub_add_right,
      one_mul, mul_one] at ht ⊢
  · have hn : p j-p i = (p j-(p i+1))+1 := by omega
    let r := p j-(p i+1)
    have he : f α (α-1) (lin (r+1) (j.val-i.val)) = corr r (j.val-i.val) := by
      rw [show lin (r+1) (j.val-i.val) = α-(-(lin r (j.val-i.val))) by
        unfold lin; push_cast; ring, reflect_f]
      rfl
    rw [hn, prod_range_succ, he, mul_comm]
  · have hn : p j+1-p i = (p j-p i)+1 := by omega
    let r := p j-p i
    have he : f α (α-1) (lin (r+1) (j.val-i.val)) = corr r (j.val-i.val) := by
      rw [show lin (r+1) (j.val-i.val) = α-(-(lin r (j.val-i.val))) by
        unfold lin; push_cast; ring, reflect_f]
      rfl
    rw [hn, prod_range_succ, he]

theorem detailed_balance (p : Rows N) (s : Finset (Fin N)) (hp : Monotone p)
    (hq : Monotone (addBoxes p s)) :
    U p s * monicNorm (addBoxes p s) = monicNorm p * D (addBoxes p s) s := by
  let q := addBoxes p s
  have he : tri (risePair α (pos p) s) * tri (twoPart q) =
      tri (twoPart p) * tri (fallPair α (pos q) s) := by
    rw [← tri_mul, ← tri_mul]
    unfold tri
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    split
    · rename_i h
      exact pair_move p s hp hq i j h
    · rfl
  unfold U D rise fall monicNorm
  rw [row_move]
  calc
    _ = ((∏ i, rowPart p i) * unary (α-1) (α-1) (pos q) s) *
      (tri (risePair α (pos p) s) * tri (twoPart q)) := by unfold q; ring
    _ = _ := by rw [he]; unfold q; ring

end
end StanleyJackNearPieri.Exchange
