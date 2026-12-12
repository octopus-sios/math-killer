import Conjectures.StanleyJackHooks
import Mathlib.Data.Fintype.Powerset

/-! Legal moves and finite padding for the up/down operators. -/

namespace StanleyJackNearPieri.Exchange

open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

def removeBoxes (p : Rows N) (s : Finset (Fin N)) : Rows N :=
  fun i => if i ∈ s then p i-1 else p i

theorem down_adjacent (p : Rows N) (s : Finset (Fin N)) (hd : D p s ≠ 0)
    (i j : Fin N) (he : j.val = i.val+1)
    (hp : p i = p j) (hj : j ∈ s) : i ∈ s := by
  by_contra hn
  apply hd
  unfold D fall
  apply mul_eq_zero_of_right
  unfold tri
  refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_)
  have hx : pos p j - pos p i = 1 := by
    simp [pos, lin, he, hp]
  have h : i < j := by omega
  simp [h,fallPair,hj,hn,hx,f_one α alpha_generic]

theorem down_positive (p : Rows N) (s : Finset (Fin N)) (hp : Monotone p)
    (hd : D p s ≠ 0) : ∀ i ∈ s, 0 < p i := by
  suffices ∀ k : ℕ, ∀ i : Fin N, i.val = k → i ∈ s → p i ≠ 0 by
    exact fun i hi => Nat.pos_of_ne_zero (this _ i rfl hi)
  intro k
  induction k with
  | zero =>
    intro i hi hm h
    apply hd
    unfold D fall
    apply mul_eq_zero_of_left
    unfold unary
    refine prod_eq_zero hm ?_
    simpa [pos,lin,h,hi] using base_zero α alpha_generic
  | succ k ih =>
    intro i hi hm h
    let j : Fin N := ⟨k,by omega⟩
    have hj : j.val = k := rfl
    have hk : p j ≤ p i := hp (by omega)
    exact ih j hj (down_adjacent p s hd j i hi (by omega) hm) (by omega)

theorem down_legal (p : Rows N) (s : Finset (Fin N)) (hp : Monotone p)
    (hd : D p s ≠ 0) : Monotone (removeBoxes p s) := by
  cases N with
  | zero => intro i; exact Fin.elim0 i
  | succ N =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have ht := hp (Fin.castSucc_le_succ i)
    by_cases hi : i.castSucc ∈ s <;> by_cases hj : i.succ ∈ s <;>
      simp only [removeBoxes, hi, hj, ↓reduceIte]
    · omega
    · omega
    · have h : p i.castSucc ≠ p i.succ := fun he =>
        hi (down_adjacent p s hd _ _ rfl he hj)
      omega
    · exact ht

theorem remove_add (p : Rows N) (s : Finset (Fin N)) :
    removeBoxes (addBoxes p s) s = p := by
  funext i
  by_cases hi : i ∈ s <;> simp [addBoxes,removeBoxes,hi]

theorem add_remove (p : Rows N) (s : Finset (Fin N)) (hp : Monotone p)
    (hd : D p s ≠ 0) : addBoxes (removeBoxes p s) s = p := by
  funext i
  by_cases hi : i ∈ s
  · have h := down_positive p s hp hd i hi
    simp [addBoxes,removeBoxes,hi]; omega
  · simp [addBoxes,removeBoxes,hi]

theorem pos_remove (p : Rows N) (s : Finset (Fin N)) (hp : Monotone p)
    (hd : D p s ≠ 0) : pos (removeBoxes p s) = shift (-α) (pos p) s := by
  have he := pos_add (removeBoxes p s) s
  rw [add_remove p s hp hd] at he
  conv_rhs => rw [he]
  funext i
  by_cases h : i ∈ s <;> simp [shift,h]

def boxes (p : Rows N) := ∑ i, p i

theorem boxes_add (p : Rows N) (s : Finset (Fin N)) :
    boxes (addBoxes p s) = boxes p + s.card := by
  have he (i : Fin N) : addBoxes p s i = p i + if i ∈ s then 1 else 0 := by
    by_cases h : i ∈ s <;> simp [addBoxes,h]
  simp only [boxes, he, sum_add_distrib, ← sum_filter]
  simp

theorem boxes_remove (p : Rows N) (s : Finset (Fin N)) (hp : Monotone p)
    (hd : D p s ≠ 0) : boxes (removeBoxes p s) + s.card = boxes p := by
  rw [← boxes_add, add_remove _ _ hp hd]

theorem zero_low (p : Rows N) (hp : Monotone p) (n : ℕ) (hn : boxes p+n ≤ N)
    (i : Fin N) (hi : i.val < n) : p i = 0 := by
  by_contra he
  let t := univ \ below i
  have h₁ : t.card = N-i.val := by
    rw [show t = univ \ below i from rfl, card_sdiff_of_subset (subset_univ _),
      below_card, card_univ, Fintype.card_fin]
  have h₂ : t.card ≤ boxes p := by
    calc
      _ = ∑ _j ∈ t, 1 := by simp
      _ ≤ ∑ j ∈ t, p j := by
        apply sum_le_sum
        intro j hj
        have h : i ≤ j := le_of_not_gt (fun h => (mem_sdiff.mp hj).2
          (mem_filter.mpr ⟨mem_univ _,h⟩))
        exact le_trans (Nat.pos_of_ne_zero he) (hp h)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  omega

/-- If the forced valley has nonzero weight, neither of its steps
touches the bottom n rows provided there is room for n more boxes. -/
theorem low_free (p : Rows N) (hp : Monotone p) (A B : Finset (Fin N))
    (h : D p B * rise α (shift (-α) (pos p) B) A ≠ 0)
    (n : ℕ) (hn : boxes p+A.card+n ≤ N) (i : Fin N) (hi : i.val < n) :
    p i = 0 ∧ i ∉ A ∪ B := by
  obtain ⟨hd,hu⟩ := mul_ne_zero_iff.mp h
  have hz := zero_low p hp n (by omega) i hi
  rw [← pos_remove p B hp hd] at hu
  have ht := down_legal p B hp hd
  have hb := boxes_remove p B hp hd
  have hs := up_legal _ _ ht hu
  have hz' := zero_low _ hs n (by rw [boxes_add]; omega) i hi
  refine ⟨hz,fun hm => ?_⟩
  rcases mem_union.mp hm with ha|hc
  · simp [addBoxes,ha] at hz'
  · have := down_positive p B hp hd i hc
    omega

end
end StanleyJackNearPieri.Exchange
