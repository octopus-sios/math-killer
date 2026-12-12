import Conjectures.StanleyJackLink

/-! The two adjunctions: on rows with inverse monic norm measure,
and on cycle multisets with α^ℓ/z measure. -/

namespace StanleyJackNearPieri.Exchange
open Finset Power
open scoped Classical
noncomputable section

variable {N : ℕ}

def shapes (N n : ℕ) : Finset (Rows N) :=
  ((univ : Finset (Fin N → Fin (n+1))).image
    (fun p i => (p i).val)).filter (fun p => Monotone p ∧ boxes p = n)

theorem mem_shapes {p : Rows N} {n : ℕ} :
    p ∈ shapes N n ↔ Monotone p ∧ boxes p = n := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  have hb (i : Fin N) : p i ≤ n := by
    rw [← h.2]
    exact single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact mem_image.mpr ⟨(fun i => ⟨p i,Nat.lt_succ_iff.mpr (hb i)⟩),mem_univ _,rfl⟩

def rowPair (n : ℕ) (f g : Rows N → Q) :=
  ∑ p ∈ shapes N n, f p * g p / monicNorm p

def cyclePair (n : ℕ) (f g : Cycles → Q) :=
  avg α n (fun s => f s * g s)

private theorem active (p : Rows N) (s : Finset (Fin N)) (hp : Monotone p)
    (hq : Monotone (addBoxes p s)) :
    U p s ≠ 0 ↔ D (addBoxes p s) s ≠ 0 := by
  have he := detailed_balance p s hp hq
  constructor
  · intro hn h
    rw [h,mul_zero] at he
    exact (mul_ne_zero hn (norm_ne _)) he
  · intro hn h
    rw [h,zero_mul] at he
    exact (mul_ne_zero (norm_ne _) hn) he.symm

private theorem fixed_adj (s : Finset (Fin N)) (n : ℕ) (hs : s.card ≤ n)
    (f g : Rows N → Q) :
    (∑ q ∈ shapes N n, (D q s * f (removeBoxes q s)) * g q / monicNorm q) =
      ∑ p ∈ shapes N (n-s.card), f p * (U p s * g (addBoxes p s)) / monicNorm p := by
  let L (q : Rows N) := (D q s * f (removeBoxes q s)) * g q / monicNorm q
  let R (p : Rows N) := f p * (U p s * g (addBoxes p s)) / monicNorm p
  let T := (shapes N n).filter (fun q => D q s ≠ 0)
  let S := (shapes N (n-s.card)).filter (fun p => U p s ≠ 0)
  have h₁ (q : Rows N) (hq : q ∈ T) :
      removeBoxes q s ∈ S ∧ addBoxes (removeBoxes q s) s = q := by
    obtain ⟨hm,hd⟩ := mem_filter.mp hq
    obtain ⟨hp,he⟩ := mem_shapes.mp hm
    have hh := add_remove q s hp hd
    have h' := down_legal q s hp hd
    have hb := boxes_remove q s hp hd
    refine ⟨mem_filter.mpr ⟨mem_shapes.mpr ⟨h',by omega⟩,?_⟩,hh⟩
    exact (active _ s h' (by rw [hh]; exact hp)).mpr (by rw [hh]; exact hd)
  have h₂ (p : Rows N) (hp : p ∈ S) : addBoxes p s ∈ T := by
    obtain ⟨hm,hu⟩ := mem_filter.mp hp
    obtain ⟨h,he⟩ := mem_shapes.mp hm
    have h' := up_legal p s h hu
    exact mem_filter.mpr ⟨mem_shapes.mpr ⟨h',by rw [boxes_add]; omega⟩,
      (active _ _ h h').mp hu⟩
  calc
    _ = ∑ q ∈ T, L q := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro q hq h
      have hz : D q s = 0 := by by_contra ht; exact h (mem_filter.mpr ⟨hq,ht⟩)
      simp [L,hz]
    _ = ∑ p ∈ S, R p := by
      symm
      refine sum_bij' (fun p _ => addBoxes p s) (fun q _ => removeBoxes q s)
        h₂ (fun q hq => (h₁ q hq).1) (fun p _ => remove_add p s)
        (fun q hq => (h₁ q hq).2) ?_
      intro p hp
      obtain ⟨hm,hu⟩ := mem_filter.mp hp
      have ht := (mem_shapes.mp hm).1
      have hb := detailed_balance p s ht (up_legal p s ht hu)
      unfold R L
      rw [remove_add]
      apply (div_eq_div_iff (norm_ne _) (norm_ne _)).mpr
      linear_combination f p * g (addBoxes p s) * hb
    _ = _ := by
      refine sum_subset (filter_subset _ _) ?_
      intro p hp h
      have hz : U p s = 0 := by by_contra ht; exact h (mem_filter.mpr ⟨hp,ht⟩)
      simp [R,hz]

theorem row_adjoint (i n : ℕ) (hi : i ≤ n) (f g : Rows N → Q) :
    rowPair n (dn i f) g = rowPair (n-i) f (up i g) := by
  unfold rowPair dn up
  simp only [sum_mul, mul_sum, sum_div]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : s.card = i
  · subst i; simp only [↓reduceIte]; exact fixed_adj s n hi f g
  · simp [h]

theorem cycle_adjoint (i n : ℕ) (hi : i ≤ n) (f g : Cycles → Q) :
    cyclePair n (cut i f) g = cyclePair (n-i) f (addCycles α i g) := by
  let F (u v : Cycles) := f v * g (u+v)
  calc
    _ = avg α n (part i F) := by
      refine avg_congr _ _ fun p => ?_
      unfold cut part
      rw [mul_comm, ← splits_mul]
      refine splits_congr _ fun u v he => ?_
      by_cases h : u.sum = i <;> simp [select,F,h,he,mul_comm]
    _ = _ := by
      rw [mass_split _ _ _ hi]
      unfold cyclePair addCycles avg F
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

end
end StanleyJackNearPieri.Exchange
