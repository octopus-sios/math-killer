import Conjectures.DefantDilatedTreeNarayana.Contract

/-! # Exact binary contraction of factorial-normalized coefficient arrays -/
noncomputable section
namespace TreeNarayana
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

set_option linter.unusedSectionVars false
variable {f : Arr I} {x y : I} {k : ℕ}

def spl (x y : I) (p : I → ℕ) (k i : ℕ) :=
  p + Pi.single x i + Pi.single y (k - i)

def pair (f : Arr I) (x y : I) (k : ℕ) (p : I → ℕ) :=
  ∑ i ∈ range (k+1), f (spl x y p k i)

theorem weighted (g : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range (k+1), (((i:ℝ)+1) * g (i+1) + ((k:ℝ)+1-i) * g i)) =
    ((k:ℝ)+1) * ∑ i ∈ range (k+1+1), g i := by
  rw [sum_add_distrib]
  have h : (∑ i ∈ range (k+1), ((i:ℝ)+1) * g (i+1)) =
      ∑ i ∈ range (k+1+1), (i:ℝ) * g i := by
    rw [sum_range_succ' _ (k+1)]
    simp
  rw [h, sum_range_succ, sum_range_succ g, add_right_comm, ← sum_add_distrib,
      mul_add, mul_sum, Nat.cast_add, Nat.cast_one]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem pair_step (f : Arr I) (hne : x ≠ y) (k : ℕ) (p : I → ℕ)
    (hx : p x = 0) (hy : p y = 0) :
    pair (step f x y (k+1)) x y k p = ((k:ℝ)+1) * pair f x y (k+1) p := by
  unfold pair
  rw [← weighted (fun i => f (spl x y p (k+1) i))]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have ex : spl x y p k i + e x = spl x y p (k+1) (i+1) := by
    funext j
    by_cases hj : j = x
    · subst j; simp [spl,hne,add_assoc]
    · simp [spl,hj]
  have ey : spl x y p k i + e y = spl x y p (k+1) i := by
    funext j
    by_cases hj : j = y
    · subst j; simp [spl]; omega
    · simp [spl,hj]
  unfold step
  rw [ex,ey]
  have vx : spl x y p k i x = i := by simp [spl,hne,hx]
  have vy : spl x y p k i y = k-i := by simp [spl,hne.symm,hy]
  rw [vx,vy,Nat.cast_sub hi',Nat.cast_add,Nat.cast_one]
  ring

/-- Pair contraction is exact on the coordinate face x = y = 0.
The witness off that face can be discarded by extraction. -/
theorem DL.pair (hf : DL f) (hne : x ≠ y) (hx : Cap f x k) (hy : Cap f y k) :
    ∃ g : Arr I, DL g ∧ ∀ p : I → ℕ, p x = 0 → p y = 0 → g p = TreeNarayana.pair f x y k p := by
  induction k generalizing f with
  | zero =>
    exact ⟨f,hf,fun p _ _ => by simp [TreeNarayana.pair,spl]⟩
  | succ k ih =>
    have h' : Cap (step f x y (k+1)) y k := by
      rw [step_comm]; exact step_cap hf hy
    obtain ⟨g,hg,hge⟩ := ih (hf.step_dl hx hy) (step_cap hf hx) h'
    have hpos : 0 < (k:ℝ)+1 := by positivity
    refine ⟨_,hg.scale (inv_pos.mpr hpos), fun p px py => ?_⟩
    rw [hge p px py, pair_step f hne k p px py, inv_mul_cancel_left₀ hpos.ne']

end TreeNarayana
