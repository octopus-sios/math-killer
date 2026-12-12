import Conjectures.YiboGaoWeylConvexBalance.Reduction

/-! # The unbounded B and D reductions

In D the last two vertices are commuting prongs, *both* adjacent
to the branching vertex. Column labels forget which prong was used;
the Coxeter matrix and the dependence graph do not.
-/

namespace YiboGaoWeylConvexBalance.Peaks

open Cuts Ideals CoxeterSystem

variable {W : Type} [Group W] {n : ℕ}

noncomputable section
open Classical

def stem (i : Fin n) : ℕ := i.val+1
def folded (n : ℕ) (i : Fin (n+1)) : ℕ := min (i.val+1) n

/-- D of rank n+1, in the numbering 0,...,n-2 along the stem,
then n-1 and n at the ends of the fork. -/
def forkD (n : ℕ) : CoxeterMatrix (Fin (n+1)) := by
  refine ⟨Matrix.of (fun i j => if i = j then 1
      else if folded n i + 1 = folded n j ∨ folded n j + 1 = folded n i then 3
      else 2), ?_, ?_, ?_⟩
  all_goals
    first | intro i j | intro i | ext i j
    simp only [Matrix.of_apply,Matrix.transpose_apply]
    split_ifs <;> omega

lemma beamB (n : ℕ) : Beam (CoxeterMatrix.B n) stem n false where
  lim i := by unfold stem; omega
  eq i j e _ := Fin.ext (Nat.add_right_cancel e)
  tips i j k hi hj _ := .inl (Fin.ext (Nat.add_right_cancel (hi.trans hj.symm)))
  dep i j := by
    simp only [CoxeterMatrix.B,Matrix.of_apply,stem]
    split_ifs <;> omega
  bond i j eq := by
    simp [CoxeterMatrix.B,stem] at *
    split_ifs <;> omega

lemma beamD (n : ℕ) (hn : 3 ≤ n) : Beam (forkD n) (folded n) n true where
  lim i := by unfold folded; omega
  eq i j e inn := by
    simp [folded] at *
    omega
  tips i j k hi hj hk := by
    simp only [folded] at *
    omega
  dep i j := by
    simp only [forkD,Matrix.of_apply]
    split_ifs <;> omega
  bond i j eq := by
    have ne : i ≠ j := by rintro rfl; omega
    simp [forkD,ne,eq]

theorem typeB (sys : CoxeterSystem (CoxeterMatrix.B n) W) {word : List (Fin n)}
    (r : sys.IsReduced word) (fc : FullyCommutative sys (sys.wordProd word)) :
    Reduction (dual (heap (CoxeterMatrix.B n) word)) (label stem word) n false :=
  reduction sys (beamB n) r fc

theorem typeD (hn : 3 ≤ n) (sys : CoxeterSystem (forkD n) W) {word : List (Fin (n+1))}
    (r : sys.IsReduced word) (fc : FullyCommutative sys (sys.wordProd word)) :
    Reduction (dual (heap (forkD n) word)) (label (folded n) word) n true :=
  reduction sys (beamD n hn) r fc

end
end YiboGaoWeylConvexBalance.Peaks
