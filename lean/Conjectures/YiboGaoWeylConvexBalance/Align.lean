import Conjectures.YiboGaoWeylConvexBalance.RealGaps

namespace YiboGaoWeylConvexBalance.Gaps.System

/-! Sorting by an invariant inner product. At a maximizer every
allowed simple step has nonnegative gap. -/

open Finset
noncomputable section
open Classical

variable {B W : Type} [Group W] [Fintype B] [Fintype W] {M : CoxeterMatrix B}
  (A : System M) (cs : CoxeterSystem M W)

def dot (x y : B → ℝ) : ℝ :=
  ∑ w : W, ∑ i, A.turn cs w x i * A.turn cs w y i

lemma dot_symm (x y : B → ℝ) : A.dot cs x y = A.dot cs y x := by
  simp only [dot,mul_comm]

lemma dot_add (x y z : B → ℝ) :
    A.dot cs (x+y) z = A.dot cs x z + A.dot cs y z := by
  simp only [dot,turn_add,Pi.add_apply,add_mul,sum_add_distrib]

lemma dot_smul (t : ℝ) (x y : B → ℝ) :
    A.dot cs (t • x) y = t * A.dot cs x y := by
  simp only [dot,turn_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

lemma invariant (v : W) (x y : B → ℝ) :
    A.dot cs (A.turn cs v x) (A.turn cs v y) = A.dot cs x y := by
  unfold dot
  apply Fintype.sum_equiv (Equiv.mulLeft v)
  intro w
  simp only [← A.turn_mul]
  <;> rfl

def delta (j : B) : B → ℝ := fun i => A.t j i

lemma delta_pos (j : B) : 0 < A.dot cs (A.delta j) (A.delta j) := by
  apply sum_pos' (fun w _ => sum_nonneg fun i _ => mul_self_nonneg _)
  refine ⟨1,mem_univ _,?_⟩
  apply sum_pos' (fun i _ => mul_self_nonneg _)
  refine ⟨j,mem_univ _,?_⟩
  norm_num [delta,A.diag]

lemma reflect (x : B → ℝ) (j : B) :
    A.turn cs (cs.simple j) x = x + x j • A.delta j := by
  funext i
  simp [turn_simple,delta,mul_comm]

lemma price (j : B) : A.dot cs (A.delta j) 1 < 0 := by
  have inv := A.invariant cs (cs.simple j) 1 1
  rw [A.reflect,Pi.one_apply,one_smul,A.dot_add,A.dot_symm cs 1 (1 + _),
    A.dot_add,A.dot_symm cs (A.delta j) (1 + _),A.dot_add,A.dot_symm cs 1 (A.delta j)] at inv
  linarith [A.delta_pos cs j]

lemma local_sign {x : B → ℝ} {j : B}
    (h : A.dot cs (A.turn cs (cs.simple j) x) 1 ≤ A.dot cs x 1) : 0 ≤ x j := by
  rw [A.reflect,A.dot_add,A.dot_smul] at h
  by_contra! e
  linarith [mul_pos_of_neg_of_neg e (A.price cs j)]

end

end YiboGaoWeylConvexBalance.Gaps.System
