import Conjectures.YiboGaoWeylConvexBalance.Inversions

namespace YiboGaoWeylConvexBalance.Gaps

/-! Integer simple-root gaps in types A, B and D.
Firing a wall reflects an entire vector of gaps. This gives
coordinates on actual group elements, not on word choices. -/

open CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

structure System (M : CoxeterMatrix B) where
  t : B → B → ℤ
  diag : ∀ i, t i i = -2
  bonds : ∀ i j, i ≠ j →
    (M i j = 2 ∧ t i j = 0 ∧ t j i = 0) ∨
    (M i j = 3 ∧ t i j = 1 ∧ t j i = 1) ∨
    (M i j = 4 ∧ ((t i j = 1 ∧ t j i = 2) ∨ (t i j = 2 ∧ t j i = 1)))

namespace System

variable (A : System M)

def fire (i : B) : Function.End (B → ℤ) := fun x j => x j + A.t i j * x i

set_option maxHeartbeats 600000 in
private lemma relations : M.IsLiftable A.fire := by
  intro i j
  by_cases e : i = j
  · subst j
    rw [M.diagonal,pow_one]
    funext x k
    change A.fire i (A.fire i x) k = x k
    simp only [fire,A.diag]
    ring
  rcases A.bonds i j e with ⟨h,f,g⟩|⟨h,f,g⟩|⟨h,⟨f,g⟩|⟨f,g⟩⟩
  · rw [h,pow_two]
    funext x k
    change A.fire i (A.fire j (A.fire i (A.fire j (x)))) k = x k
    simp only [fire,A.diag,f,g]
    ring
  · rw [h,pow_succ,pow_two]
    funext x k
    change A.fire i (A.fire j (A.fire i (A.fire j (A.fire i (A.fire j (x)))))) k = x k
    simp only [fire,A.diag,f,g]
    ring
  · rw [h,pow_succ,pow_succ,pow_two]
    funext x k
    change A.fire i (A.fire j (A.fire i (A.fire j (A.fire i (A.fire j (A.fire i (A.fire j (x)))))))) k = x k
    simp only [fire,A.diag,f,g]
    ring
  · rw [h,pow_succ,pow_succ,pow_two]
    funext x k
    change A.fire i (A.fire j (A.fire i (A.fire j (A.fire i (A.fire j (A.fire i (A.fire j (x)))))))) k = x k
    simp only [fire,A.diag,f,g]
    ring

variable (cs : CoxeterSystem M W)

noncomputable def gap (b : B → ℤ) (w : W) : B → ℤ :=
  (cs.lift ⟨A.fire,A.relations⟩ w⁻¹) b

@[simp] lemma gap_one (b : B → ℤ) (i : B) : A.gap cs b 1 i = b i := by
  rw [gap,inv_one,map_one]
  rfl

lemma update (b : B → ℤ) (w : W) (j i : B) :
    A.gap cs b (w * cs.simple j) i = A.gap cs b w i + A.t j i * A.gap cs b w j := by
  unfold gap
  rw [mul_inv_rev,cs.inv_simple,map_mul,cs.lift_apply_simple A.relations]
  rfl

lemma neg (b : B → ℤ) (w : W) (i : B) :
    A.gap cs b (w * cs.simple i) i = -A.gap cs b w i := by
  rw [A.update,A.diag]
  ring

end System

end YiboGaoWeylConvexBalance.Gaps
