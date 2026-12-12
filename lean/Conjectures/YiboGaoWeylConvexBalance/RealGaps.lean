import Conjectures.YiboGaoWeylConvexBalance.Sign
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace YiboGaoWeylConvexBalance.Gaps.System

/-! Real action in gap coordinates. It is defined by the
integer columns already constructed from the Coxeter presentation. -/

open Finset CoxeterSystem
noncomputable section
open Classical

variable {B W : Type} [Group W] [Fintype B] {M : CoxeterMatrix B}
  (A : System M) (cs : CoxeterSystem M W)

private def basis (j : B) : B → ℤ := fun i => if i = j then 1 else 0

def turn (w : W) (x : B → ℝ) (i : B) : ℝ :=
  ∑ j, (A.gap cs (basis j) w i : ℝ) * x j

@[simp] theorem turn_one (x : B → ℝ) : A.turn cs 1 x = x := by
  ext i
  simp [turn,basis]

lemma turn_step (w : W) (x : B → ℝ) (j i : B) :
    A.turn cs (w * cs.simple j) x i = A.turn cs w x i + A.t j i * A.turn cs w x j := by
  simp only [turn,update,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,sum_add_distrib,mul_sum]

lemma turn_simple (x : B → ℝ) (j i : B) :
    A.turn cs (cs.simple j) x i = x i + A.t j i * x j := by
  simpa using A.turn_step cs 1 x j i

lemma turn_mul (u v : W) (x : B → ℝ) :
    A.turn cs (u*v) x = A.turn cs v (A.turn cs u x) := by
  induction v using cs.simple_induction_right with
  | one => simp
  | mul_simple_right w i ih =>
    funext j
    rw [← mul_assoc,turn_step,turn_step,ih]

lemma turn_int (b : B → ℤ) (w : W) (i : B) :
    A.turn cs w (fun j => (b j : ℝ)) i = A.gap cs b w i := by
  induction w using cs.simple_induction_right generalizing i with
  | one => simp
  | mul_simple_right w j ih =>
    rw [turn_step,ih,ih,A.update,Int.cast_add,Int.cast_mul]

lemma turn_add (x y : B → ℝ) (w : W) :
    A.turn cs w (x+y) = A.turn cs w x + A.turn cs w y := by
  funext i; simp [turn,mul_add,sum_add_distrib]

lemma turn_smul (t : ℝ) (x : B → ℝ) (w : W) :
    A.turn cs w (t • x) = t • A.turn cs w x := by
  funext i; simp [turn,mul_left_comm t,mul_sum]

lemma turn_mix (a b : ℝ) (x y : B → ℝ) (w : W) (i : B) :
    A.turn cs w (a • x + b • y) i = a * A.turn cs w x i + b * A.turn cs w y i := by
  rw [A.turn_add,A.turn_smul,A.turn_smul]
  rfl

private lemma column (w : W) (i j : B) (h : ¬cs.IsRightDescent w i) :
    0 ≤ A.gap cs (basis j) w i := by
  have up := (cs.length_mul_simple w i).resolve_right (fun v =>
    h (cs.isRightDescent_iff.mpr v))
  let b : B → ℤ := fun _ => 1
  let k := A.gap cs b w i
  have pos : 1 ≤ k := A.positive cs (fun _ => le_rfl) _ _ up
  let y (a : B) := b a + k * basis j a
  have hb (a) : 1 ≤ y a := by
    unfold y b basis; split <;> simp <;> omega
  have z (u : W) (a : B) :
      A.gap cs y u a = A.gap cs b u a + k * A.gap cs (basis j) u a := by
    induction u using cs.simple_induction_right generalizing a with
    | one => simp [y]
    | mul_simple_right v t ih => rw [A.update,A.update,A.update,ih,ih]; ring
  have p := A.positive cs hb w i up
  rw [z] at p
  change 1 ≤ k + k * _ at p
  by_contra! no
  have := mul_le_mul_of_nonneg_left (show A.gap cs (basis j) w i ≤ -1 by omega)
    (show 0 ≤ k by omega)
  linarith

lemma turn_pos {x : B → ℝ} (p : ∀ i, 0 ≤ x i) {w : W} {i : B}
    (h : ¬cs.IsRightDescent w i) : 0 ≤ A.turn cs w x i :=
  sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast A.column cs w i j h) (p j)

lemma turn_neg {x : B → ℝ} (p : ∀ i, 0 ≤ x i) {w : W} {i : B}
    (h : cs.IsRightDescent w i) : A.turn cs w x i ≤ 0 := by
  have g : ¬cs.IsRightDescent (w * cs.simple i) i := by
    unfold IsRightDescent at *
    rw [cs.simple_mul_simple_cancel_right]
    omega
  have l := A.turn_pos cs p g
  rw [turn_step,A.diag] at l
  norm_num at l
  linarith

end

end YiboGaoWeylConvexBalance.Gaps.System
