import Conjectures.YiboGaoWeylConvexBalance.DualExample
import Conjectures.YiboGaoWeylConvexBalance.RealGaps

namespace YiboGaoWeylConvexBalance.DualExample

/-! The orientation counterexample is in a finite group.
The integral orbit of the all-ones vector is bounded by an
invariant quadratic form. Its stabilizer is trivial by the
descent sign theorem. -/

open Gaps Cuts

private def star : Gaps.System D where
  t := !![-2,1,0,0; 1,-2,1,1; 0,1,-2,0; 0,1,0,-2]
  diag := by decide
  bonds := by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel

private def square (x : Fin 4 → ℤ) :=
  x 0 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + (2*x 1 + x 0 + x 2 + x 3)^2

variable {W : Type} [Group W] (cs : CoxeterSystem D W)

private lemma norm (w : W) : square (star.gap cs 1 w) = 28 := by
  induction w using cs.simple_induction_right with
  | one => norm_num [square]
  | mul_simple_right w i ih =>
    refine Eq.trans ?_ ih
    unfold square
    simp only [System.update]
    fin_cases i <;> norm_num [star] <;> ring

private lemma small {x : Fin 4 → ℤ} (h : square x = 28) (i : Fin 4) :
    -12 ≤ x i ∧ x i ≤ 12 := by
  let a := 2*x 1 + x 0 + x 2 + x 3
  change x 0 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + a ^ 2 = 28 at h
  have b (z : ℤ) (u : z ^ 2 ≤ 28) : -6 ≤ z ∧ z ≤ 6 := by
    constructor <;> by_contra! p <;> nlinarith
  have u := sq_nonneg (x 0)
  have v := sq_nonneg (x 2)
  have t := sq_nonneg (x 3)
  have l := sq_nonneg a
  have b0 := b (x 0) (by linarith)
  have b2 := b (x 2) (by linarith)
  have b3 := b (x 3) (by linarith)
  have ba := b a (by linarith)
  unfold a at ba
  fin_cases i <;> norm_num <;> omega

private lemma inj : Function.Injective (star.gap cs 1) := by
  intro u v eq
  have g : star.turn cs (u*v⁻¹) 1 = 1 := by
    have e : star.turn cs u 1 = star.turn cs v 1 := by
      funext i
      have t := star.turn_int cs 1 u i
      rw [eq,← star.turn_int] at t
      change star.turn cs u (fun _ => 1) i = star.turn cs v (fun _ => 1) i
      simpa using t
    rw [System.turn_mul,e,← System.turn_mul,mul_inv_cancel,System.turn_one]
  by_contra h
  obtain ⟨i,d⟩ := cs.exists_rightDescent_of_ne_one (mt mul_inv_eq_one.mp h)
  have neg := star.turn_neg cs (x := 1) (fun _ => zero_le_one) d
  rw [g] at neg
  norm_num at neg

include cs in
theorem finite_system : Finite W := by
  let f (w : W) (i : Fin 4) : Fin 25 :=
    ⟨(star.gap cs 1 w i + 12).toNat,by have := small (norm cs w) i; omega⟩
  apply Finite.of_injective f
  intro u v h
  apply inj cs
  funext i
  have g := congrArg Fin.val (congrFun h i)
  dsimp only [f] at g
  have := small (norm cs u) i
  have := small (norm cs v) i
  omega

theorem finite_counterexample :
    Finite D.Group ∧ D.toCoxeterSystem.IsReduced word ∧
    FullyCommutative D.toCoxeterSystem (D.toCoxeterSystem.wordProd word) ∧
    BalanceThird D.toCoxeterSystem (Below D.toCoxeterSystem (D.toCoxeterSystem.wordProd word)) ∧
    ¬ Figures (heap D word) :=
  ⟨finite_system D.toCoxeterSystem,reduced _,fc _,equality _,not_literal⟩

end YiboGaoWeylConvexBalance.DualExample
