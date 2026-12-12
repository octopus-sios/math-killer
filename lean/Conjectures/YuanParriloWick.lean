import Conjectures.YuanParriloQuadrature
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
open Finset ComplexConjugate
open scoped Nat

/-! Finite Wick rule: each pair of colourings contributes once for every bijection
between matching colour classes. We use both mixed and radial moments. -/
noncomputable section
namespace YuanParriloPermanentSphere

variable {N : ℕ} {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

private def fiberPerm (f g : I → D) :
    {σ : Equiv.Perm I // f ∘ σ = g} ≃
      (∀ d, {i // g i = d} ≃ {i // f i = d}) where
  toFun σ d := {
    toFun := fun i => ⟨σ.val i, (congrFun σ.property i.val).trans i.property⟩
    invFun := fun j => ⟨σ.val.symm j, by
      rw [← congrFun σ.property (σ.val.symm j), Function.comp_apply, Equiv.apply_symm_apply, j.property]⟩
    left_inv := fun _ => Subtype.ext (Equiv.symm_apply_apply _ _)
    right_inv := fun _ => Subtype.ext (Equiv.apply_symm_apply _ _) }
  invFun e := ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f)), by
      funext i; exact (e (g i) ⟨i,rfl⟩).property⟩
  left_inv := fun _ => Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv := by
    intro e
    funext d
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl

private def count (f : I → D) (d : D) := Fintype.card {i // f i = d}

private lemma count_match (f g : I → D) :
    ∏ d, (if count f d = count g d then ((count f d)! : ℂ) else 0) =
      ∑ σ : Equiv.Perm I, if f ∘ σ = g then (1:ℂ) else 0 := by
  rw [sum_boole, ← Fintype.card_subtype, Fintype.card_congr (fiberPerm f g),
    Fintype.card_pi, Nat.cast_prod]
  apply prod_congr rfl
  intro d _
  unfold count
  split_ifs with he
  · rw [Fintype.card_equiv (Fintype.equivOfCardEq he.symm), he]
  · have h : IsEmpty ({i // g i = d} ≃ {i // f i = d}) :=
      ⟨fun e => he (Fintype.card_congr e.symm)⟩
    rw [Fintype.card_eq_zero_iff.mpr h, Nat.cast_zero]

namespace Rule
variable (Q : Rule N)

/-- Independent samples in the indicated coordinates. -/
def wt (x : D → Q.S) : ℝ := ∏ d, Q.w (x d)

omit [DecidableEq D] in
lemma wt_nonneg (x : D → Q.S) : 0 ≤ Q.wt x := prod_nonneg fun _ _ => Q.hw _

omit [DecidableEq I] in
private lemma regroup (z : D → ℂ) (f : I → D) :
    ∏ i, z (f i) = ∏ d, z d ^ count f d := by
  rw [← Fintype.prod_fiberwise f (fun i => z (f i))]
  apply prod_congr rfl
  intro d _
  unfold count
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact prod_congr rfl fun i _ => congrArg z i.property

omit [DecidableEq I] in
private lemma mono (h : Fintype.card I ≤ N) (f g : I → D) :
    ∑ x : D → Q.S, (Q.wt x : ℂ) *
      ((∏ i, Q.Z (x (f i))) * conj (∏ i, Q.Z (x (g i)))) =
      ∏ d, (if count f d = count g d then ((count f d)! : ℂ) else 0) := by
  have hc (a : I → D) (d : D) : count a d ≤ N := (Fintype.card_subtype_le _).trans h
  simp_rw [← Q.moment _ _ (hc f _) (hc g _)]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [regroup (fun d => Q.Z (x d)) f, regroup (fun d => Q.Z (x d)) g]
  simp only [wt, Complex.ofReal_prod, map_prod, map_pow, prod_mul_distrib]

/-- Joint complex Wick formula, with arbitrary cross-covariances. -/
theorem wick (h : Fintype.card I ≤ N) (A B : I → D → ℂ) :
    ∑ x : D → Q.S, (Q.wt x : ℂ) *
      ((∏ i, ∑ d, A i d * Q.Z (x d)) * conj (∏ i, ∑ d, B i d * Q.Z (x d))) =
      (Matrix.of fun i j => ∑ d, A i d * conj (B j d)).permanent := by
  let C (a : I → D → ℂ) (f : I → D) := ∏ i, a i (f i)
  let Z (x : D → Q.S) (f : I → D) := ∏ i, Q.Z (x (f i))
  have expn (a : I → D → ℂ) (x : D → Q.S) :
      ∏ i, ∑ d, a i d * Q.Z (x d) = ∑ f, C a f * Z x f := by
    rw [Fintype.prod_sum]; simp only [prod_mul_distrib, C, Z]
  simp_rw [expn, map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ f, ∑ g, C A f * conj (C B g) *
          ∑ x : D → Q.S, (Q.wt x : ℂ) * (Z x f * conj (Z x g)) := by
        apply sum_congr rfl
        intro f _
        rw [sum_comm]
        simp only [mul_sum, map_mul]
        apply sum_congr rfl
        intro g _
        apply sum_congr rfl
        intro x _
        ring
    _ = ∑ σ : Equiv.Perm I, ∑ f, C A f * conj (C B (f ∘ σ)) := by
        unfold Z
        simp_rw [Q.mono h, count_match, mul_sum, mul_ite, mul_one, mul_zero]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl
        intro f _
        rw [sum_comm]
        simp
    _ = _ := by
        rw [Matrix.permanent]
        apply sum_congr rfl
        intro σ _
        simp only [Matrix.of_apply, Fintype.prod_sum]
        let e : (I → D) ≃ (I → D) :=
          ⟨fun f => f ∘ σ, fun g => g ∘ σ.symm, by intro f; ext; simp, by intro g; ext; simp⟩
        apply Fintype.sum_equiv e
        intro f
        change C A f * conj (C B (f ∘ σ)) =
          ∏ i, A (σ i) (f (σ i)) * conj (B i (f (σ i)))
        simp only [C, map_prod, prod_mul_distrib, Function.comp_apply, Equiv.prod_comp σ (fun i => A i (f i))]


omit [Fintype D] in
private lemma occ (n : ℕ) (f : Fin n → D) (d : D) :
    (count f d : ℂ) = ∑ i, if f i = d then (1:ℂ) else 0 := by
  rw [sum_boole, count, Fintype.card_subtype]

private lemma consFactor {n : ℕ} (f : Fin n → D) (d : D) :
    ∏ j, ((count (Fin.cons d f) j)! : ℂ) =
      (count f d + 1 : ℂ) * ∏ j, ((count f j)! : ℂ) := by
  have hc (j : D) :
      count (Fin.cons d f) j = (if d = j then 1 else 0) + count f j := by
    apply Nat.cast_injective (R := ℂ)
    simp only [occ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_add,
      apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
  have e (j : D) : ((count (Fin.cons d f) j)! : ℂ) =
      (if d = j then (count f d + 1 : ℂ) else 1) * ((count f j)! : ℂ) := by
    rw [hc]
    by_cases h : d = j
    · subst j; simp [add_comm 1, Nat.factorial_succ]
    · simp [h]
  simp_rw [e, prod_mul_distrib]
  simp

private lemma facSum (n : ℕ) (D : Type) [Fintype D] [DecidableEq D] :
    (∑ f : Fin n → D, ∏ d, ((count f d)! : ℂ)) = ((Fintype.card D).ascFactorial n : ℂ) := by
  induction n with
  | zero => simp [count, Nat.ascFactorial]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => D)).sum_comp, Fintype.sum_prod_type, sum_comm]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, consFactor, ← sum_mul]
    have h (f : Fin n → D) : ∑ d, ((count f d : ℂ) + 1) = (Fintype.card D : ℂ) + n := by
      simp only [sum_add_distrib, occ]
      rw [sum_comm]
      simp [add_comm]
    simp_rw [h, ← mul_sum, ih, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add]

theorem radius (n : ℕ) (hn : n ≤ N) (D : Type) [Fintype D] [DecidableEq D] :
    ∑ x : D → Q.S, Q.wt x * (∑ d, ‖Q.Z (x d)‖^2)^n =
      ((Fintype.card D).ascFactorial n : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  rw [← facSum]
  have e (x : D → Q.S) :
      (∑ d, (‖Q.Z (x d)‖ : ℂ)^2)^n = ∑ f : Fin n → D,
        (∏ i, Q.Z (x (f i))) * conj (∏ i, Q.Z (x (f i))) := by
    simp_rw [map_prod, ← prod_mul_distrib, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
    rw [← Fintype.prod_sum (fun (_ : Fin n) d => (‖Q.Z (x d)‖ : ℂ)^2)]
    simp
  simp_rw [e, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun f _ => by
    simpa using Q.mono (by simpa using hn) f f

end Rule
end YuanParriloPermanentSphere
