import Conjectures.YuanParriloTrace
import Conjectures.YuanParriloBlocks

/-! Doubling: in the four-block Wick expansion every unbarred argument
has covariance one with every barred argument. This computes the fourth
trace directly; no change of Gaussian coordinates is needed. -/
open Finset ComplexConjugate Module
open scoped InnerProductSpace Matrix
noncomputable section
namespace YuanParriloPermanentSphere

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] {N k : ℕ}

def copies (v : I → E) (k : ℕ) (i : I × Fin k) := v i.1

def gramMoment (v : I → E) (k : ℕ) := ‖(gram (copies v k)).permanent‖

omit [DecidableEq I] in
lemma copies_eval (v : I → E) (k : ℕ) (x : E) :
    prodForm (copies v k) x = prodForm v x ^ k := by
  simp [prodForm, copies, Fintype.prod_prod_type, prod_pow]

variable [FiniteDimensional ℂ E]

lemma Rule.integrate (Q : Rule N) (b : OrthonormalBasis D ℂ E) (v : I → E)
    (hk : Fintype.card I * k ≤ N) :
    ∑ x : D → Q.S, Q.wt x * (‖prodForm v (Q.point b x)‖^2)^k = gramMoment v k := by
  apply Complex.ofReal_injective
  unfold gramMoment
  rw [← permanent_real, ← Q.moment_gram b (by simpa using hk) (copies v k)]
  simp only [copies_eval, norm_pow, ← pow_mul, Nat.mul_comm k 2]

lemma moment_one (v : I → E) : gramMoment v 1 = ‖(gram v).permanent‖ := by
  obtain ⟨Q⟩ := rule_exists (Fintype.card I)
  let b := stdOrthonormalBasis ℂ E
  rw [← Q.integrate b v (by simp)]
  simp only [pow_one]
  apply Complex.ofReal_injective
  rw [← permanent_real, Q.moment_gram b le_rfl]

namespace Rule
variable (Q : Rule N)
omit [FiniteDimensional ℂ E] in
private lemma splitSum {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (F : (U ⊕ V → Q.S) → ℂ) :
    ∑ z : U ⊕ V → Q.S, (Q.wt z : ℂ) * F z =
      ∑ x : U → Q.S, ∑ y : V → Q.S,
        ((Q.wt x : ℂ) * Q.wt y) * F (Sum.elim x y) := by
  rw [← (Equiv.sumArrowEquivProdArrow U V Q.S).symm.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  change (Q.wt (Sum.elim x y) : ℂ) * F (Sum.elim x y) = _
  simp [wt, Fintype.prod_sum_type]

private def two (b : OrthonormalBasis D ℂ E) (v : I → E)
    (x y : D → Q.S) := prodForm v (Q.point b x + Q.point b y)

omit [FiniteDimensional ℂ E] in
private lemma second (b : OrthonormalBasis D ℂ E) (v : I → E) (hn : Fintype.card I ≤ N) :
    ∑ x : D → Q.S, ∑ y : D → Q.S,
      ((Q.wt x : ℂ) * Q.wt y) * (Q.two b v x y * conj (Q.two b v x y)) =
      (2:ℂ)^Fintype.card I * (gram v).permanent := by
  let a (i : I) (d : D) := ⟪v i,b d⟫_ℂ
  let A (i) := Sum.elim (a i) (a i)
  have he (x y : D → Q.S) :
      ∏ i, ∑ d, A i d * Q.Z (Sum.elim x y d) = Q.two b v x y := by
    simp only [A, a, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, two, prodForm,
      inner_add_right, point_eval]
  have hm : (Matrix.of fun i j => ∑ d, A i d * conj (A j d)) =
      (2 : ℂ) • gram v := by
    ext i j
    simp [A, a, gram, cross, Fintype.sum_sum_type, b.sum_inner_mul_inner, two_mul]
  have h := Q.wick hn A A
  rw [Q.splitSum, hm, Matrix.permanent_smul] at h
  simp only [he] at h
  exact h

omit [DecidableEq D] in
private lemma wt_pair (x y : D → Q.S) :
    (Q.wt (Sum.elim x y) : ℂ) = (Q.wt x : ℂ) * Q.wt y := by
  simp [wt, Fintype.prod_sum_type]

private lemma fourSum (F : ((D ⊕ D) ⊕ (D ⊕ D) → Q.S) → ℂ) :
    ∑ z, (Q.wt z : ℂ) * F z =
      ∑ x : D → Q.S, ∑ y : D → Q.S, ∑ u : D → Q.S, ∑ v : D → Q.S,
        ((Q.wt x : ℂ) * Q.wt y * (Q.wt u * Q.wt v)) *
          F (Sum.elim (Sum.elim x y) (Sum.elim u v)) := by
  let e := (Equiv.sumArrowEquivProdArrow D D Q.S).symm
  rw [Q.splitSum, ← e.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [← e.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
    change ((Q.wt (Sum.elim x y) : ℂ) * Q.wt (Sum.elim u v)) * _ = _
    rw [Q.wt_pair, Q.wt_pair]
    rfl

omit [FiniteDimensional ℂ E] in
private lemma fourth (b : OrthonormalBasis D ℂ E) (w : I → E)
    (hn : Fintype.card I + Fintype.card I ≤ N) :
    ∑ x : D → Q.S, ∑ y : D → Q.S, ∑ u : D → Q.S, ∑ v : D → Q.S,
      ((Q.wt x : ℂ) * Q.wt y * (Q.wt u * Q.wt v)) *
      ((Q.two b w x y * Q.two b w u v) * conj (Q.two b w x v * Q.two b w u y)) =
      (gram (Sum.elim w w)).permanent := by
  let a (i : I) (d : D) := ⟪w i,b d⟫_ℂ
  let o := fun _ : D => (0:ℂ)
  let A := Sum.elim (fun i => Sum.elim (Sum.elim (a i) (a i)) (Sum.elim o o))
    (fun i => Sum.elim (Sum.elim o o) (Sum.elim (a i) (a i)))
  let B := Sum.elim (fun i => Sum.elim (Sum.elim (a i) o) (Sum.elim o (a i)))
    (fun i => Sum.elim (Sum.elim o (a i)) (Sum.elim (a i) o))
  have hm : (Matrix.of fun i j => ∑ d, A i d * conj (B j d)) =
      gram (Sum.elim w w) := by
    ext i j
    cases i <;> cases j <;> simp [A,B,a,o,gram,cross,Fintype.sum_sum_type,b.sum_inner_mul_inner]
  have h := Q.wick (by simpa using hn) A B
  rw [Q.fourSum, hm] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp [A,B,a,o,Fintype.prod_sum_type,Fintype.sum_sum_type,two,prodForm,inner_add_right,
    point_eval, add_comm]

end Rule

theorem moment_double (v : I → E) (k : ℕ) :
    ((2:ℝ)^(Fintype.card I * k) * gramMoment v k)^2 ≤
      ((k+1:ℕ) : ℝ)^Fintype.card I * gramMoment v (2*k) := by
  classical
  let w := copies v k
  let n := Fintype.card I * k
  obtain ⟨Q⟩ := rule_exists (n+n)
  let b := stdOrthonormalBasis ℂ E
  let S := Fin (finrank ℂ E) → Q.S
  let a (i : I) (x : S) := ⟪v i,Q.point b x⟫_ℂ
  let f := Q.two b w
  let M := kernel Q.wt f
  have hc : Fintype.card (I × Fin k) = n := by simp [n]
  have hr : M.rank ≤ (k+1)^Fintype.card I := by
    have e : f = fun x y => (∏ i, (a i x + a i y))^k := by
      funext x y
      unfold f Rule.two w
      rw [copies_eval]
      simp only [prodForm, inner_add_right, a]
    unfold M; rw [e]
    exact rank_kernel _ _ _
  have ht := trace_bound (Matrix.isHermitian_mul_conjTranspose_self M)
    ((M.rank_mul_le_left _).trans hr)
  have he2 : (M * Mᴴ).trace = ((2^n * gramMoment v k : ℝ) : ℂ) := by
    rw [trace_two Q.wt Q.wt_nonneg f, Q.second b w (by omega), hc]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, gramMoment,
      ← permanent_real, w]
  have he4 : ((M * Mᴴ)^2).trace = (gramMoment v (2*k) : ℂ) := by
    rw [trace_four Q.wt Q.wt_nonneg f, Q.fourth b w (by omega), ← Q.integrate b v
      (show Fintype.card I * (2*k) ≤ n+n by unfold n; nlinarith),
      ← Q.moment_gram b (by simp only [Fintype.card_sum, hc, le_refl]) (Sum.elim w w)]
    congr 1
    apply sum_congr rfl
    intro x _
    have ep (y : E) : prodForm (Sum.elim w w) y = prodForm v y ^ k * prodForm v y ^ k := by
      rw [← copies_eval v k]
      simp [prodForm, w, Fintype.prod_sum_type]
    rw [ep, norm_mul, norm_pow, pow_mul]
    ring
  rw [he2, he4, Complex.ofReal_re, Complex.ofReal_re, Nat.cast_pow] at ht
  exact ht

end YuanParriloPermanentSphere

