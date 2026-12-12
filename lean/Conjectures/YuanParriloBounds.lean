import Conjectures.YuanParriloSmall
import Conjectures.YuanParriloDoubling
import Conjectures.YuanParriloAsymptotic
import Mathlib.Analysis.Matrix.Order

/-! The three upper comparisons from the result. Orders are positive.
The input Gram factorization need not have linearly independent columns. -/
open Finset Module
open scoped InnerProductSpace Matrix Nat
noncomputable section
namespace YuanParriloPermanentSphere

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Nontrivial E] {n q : ℕ}

private lemma asc_le (d m : ℕ) : d.ascFactorial m ≤ (m+d)! := by
  induction m with
  | zero => simp; exact Nat.factorial_pos d
  | succ m ih =>
    rw [Nat.ascFactorial_succ, Nat.succ_add, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma moment_upper (v : Fin (q+1) → E) (k : ℕ) :
    ((((q+1:ℕ) : ℝ)^(q+1))^k * gramMoment v k) ≤
      (((q+1)*k+finrank ℂ E)! : ℝ) * sphereR v ^ k := by
  obtain ⟨Q⟩ := rule_exists ((q+1)*k)
  let b := stdOrthonormalBasis ℂ E
  let c := ((q+1:ℕ) : ℝ)^(q+1)
  have he (x : E) :
      c^k * (‖prodForm v x‖^2)^k ≤ ‖x‖^(2*((q+1)*k)) * sphereR v ^ k := by
    have h := radial_le v x
    rw [Fintype.card_fin] at h
    simpa only [c, mul_pow, pow_mul] using
      pow_le_pow_left₀ (by positivity) h k
  rw [← Q.integrate b v (by simp), mul_sum]
  calc
    _ ≤ (∑ x, Q.wt x * ‖Q.point b x‖^(2*((q+1)*k))) * sphereR v ^ k := by
      rw [sum_mul]
      apply sum_le_sum
      intro x _
      rw [mul_left_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (he _) (Q.wt_nonneg _)
    _ ≤ _ := by
      rw [Q.point_radial b le_rfl, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast asc_le _ _)
        (pow_nonneg (sphereR_nonneg _) _)

theorem permanent_universal (v : Fin (q+1) → E) :
    yuanConstant ^ (q+1) * ‖(gram v).permanent‖ ≤ sphereR v := by
  rw [← moment_one]
  exact dyadic_bound (finrank ℂ E) (q+1) (by omega) (gramMoment v) _ (sphereR_nonneg v)
    (norm_nonneg _) (by simpa only [Fintype.card_fin] using moment_double v) (moment_upper v)

omit [Nontrivial E] in
private lemma cross_sq (v w : Fin n → E) :
    ‖(cross v w).permanent‖^2 ≤ ‖(gram v).permanent‖ * ‖(gram w).permanent‖ := by
  obtain ⟨Q⟩ := rule_exists n
  let b := stdOrthonormalBasis ℂ E
  let g (u : Fin n → E) (x : Fin (finrank ℂ E) → Q.S) :=
    Real.sqrt (Q.wt x) * ‖prodForm u (Q.point b x)‖
  have he (u : Fin n → E) : ∑ x, g u x ^ 2 = ‖(gram u).permanent‖ := by
    apply Complex.ofReal_injective
    simp only [g, mul_pow, Real.sq_sqrt (Q.wt_nonneg _)]
    rw [← permanent_real, Q.moment_gram b (Fintype.card_fin n).le]
  have h : ‖(cross v w).permanent‖ ≤ ∑ x, g v x * g w x := by
    rw [← Q.mixed b (Fintype.card_fin n).le]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro x _
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Q.wt_nonneg _)]
    unfold g
    rw [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _), Real.mul_self_sqrt (Q.wt_nonneg _)]
  rw [← he v, ← he w]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (g v) (g w))

omit [FiniteDimensional ℂ E] [Nontrivial E] in
private lemma repeated (v : Fin n → E) (x : E) :
    (cross v (fun _ => x)).permanent = (n ! : ℂ) * prodForm v x := by
  have hs (σ : Equiv.Perm (Fin n)) :
      ∏ i, ⟪v (σ i), x⟫_ℂ = prodForm v x := Equiv.prod_comp σ (fun i => ⟪v i,x⟫_ℂ)
  simp [Matrix.permanent, cross, hs, Fintype.card_perm, nsmul_eq_mul]

/-- The known lower half of the conjecture, via finite Wick and Cauchy–Schwarz. -/
theorem permanent_lower (v : Fin n → E) :
    (n ! : ℝ) * sphereR v ≤ (n:ℝ)^n * ‖(gram v).permanent‖ := by
  obtain ⟨x,hx,he⟩ := (sphereR_max v).1
  change ‖prodForm v x‖^2 = sphereR v at he
  change ‖x‖^2 = (Fintype.card (Fin n) : ℝ) at hx
  rw [Fintype.card_fin] at hx
  have e : prodForm (fun _ : Fin n => x) x = (n:ℂ)^n := by
    simp [prodForm, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, hx]
  have h := cross_sq v (fun _ => x)
  rw [gram, gram, repeated, repeated, e, norm_mul, norm_mul, norm_pow,
    Complex.norm_natCast, Complex.norm_natCast, mul_pow, he] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n ! : ℝ) by positivity)
  unfold gram
  convert h using 1 <;> ring

open scoped MatrixOrder ComplexOrder in
/-- The factorization used in the statement ranges over exactly the complex HPSD matrices. -/
theorem hpsd_iff_gram (A : Matrix (Fin n) (Fin n) ℂ) :
    A.PosSemidef ↔ ∃ V : Matrix (Fin n) (Fin n) ℂ, A = Vᴴ * V := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self

/-- Matrix formulation. The optimization set and the product are exactly as in
the definition in the source; the permanent is real and nonnegative.
The rank condition uses the rising factorial (including the empty product). -/
theorem yuan_parrilo (V A : Matrix (Fin (q+1)) (Fin (q+1)) ℂ) (h : A = Vᴴ * V) :
    let v := fun i => (WithLp.toLp 2 fun j => V j i : EuclideanSpace ℂ (Fin (q+1)))
    let r := sphereR v
    IsGreatest ((fun x => ∏ i, ‖⟪x,v i⟫_ℂ‖^2) ''
      {x | ‖x‖^2 = ((q+1:ℕ) : ℝ)}) r ∧
    A.permanent = (‖A.permanent‖ : ℂ) ∧
    ((q+1)! : ℝ) * r ≤ ((q+1:ℕ) : ℝ)^(q+1) * ‖A.permanent‖ ∧
    ((q+1:ℕ) : ℝ)^q * ‖A.permanent‖ ≤ (A.rank.ascFactorial q : ℝ) * r ∧
    ((q+1 ≤ 4 ∨ A.rank.ascFactorial q ≤ (q+1)^q ∨
      2*A.rank ≤ q+1+2 ∨ A.rank ≤ 3) → ‖A.permanent‖ ≤ r) ∧
    (5:ℝ)/6 < yuanConstant ∧ yuanConstant^(q+1) * ‖A.permanent‖ ≤ r := by
  intro v r
  have he : A = gram v := by
    rw [h]
    ext i j
    simp [gram,cross,v,Matrix.mul_apply,EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct,mul_comm]
  rw [he]
  refine ⟨?_, permanent_real v, permanent_lower v, rank_bound v, ?_,
    yuanConstant_gt, permanent_universal v⟩
  · have eq : (fun x => ∏ i, ‖⟪x,v i⟫_ℂ‖^2) = fun x => ‖prodForm v x‖^2 := by
      funext x
      simp only [prodForm, norm_prod, ← prod_pow, norm_inner_symm (𝕜 := ℂ) x]
    rw [eq]
    simpa only [Fintype.card_fin] using sphereR_max v
  · rintro (hn|hr|ht|hl)
    · exact permanent_small v hn
    · exact permanent_rank v hr
    · exact permanent_twice_rank v ht
    · exact permanent_low_rank v hl

end YuanParriloPermanentSphere
