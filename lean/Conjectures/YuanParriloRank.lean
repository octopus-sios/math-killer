import Conjectures.YuanParriloBanach
import Conjectures.YuanParriloWick
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.MeanInequalities
open Finset ComplexConjugate Module
open scoped InnerProductSpace Nat

/-! One open leg saves a rising-factorial factor. Integrating out the other
legs takes only finite sums, including in singular Gram spans. -/
noncomputable section
namespace YuanParriloPermanentSphere

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] {N q : ℕ}

namespace Rule
variable (Q : Rule N) (b : OrthonormalBasis D ℂ E)

def point (x : D → Q.S) := b.repr.symm (WithLp.toLp 2 fun d => Q.Z (x d))

omit [DecidableEq D] in
lemma point_eval (v : E) (x : D → Q.S) :
    ⟪v, Q.point b x⟫_ℂ = ∑ d, ⟪v, b d⟫_ℂ * Q.Z (x d) := by
  rw [← b.sum_inner_mul_inner v]
  simp [← b.repr_apply_apply, point]

lemma point_radial (h : q ≤ N) :
    ∑ x : D → Q.S, Q.wt x * ‖Q.point b x‖^(2*q) =
      ((Fintype.card D).ascFactorial q : ℝ) := by
  simpa only [point, LinearIsometryEquiv.norm_map, pow_mul,
    PiLp.norm_sq_eq_of_L2, WithLp.ofLp_toLp] using Q.radius q h D

lemma mixed (h : Fintype.card I ≤ N) (v w : I → E) :
    ∑ x : D → Q.S, (Q.wt x : ℂ) * (prodForm v (Q.point b x) *
      conj (prodForm w (Q.point b x))) = (cross v w).permanent := by
  simp only [prodForm, point_eval]
  rw [Q.wick h (fun i d => ⟪v i,b d⟫_ℂ) (fun i d => ⟪w i,b d⟫_ℂ)]
  simp_rw [inner_conj_symm, b.sum_inner_mul_inner]
  rfl

lemma moment_gram (h : Fintype.card I ≤ N) (v : I → E) :
    ((∑ x : D → Q.S, Q.wt x * ‖prodForm v (Q.point b x)‖^2 : ℝ) : ℂ) =
      (gram v).permanent := by
  rw [← Q.mixed b h v v]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end Rule

theorem permanent_real [FiniteDimensional ℂ E] (v : I → E) :
    (gram v).permanent = (‖(gram v).permanent‖ : ℂ) := by
  obtain ⟨Q⟩ := rule_exists (Fintype.card I)
  rw [← Q.moment_gram (stdOrthonormalBasis ℂ E) le_rfl v, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun x _ => mul_nonneg (Q.wt_nonneg _) (sq_nonneg _))]

private def tailV (v : Fin (q+1) → E) (σ : Equiv.Perm (Fin (q+1))) (i : Fin q) :=
  v (σ i.succ)

private def grad (v : Fin (q+1) → E) (x : E) :=
  ∑ σ : Equiv.Perm (Fin (q+1)), conj (prodForm (tailV v σ) x) • v (σ 0)

private lemma grad_inner (v : Fin (q+1) → E) (x y : E) :
    ⟪grad v x, y⟫_ℂ = (cross v (Fin.cons y (fun _ => x))).permanent := by
  rw [grad, sum_inner, Matrix.permanent]
  apply sum_congr rfl
  intro σ _
  rw [Fin.prod_univ_succ]
  simp [inner_smul_left, prodForm, tailV, cross, mul_comm]

private def liftP (ρ : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (q+1)) where
  toFun := Fin.cons 0 fun i => (ρ i).succ
  invFun := Fin.cons 0 fun i => (ρ.symm i).succ
  left_inv := by intro i; cases i using Fin.cases <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

private lemma permSum (v : Fin (q+1) → E) (τ : Equiv.Perm (Fin (q+1))) :
    ∑ σ : Equiv.Perm (Fin (q+1)), ⟪v (σ 0), v (τ 0)⟫_ℂ *
      (cross (tailV v σ) (tailV v τ)).permanent = (q ! : ℂ) * (gram v).permanent := by
  simp only [Matrix.permanent, mul_sum]
  rw [sum_comm]
  have aux (ρ : Equiv.Perm (Fin q)) :
      ∑ σ : Equiv.Perm (Fin (q+1)), ⟪v (σ 0), v (τ 0)⟫_ℂ *
        (∏ i, (cross (tailV v σ) (tailV v τ)) (ρ i) i) = (gram v).permanent := by
    unfold Matrix.permanent
    apply Fintype.sum_equiv (Equiv.mulRight (liftP ρ * τ⁻¹))
    intro σ
    rw [← Equiv.prod_comp τ, Fin.prod_univ_succ]
    simp [gram, cross, tailV, Equiv.Perm.mul_apply, liftP]
  simp_rw [aux]
  simp [Fintype.card_perm, Matrix.permanent, mul_sum]

variable [FiniteDimensional ℂ E]

private lemma grad_moment (Q : Rule q) (b : OrthonormalBasis D ℂ E) (v : Fin (q+1) → E) :
    ∑ x : D → Q.S, Q.wt x * ‖grad v (Q.point b x)‖^2 =
      ((q+1)! : ℝ) * (q ! : ℝ) * ‖(gram v).permanent‖ := by
  apply Complex.ofReal_injective
  have hi (x : E) : (‖x‖ : ℂ)^2 = ⟪x,x⟫_ℂ := (inner_self_eq_norm_sq_to_K x).symm
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, hi]
  rw [← permanent_real v]
  simp only [grad, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_star, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ τ : Equiv.Perm (Fin (q+1)), ∑ σ : Equiv.Perm (Fin (q+1)),
        ⟪v (σ 0), v (τ 0)⟫_ℂ * (cross (tailV v σ) (tailV v τ)).permanent := by
      apply sum_congr rfl
      intro τ _
      rw [sum_comm]
      apply sum_congr rfl
      intro σ _
      rw [← Q.mixed b (Fintype.card_fin _).le, mul_sum]
      apply sum_congr rfl
      intro x _
      simp only [starRingEnd_apply]
      ring
    _ = _ := by simp [permSum, Fintype.card_perm, mul_assoc]


variable [Nontrivial E]

private lemma polar_grad (v : Fin (q+1) → E) (x : E) :
    ((q+1 : ℕ) : ℝ)^(q+1) * ‖grad v x‖^2 ≤
      ((q+1)! : ℝ)^2 * sphereR v * ‖x‖^(2*q) := by
  obtain ⟨u,hu,he⟩ : ∃ u : E, ‖u‖ = 1 ∧ x = (‖x‖ : ℂ) • u := by
    by_cases h : x = 0
    · obtain ⟨u,hu⟩ := exists_norm_eq E (show (0:ℝ) ≤ 1 by norm_num)
      exact ⟨u,hu,by simp [h]⟩
    exact rescale x h
  have eg : grad v x = conj ((‖x‖ : ℂ)^q) • grad v u := by
    conv_lhs => rw [he]
    simp only [grad, prodForm_smul, smul_sum, mul_smul, map_mul, Fintype.card_fin]
  rw [eg, norm_smul, RCLike.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), mul_pow, ← pow_mul, Nat.mul_comm q 2, mul_left_comm,
    mul_comm (‖x‖ ^ (2*q))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  by_cases h : grad v u = 0
  · rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg (sq_nonneg _) (sphereR_nonneg _)
  obtain ⟨y,hy,ey⟩ := rescale _ h
  have hm : ‖(cross v (Fin.cons y fun _ => u)).permanent‖ = ‖grad v u‖ := by
    rw [← grad_inner]
    conv_lhs => rw [ey, inner_smul_left, inner_self_eq_norm_sq_to_K, hy]
    simp
  have hb := banach_sq v (Fin.cons y fun _ => u)
    (by intro i; cases i using Fin.cases <;> simp [hu,hy])
  simpa only [Fintype.card_fin, hm] using hb

theorem dimension_bound (v : Fin (q+1) → E) :
    ((q+1 : ℕ) : ℝ)^q * ‖(gram v).permanent‖ ≤
      ((finrank ℂ E).ascFactorial q : ℝ) * sphereR v := by
  obtain ⟨Q⟩ := rule_exists q
  let b := stdOrthonormalBasis ℂ E
  have hb := sum_le_sum (s := univ) (fun x (_ : x ∈ univ) =>
    mul_le_mul_of_nonneg_left (polar_grad v (Q.point b x)) (Q.wt_nonneg x))
  simp_rw [mul_left_comm (Q.wt _) _ (_ ^ _), ← mul_sum] at hb
  rw [grad_moment, Q.point_radial b le_rfl, Fintype.card_fin] at hb
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < ((q+1)! : ℝ)^2 by positivity)
  rw [pow_succ] at hb
  convert hb using 1
  · rw [Nat.factorial_succ]
    push_cast
    ring
  · ring

omit [Nontrivial E] [FiniteDimensional ℂ E] in
lemma gram_rank (v : I → E) :
    (gram v).rank = finrank ℂ (Submodule.span ℂ (Set.range v)) := by
  let L := Matrix.toLin' (gram v)
  let M := Fintype.linearCombination ℂ v
  have he : LinearMap.ker L = LinearMap.ker M := by
    ext x
    simp only [LinearMap.mem_ker, L, M, Matrix.toLin'_apply, Fintype.linearCombination_apply]
    constructor
    · intro h
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [← Matrix.star_dotProduct_gram_mulVec]
      change (Matrix.gram ℂ v).mulVec x = 0 at h
      rw [h, dotProduct_zero]
    · intro h
      ext i
      simpa [inner_sum, inner_smul_right, mul_comm, Matrix.mulVec, dotProduct, gram, cross]
        using congrArg (fun z => ⟪v i,z⟫_ℂ) h
  have hl := L.finrank_range_add_finrank_ker
  rw [he, ← M.finrank_range_add_finrank_ker] at hl
  rw [← Fintype.range_linearCombination]
  exact Nat.add_right_cancel hl

omit [FiniteDimensional ℂ E] [Nontrivial E] in
lemma gram_zero_column (v : I → E) (i : I) (hi : v i = 0) : (gram v).permanent = 0 := by
  exact sum_eq_zero fun σ _ => prod_eq_zero (mem_univ i) (by simp [gram,cross,hi])

/-- Rank-sensitive inequality without ratios, valid also at zero. -/
theorem rank_bound (v : Fin (q+1) → E) :
    ((q+1 : ℕ) : ℝ)^q * ‖(gram v).permanent‖ ≤
      ((gram v).rank.ascFactorial q : ℝ) * sphereR v := by
  by_cases h : v 0 = 0
  · rw [gram_zero_column v _ h, norm_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (sphereR_nonneg _)
  let S := Submodule.span ℂ (Set.range v)
  let w (i) : S := ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  let _ : Nontrivial S := ⟨w 0,0,fun e => h (congrArg Subtype.val e)⟩
  have hr : sphereR w ≤ sphereR v := by
    obtain ⟨x,hx,he⟩ := (sphereR_max w).1
    rw [← he]
    exact (sphereR_max v).2 ⟨x.val,hx,rfl⟩
  rw [gram_rank]
  exact (dimension_bound w).trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))

theorem permanent_rank (v : Fin (q+1) → E)
    (h : (gram v).rank.ascFactorial q ≤ (q+1)^q) :
    ‖(gram v).permanent‖ ≤ sphereR v := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((q+1:ℕ) : ℝ)^q by positivity)
  exact (rank_bound v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sphereR_nonneg _))

lemma rising_le (d q : ℕ) (h : 2*d ≤ q+1+2) :
    d.ascFactorial q ≤ (q+1)^q := by
  by_cases hq : q = 0
  · simp [hq]
  have hg := Real.geom_mean_le_arith_mean (range q) (fun _ => 1)
    (fun i => (d : ℝ)+i) (by intros; norm_num) (by simp; omega) (by intros; positivity)
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Real.rpow_one, one_mul,
    sum_add_distrib] at hg
  have hu : (∑ i ∈ range q, (i : ℝ))*2 = (q:ℝ)*((q-1:ℕ):ℝ) := by
    simpa using congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two q)
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hu
  have hm : (∏ i ∈ range q, ((d : ℝ)+i))^((q:ℝ)⁻¹) ≤ q + 1 := by
    apply hg.trans
    rw [div_le_iff₀ (by positivity)]
    have hd : (2:ℝ)*d ≤ q+1+2 := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  have hp : (0 : ℝ) ≤ ∏ i ∈ range q, ((d : ℝ)+i) := prod_nonneg fun _ _ => by positivity
  have hb := pow_le_pow_left₀ (Real.rpow_nonneg hp _) hm q
  rw [Real.rpow_inv_natCast_pow hp hq] at hb
  rw [Nat.ascFactorial_eq_prod_range]
  exact_mod_cast hb

theorem permanent_twice_rank (v : Fin (q+1) → E) (h : 2*(gram v).rank ≤ q+1+2) :
    ‖(gram v).permanent‖ ≤ sphereR v := permanent_rank v (rising_le _ _ h)

end YuanParriloPermanentSphere
