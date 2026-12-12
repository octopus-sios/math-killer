import Conjectures.YuanParriloBanach
import Conjectures.YuanParriloPermanentSphere
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Metric Finset ComplexConjugate
open scoped InnerProductSpace Nat

/-! Combining sphere witnesses via maximum modulus, without log singularities. -/
noncomputable section
namespace YuanParriloPermanentSphere

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Nontrivial E] {I : Type} [Fintype I] [Nonempty I]

omit [Nonempty I] in
lemma radial_le (v : I → E) (x : E) :
    (Fintype.card I : ℝ)^Fintype.card I * ‖prodForm v x‖^2 ≤
      (‖x‖^2)^Fintype.card I * sphereR v := by
  obtain ⟨u,hu,he⟩ : ∃ u : E, ‖u‖ = 1 ∧ x = (‖x‖ : ℂ) • u := by
    by_cases h : x = 0
    · obtain ⟨u,hu⟩ := exists_norm_eq E (show (0:ℝ) ≤ 1 by norm_num)
      exact ⟨u,hu,by simp [h]⟩
    exact rescale x h
  conv_lhs => rw [he, prodForm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (unit_le v hu) (by positivity)

private lemma exp_bound (v : I → E) (a b : E)
    (h : ‖a‖^2 + ‖b‖^2 = (Fintype.card I : ℝ)) {z : ℂ} (hz : ‖z‖ = 1) :
    (‖prodForm v (a + z • b)‖ * ‖Complex.exp (-(z * ⟪a,b⟫_ℂ))‖)^2 ≤ sphereR v := by
  let t := (z * ⟪a,b⟫_ℂ).re
  let n := Fintype.card I
  have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have hy : ‖a + z • b‖^2 ≤ n * Real.exp (2*t/n) := by
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, hz, inner_smul_right, one_mul]
    change ‖a‖^2 + 2 * t + ‖b‖^2 ≤ _
    have hl := (div_le_iff₀ hn).mp (show 2*t/n ≤ Real.exp (2*t/n)-1 by
      linarith [Real.add_one_le_exp (2*t/n)])
    change ‖a‖^2 + ‖b‖^2 = (n:ℝ) at h
    linarith
  have hu := (radial_le v (a+z • b)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg _) hy n) (sphereR_nonneg _))
  rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn.ne', mul_assoc] at hu
  have hb := le_of_mul_le_mul_left hu (pow_pos hn n)
  rw [mul_pow, Complex.norm_exp, Complex.neg_re]
  change _ * Real.exp (-t)^2 ≤ _
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_neg, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _), mul_comm (sphereR v)]
  exact hb

lemma combine (v : I → E) (a b : E) (h : ‖a‖^2 + ‖b‖^2 = (Fintype.card I : ℝ))
    (p : I → Prop) [DecidablePred p] :
    (∏ i, if p i then ‖⟪v i,a⟫_ℂ‖ else ‖⟪v i,b⟫_ℂ‖)^2 ≤ sphereR v := by
  let F (i : I) (z : ℂ) := if p i then ⟪v i,a⟫_ℂ + z * ⟪v i,b⟫_ℂ else
    conj ⟪v i,b⟫_ℂ + z * conj ⟪v i,a⟫_ℂ
  let G (z : ℂ) := (∏ i, F i z) * Complex.exp (-(z * ⟪a,b⟫_ℂ))
  have hf (i : I) : Differentiable ℂ (F i) := by
    by_cases hi : p i <;> simp [F, hi] <;> fun_prop
  have hg : Differentiable ℂ G := by unfold G; fun_prop
  have hb : (0:ℂ) ∈ ball (0:ℂ) 1 := by simp
  obtain ⟨z,hz,hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨_,hb⟩ hg.diffContOnCl
  rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
  have he (i : I) : ‖F i z‖ = ‖⟪v i, a + z • b⟫_ℂ‖ := by
    rw [inner_add_right, inner_smul_right]
    unfold F
    split
    · rfl
    · have hzz : z * conj z = 1 := by rw [Complex.mul_conj', hz]; norm_num
      rw [show conj ⟪v i,b⟫_ℂ + z * conj ⟪v i,a⟫_ℂ =
        z * conj (⟪v i,a⟫_ℂ + z * ⟪v i,b⟫_ℂ) by
          rw [map_add, map_mul, mul_add, ← mul_assoc, hzz, one_mul, add_comm]]
      rw [norm_mul, hz, one_mul, Complex.norm_conj]
  have h0 (i : I) : ‖F i 0‖ = if p i then ‖⟪v i,a⟫_ℂ‖ else ‖⟪v i,b⟫_ℂ‖ := by
    by_cases hi : p i <;> simp [F, hi, -inner_conj_symm]
  have hm : ‖G 0‖ ≤ ‖G z‖ := hmax (subset_closure hb)
  have ht := pow_le_pow_left₀ (norm_nonneg _) hm 2
  simp only [G, norm_mul, norm_prod, h0, he, zero_mul, neg_zero, Complex.exp_zero,
    mul_one] at ht
  exact ht.trans (by simpa only [prodForm, norm_prod] using exp_bound v a b h hz)

omit [FiniteDimensional ℂ E] [Nontrivial E] in
lemma pair (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ a : E, ‖a‖^2 = 2 ∧ ‖⟪x,a⟫_ℂ‖ * ‖⟪y,a⟫_ℂ‖ = 1 + ‖⟪x,y⟫_ℂ‖ := by
  obtain ⟨z,hz,he⟩ := Complex.exists_norm_eq_mul_self ⟪x,y⟫_ℂ
  let t := 1 + ‖⟪x,y⟫_ℂ‖
  have ht : 0 < t := by unfold t; positivity
  let w := x + z • y
  have hn : ‖z • y‖ = 1 := by rw [norm_smul,hz,hy,mul_one]
  have hi : ⟪x,z • y⟫_ℂ = (‖⟪x,y⟫_ℂ‖ : ℂ) := by rw [inner_smul_right, he]
  have hw : ‖w‖^2 = 2*t := by
    unfold w t; rw [norm_add_sq (𝕜 := ℂ), hi, hn, hx]; simp; ring
  have hxw : ⟪x,w⟫_ℂ = (t:ℂ) := by
    rw [inner_add_right, hi, inner_self_eq_norm_sq_to_K, hx]; simp [t]
  have hyw : ⟪z • y,w⟫_ℂ = (t:ℂ) := by
    rw [inner_add_right, ← inner_conj_symm, hi, inner_self_eq_norm_sq_to_K, hn]; simp [t,add_comm]
  have hc : ‖((Real.sqrt t : ℂ)⁻¹)‖^2 = t⁻¹ := by
    simp [inv_pow, Real.sq_sqrt ht.le]
  refine ⟨(Real.sqrt t : ℂ)⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, mul_pow, hc, hw]; field_simp
  rw [inner_smul_left] at hyw
  have hy' := congrArg norm hyw
  rw [norm_mul, Complex.norm_conj, hz, one_mul] at hy'
  rw [inner_smul_right, inner_smul_right, norm_mul, norm_mul, hxw, hy', ← sq,
    mul_pow, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  change _ = t
  field_simp

end YuanParriloPermanentSphere
