import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Finset Function ComplexConjugate Metric
open scoped InnerProductSpace Nat

/-! Banach's diagonal principle in the form needed for the sphere comparison.
Among maximizers, maximize the norm of the sum: any two different entries
can be polarized, contradicting this tie-break. -/
noncomputable section
namespace YuanParriloPermanentSphere

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {I : Type} [Fintype I] [DecidableEq I]

def cross (v y : I → E) := Matrix.of fun i j => ⟪v i, y j⟫_ℂ

abbrev gram (v : I → E) := cross v v

def prodForm (v : I → E) (x : E) := ∏ i, ⟪v i, x⟫_ℂ

/-- The actual squared-modulus objective on the sphere of squared radius n. -/
def sphereR (v : I → E) := sSup ((fun x => ‖prodForm v x‖^2) ''
  sphere (0 : E) (Real.sqrt (Fintype.card I)))

omit [DecidableEq I] in
lemma prodForm_smul (v : I → E) (x : E) (z : ℂ) :
    prodForm v (z • x) = z ^ Fintype.card I * prodForm v x := by
  simp [prodForm, inner_smul_right, prod_mul_distrib]

omit [DecidableEq I] in
lemma sphereR_max [FiniteDimensional ℂ E] [Nontrivial E] (v : I → E) :
    IsGreatest ((fun x => ‖prodForm v x‖^2) ''
      {x | ‖x‖^2 = (Fintype.card I : ℝ)}) (sphereR v) := by
  let _ : ProperSpace E := FiniteDimensional.proper ℂ E
  let r := Real.sqrt (Fintype.card I)
  have he : {x : E | ‖x‖^2 = (Fintype.card I : ℝ)} = sphere (0 : E) r := by
    ext x
    simp [r, ← Real.sqrt_inj (sq_nonneg ‖x‖) (Nat.cast_nonneg (Fintype.card I))]
  rw [he]
  obtain ⟨x, hx⟩ := exists_norm_eq E (Real.sqrt_nonneg (Fintype.card I))
  apply IsCompact.isGreatest_sSup
  · exact (isCompact_sphere _ _).image (by unfold prodForm; fun_prop)
  · exact ⟨_, x, by simpa [r] using hx, rfl⟩

omit [DecidableEq I] in
lemma sphereR_nonneg [FiniteDimensional ℂ E] [Nontrivial E] (v : I → E) :
    0 ≤ sphereR v := by
  obtain ⟨x,-,hx⟩ := (sphereR_max v).1
  exact hx ▸ sq_nonneg _

omit [DecidableEq I] in
lemma unit_le [FiniteDimensional ℂ E] [Nontrivial E] (v : I → E) {x : E} (hx : ‖x‖ = 1) :
    (Fintype.card I : ℝ) ^ Fintype.card I * ‖prodForm v x‖^2 ≤ sphereR v := by
  let c := (Real.sqrt (Fintype.card I) : ℂ)
  have hc : ‖c‖ ^ 2 = (Fintype.card I : ℝ) := by
    simp [c, Real.sq_sqrt]
  have h : ‖c • x‖^2 = (Fintype.card I : ℝ) := by simpa [norm_smul, hx] using hc
  have hp := (sphereR_max v).2 (Set.mem_image_of_mem _ (show c • x ∈
    {x | ‖x‖^2 = (Fintype.card I : ℝ)} from h))
  rw [prodForm_smul, norm_mul, norm_pow, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hc] at hp
  exact hp

private lemma oneSlot (v y : I → E) (i : I) :
    ∃ L : E →ₗ[ℂ] ℂ, ∀ x, (cross v (update y i x)).permanent = L x := by
  refine ⟨∑ σ : Equiv.Perm I, (∏ j ∈ univ.erase i, ⟪v (σ j), y j⟫_ℂ) •
    (innerₛₗ ℂ (v (σ i))), ?_⟩
  intro x
  rw [Matrix.permanent, LinearMap.sum_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [← prod_erase_mul _ _ (mem_univ i), LinearMap.smul_apply]
  simp only [cross, Matrix.of_apply, update_self, smul_eq_mul]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [update_of_ne (mem_erase.mp hj).1]

private lemma polar (v y : I → E) (i j : I) (hij : i ≠ j) :
    let B := fun a b => (cross v (update (update y i a) j b)).permanent
    (∀ a b, B a b = B b a) ∧
    (∀ a b, B (a+b) (a+b) - B (a-b) (a-b) = 4 * B a b) ∧
    (∀ a (z : ℂ), B (z • a) (z • a) = z^2 * B a a) := by
  intro B
  have sym (a b) : B a b = B b a := by
    unfold B
    rw [← Matrix.permanent_permute_rows (Equiv.swap i j)]
    congr 1
    ext k l
    by_cases h : l = i
    · simp [cross, h, hij]
    by_cases h' : l = j
    · simp [cross, h', hij]
    simp [cross, Equiv.swap_apply_def, h, h']
  choose L hL using fun a => oneSlot v (update y i a) j
  change ∀ a b, B a b = L a b at hL
  refine ⟨sym, fun a b => ?_, fun a z => ?_⟩
  · rw [hL, map_add, ← hL, ← hL, hL (a-b), map_sub,
      ← hL, ← hL, sym _ a, sym _ b, sym (a-b) a, sym (a-b) b]
    simp only [hL, map_add, map_sub]
    rw [← hL b a, sym b a, hL]
    ring
  · rw [hL, map_smul, ← hL, sym _ a, hL, map_smul, hL a a]
    simp [pow_two, mul_assoc]


/-- Radial rescaling, with the zero case made explicit. -/
lemma rescale (x : E) (h : x ≠ 0) : ∃ u : E, ‖u‖ = 1 ∧ x = (‖x‖ : ℂ) • u := by
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨(‖x‖ : ℂ)⁻¹ • x, ?_, ?_⟩
  · simp [norm_smul, hn]
  · rw [smul_inv_smul₀ (by exact_mod_cast hn)]

private lemma tie {x y s : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (B : E → E → ℂ)
    (pol : B (x+y) (x+y) - B (x-y) (x-y) = 4 * B x y)
    (sm : ∀ a (z : ℂ), B (z • a) (z • a) = z^2 * B a a)
    (hb : ∀ u, ‖u‖ = 1 → ‖B u u‖ ≤ ‖B x y‖)
    (ht : ∀ u, ‖u‖ = 1 → ‖B u u‖ = ‖B x y‖ → ‖s + (u+u)‖ ≤ ‖s + (x+y)‖) :
    x = y := by
  have sq (u : E) (r : ℝ) : ‖B ((r:ℂ) • u) ((r:ℂ) • u)‖ = r^2 * ‖B u u‖ := by
    rw [sm, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have bd (a : E) : ‖B a a‖ ≤ ‖a‖^2 * ‖B x y‖ := by
    by_cases h : a = 0
    · have h0 := sq x 0
      simp only [Complex.ofReal_zero, zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul] at h0
      simp [h, h0]
    obtain ⟨u,hu,he⟩ := rescale a h
    calc
      _ = ‖a‖^2 * ‖B u u‖ := by
        conv_lhs => rw [he, sq]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb _ hu) (sq_nonneg _)
  have hp := parallelogram_law_with_norm ℂ x y
  rw [hx, hy] at hp
  have hm := norm_sub_le (B (x+y) (x+y)) (B (x-y) (x-y))
  rw [pol, norm_mul, show ‖(4:ℂ)‖ = 4 by norm_num] at hm
  have eqp : ‖B (x+y) (x+y)‖ = ‖x+y‖^2 * ‖B x y‖ :=
    le_antisymm (bd _) (by nlinarith only [hm, bd (x-y), congrArg (· * ‖B x y‖) hp])
  have eqm : ‖B (x-y) (x-y)‖ = ‖x-y‖^2 * ‖B x y‖ :=
    le_antisymm (bd _) (by nlinarith only [hm, eqp, congrArg (· * ‖B x y‖) hp])
  have hh (u : E) (hu : ‖u‖ = 1) (he : ‖B u u‖ = ‖B x y‖) :
      ‖s‖^2 + 4 ≤ ‖s + (x+y)‖^2 ∧
      ‖s‖^2 + 4 * RCLike.re ⟪s,u⟫_ℂ + 4 ≤ ‖s + (x+y)‖^2 := by
    have hu' : ‖B (-u) (-u)‖ = ‖B x y‖ := by simpa [he] using sq u (-1)
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (ht u hu he) 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (ht (-u) (by rwa [norm_neg]) hu') 2
    rw [← two_smul ℂ u, norm_add_sq (𝕜 := ℂ), norm_smul, inner_smul_right, hu] at h₁
    rw [← two_smul ℂ (-u), norm_add_sq (𝕜 := ℂ), norm_smul, inner_smul_right,
      inner_neg_right, norm_neg, hu] at h₂
    norm_num at h₁ h₂ ⊢
    constructor <;> linarith
  by_contra hn
  have hlt : ‖x+y‖^2 < 4 := by nlinarith [norm_pos_iff.mpr (sub_ne_zero.mpr hn)]
  by_cases hz : x+y = 0
  · obtain ⟨u, hu, he⟩ := rescale _ (sub_ne_zero.mpr hn)
    have e : ‖B u u‖ = ‖B x y‖ := by
      conv_lhs at eqm => rw [he, sq]
      exact mul_left_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))) eqm
    have h := (hh u hu e).1
    rw [hz, add_zero] at h
    linarith
  obtain ⟨u, hu, he⟩ := rescale _ hz
  have e : ‖B u u‖ = ‖B x y‖ := by
    conv_lhs at eqp => rw [he, sq]
    exact mul_left_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)) eqp
  obtain ⟨h₁,h₂⟩ := hh u hu e
  rw [norm_add_sq (𝕜 := ℂ) s (x+y)] at h₁ h₂
  have hi : RCLike.re ⟪s,x+y⟫_ℂ = ‖x+y‖ * RCLike.re ⟪s,u⟫_ℂ := by
    conv_lhs => rw [he, inner_smul_right]
    simp
  rw [hi] at h₁ h₂
  have hpos : 0 < RCLike.re ⟪s,u⟫_ℂ := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (norm_nonneg (x+y)) h]
  nlinarith [mul_lt_mul_of_pos_right (show ‖x+y‖ < 2 by nlinarith) hpos]

omit [InnerProductSpace ℂ E] in
private lemma updateSum (y : I → E) (i : I) (a : E) :
    ∑ k, update y i a k = (∑ k, y k) - y i + a := by
  have he := sum_update_of_mem (mem_univ i) y (y i)
  rw [update_eq_self] at he
  rw [sum_update_of_mem (mem_univ i), he]
  abel

variable [FiniteDimensional ℂ E] [Nontrivial E]

omit [Nontrivial E] in
theorem banach [Nonempty I] (v y : I → E) (hy : ∀ i, ‖y i‖ = 1) :
    ∃ x : E, ‖x‖ = 1 ∧ ‖(cross v y).permanent‖ ≤
      ((Fintype.card I)! : ℝ) * ‖prodForm v x‖ := by
  let _ : ProperSpace E := FiniteDimensional.proper ℂ E
  let S := {w : I → E | ∀ i, ‖w i‖ = 1}
  let H := fun w => ‖(cross v w).permanent‖
  have hc : IsCompact S := by
    apply isCompact_pi_infinite (s := fun (_ : I) => {x : E | ‖x‖ = 1})
    intro i
    simpa [sphere] using isCompact_sphere (0 : E) 1
  have hf : Continuous H := by unfold H Matrix.permanent cross; simp only [Matrix.of_apply]; fun_prop
  obtain ⟨z,hz,hmax⟩ := hc.exists_isMaxOn (show S.Nonempty from ⟨y,hy⟩) hf.continuousOn
  obtain ⟨w,⟨hw,he⟩,ht⟩ :=
    (hc.inter_right (isClosed_eq hf (continuous_const (y := H z)))).exists_isMaxOn
      ⟨z,hz,rfl⟩ (f := fun w => ‖∑ i, w i‖) (by fun_prop)
  change H w = H z at he
  have same (i j : I) : w i = w j := by
    by_cases hij : i = j
    · rw [hij]
    let Y (a b : E) := update (update w i a) j b
    let B (a b : E) := (cross v (Y a b)).permanent
    have e : ‖B (w i) (w j)‖ = H z := by simpa [B,Y,H] using he
    have hm (u : E) (hu : ‖u‖ = 1) : Y u u ∈ S := by
      intro k
      simp only [Y, update_apply]; split_ifs <;> first | exact hu | exact hw k
    obtain ⟨-,pol,sm⟩ := polar v w i j hij
    apply tie (s := (∑ k, w k) - w i - w j) (hw i) (hw j) B (pol _ _) sm
    · intro u hu
      rw [e]
      exact hmax (hm u hu)
    · intro u hu hu'
      have h := ht (show Y u u ∈ S ∩ {a | H a = H z} from ⟨hm u hu, hu'.trans e⟩)
      change ‖∑ k, Y u u k‖ ≤ ‖∑ k, w k‖ at h
      unfold Y at h
      rw [updateSum, updateSum, update_of_ne (Ne.symm hij)] at h
      convert h using 2 <;> abel
  let i := Classical.arbitrary I
  refine ⟨w i, hw i, le_trans (show H y ≤ H w from he.symm ▸ hmax hy) ?_⟩
  have hf' (σ : Equiv.Perm I) : ∏ j, ⟪v (σ j), w j⟫_ℂ = prodForm v (w i) := by
    conv_lhs => arg 2; ext j; rw [same j i]
    exact Equiv.prod_comp σ (fun j => ⟪v j, w i⟫_ℂ)
  simp [H, Matrix.permanent, cross, hf', Fintype.card_perm, nsmul_eq_mul]

theorem banach_sq [Nonempty I] (v y : I → E) (hy : ∀ i, ‖y i‖ = 1) :
    (Fintype.card I : ℝ) ^ Fintype.card I * ‖(cross v y).permanent‖^2 ≤
      ((Fintype.card I)! : ℝ)^2 * sphereR v := by
  obtain ⟨x,hx,h⟩ := banach v y hy
  calc
    _ ≤ (Fintype.card I : ℝ) ^ Fintype.card I *
          (((Fintype.card I)! : ℝ) * ‖prodForm v x‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h _) (by positivity)
    _ = ((Fintype.card I)! : ℝ)^2 * ((Fintype.card I : ℝ)^Fintype.card I * ‖prodForm v x‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (unit_le v hx) (sq_nonneg _)

end YuanParriloPermanentSphere
