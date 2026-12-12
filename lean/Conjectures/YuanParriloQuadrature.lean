import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.StdSimplex
open MeasureTheory Set Filter Topology Finset ComplexConjugate
open scoped Nat

/-! Positive finite quadrature for circular complex Gaussian moments.
We compactify the exponential moment curve by moving half the density
into its coordinates. This avoids any limiting step in the Wick identities. -/
noncomputable section
namespace YuanParriloPermanentSphere

set_option linter.deprecated false in
private lemma closedHull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (h : IsCompact S) :
    IsClosed (convexHull ℝ S) := by
  let K (n : ℕ) := (fun t : (Fin n → ℝ) × (Fin n → E) => ∑ i, t.1 i • t.2 i) ''
    (stdSimplex ℝ (Fin n) ×ˢ {z | ∀ i, z i ∈ S})
  let s := Finset.range (Module.finrank ℝ E + 2)
  have he : convexHull ℝ S = ⋃ n ∈ s, K n := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hz, hi, hw, hw', he⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, Finset.mem_range.mpr ?_, (w ∘ e, z ∘ e),
        ⟨⟨fun i => (hw _).le, (e.sum_comp w).trans hw'⟩, fun i => hz ⟨_, rfl⟩⟩,
        (e.sum_comp fun i => w i • z i).trans he⟩
      exact Nat.lt_succ_of_le (hi.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) _))
    · rintro ⟨n, -, ⟨w,z⟩, ⟨⟨hw, hw'⟩, hz⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w z hw hw' hz rfl
  rw [he]
  refine isClosed_biUnion_finset fun n _ => IsCompact.isClosed ?_
  exact ((isCompact_stdSimplex ℝ (Fin n)).prod
    (isCompact_pi_infinite (s := fun _ : Fin n => S) fun _ => h)).image (by fun_prop)

private lemma radial (N : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (w r : ι → ℝ), (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ r i) ∧
      ∀ k ≤ N, ∑ i, w i * r i ^ k = (k ! : ℝ) := by
  let g (t : ℝ) := Real.exp (-(1/2) * t)
  let v (t : ℝ) (i : Fin (N+1)) := ‖t‖ ^ i.val * g ‖t‖
  let S := insert (0 : Fin (N+1) → ℝ) (Set.range v)
  have hc : IsCompact S := by
    have hl : Tendsto v (cocompact ℝ) (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro i
      simpa [Real.rpow_natCast, Function.comp_def, v, g] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (i.val : ℝ) (1/2) (by norm_num)).comp
          (tendsto_norm_cocompact_atTop (E := ℝ))
    exact hl.isCompact_insert_range_of_cocompact (by unfold v g; fun_prop)
  let F (t : ℝ) (i : Fin (N+1)) := Real.exp (-t) * t ^ i.val
  have hi : IntegrableOn F (Set.Ioi 0) := by
    apply integrable_pi_iff.mpr
    intro i
    simpa [IntegrableOn, F, Real.rpow_natCast] using Real.GammaIntegral_convergent
      (show 0 < (i.val : ℝ)+1 by positivity)
  have hm : (2 : ℝ)⁻¹ • (∫ t in Set.Ioi 0, F t) ∈ convexHull ℝ S := by
    by_contra hn
    obtain ⟨L, u, hu, hlu⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull _ _) (closedHull hc) hn
    have hle : (∫ t in Set.Ioi 0, L (F t)) ≤ ∫ t in Set.Ioi 0, g t * u := by
      refine setIntegral_mono_on (L.integrable_comp hi)
        ((integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0) 0).mul_const u)
        measurableSet_Ioi ?_
      intro t ht
      have hF : F t = g t • v t := by
        ext i
        simp only [F, Pi.smul_apply, smul_eq_mul, v, Real.norm_eq_abs,
          abs_of_pos (Set.mem_Ioi.mp ht), g]
        rw [show -t = -(1/2)*t + -(1/2)*t by ring, Real.exp_add]
        ring
      rw [hF, map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hu _ (subset_convexHull _ _ (Or.inr ⟨t, rfl⟩))).le
        (Real.exp_pos _).le
    rw [L.integral_comp_comm hi, integral_mul_const, show (∫ t in Set.Ioi 0, g t) = 2 by
      unfold g; rw [integral_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0)]; norm_num] at hle
    rw [map_smul, smul_eq_mul] at hlu
    linarith
  obtain ⟨ι, _, w, z, hw, -, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp hm
  have rep (i : ι) : ∃ a t : ℝ, 0 ≤ a ∧ 0 ≤ t ∧ ∀ j, z i j = a * t ^ j.val := by
    rcases hz i with h|⟨t, ht⟩
    · exact ⟨0, 0, le_rfl, le_rfl, by simp [h]⟩
    · exact ⟨g ‖t‖, ‖t‖, (Real.exp_pos _).le, norm_nonneg _, fun j => by
        rw [← ht]; exact mul_comm _ _⟩
  choose a t ha ht h using rep
  refine ⟨ι, inferInstance, fun i => 2 * w i * a i, t, fun i =>
    mul_nonneg (mul_nonneg (by norm_num) (hw _)) (ha _), ht, fun k hk => ?_⟩
  let j : Fin (N+1) := ⟨k, by omega⟩
  have e := congrFun he j
  rw [Finset.sum_apply, Pi.smul_apply, eval_integral (integrable_pi_iff.mp hi)] at e
  simp only [Pi.smul_apply, smul_eq_mul, h, F, j] at e
  have eg := Real.Gamma_eq_integral (show 0 < (k : ℝ)+1 by positivity)
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at eg
  simp only [Real.rpow_natCast] at eg
  rw [← eg] at e
  convert congrArg (fun x : ℝ => 2*x) e using 1
  · simp only [Finset.mul_sum]; exact sum_congr rfl fun i _ => by ring
  · ring

private lemma phase {m : ℕ} (hm : m ≠ 0) {ζ : ℂ} (hz : IsPrimitiveRoot ζ m)
    {a b : ℕ} (ha : a < m) (hb : b < m) :
    ∑ j : Fin m, (ζ ^ j.val)^a * conj (ζ ^ j.val)^b =
      if a = b then (m : ℂ) else 0 := by
  let z := ζ ^ a * conj (ζ ^ b)
  have hc : ζ ^ b * conj (ζ ^ b) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz.norm'_eq_one hm]; simp
  have h (j : Fin m) : (ζ ^ j.val)^a * conj (ζ ^ j.val)^b = z ^ j.val := by
    simp only [z, mul_pow, map_pow, ← pow_mul, Nat.mul_comm j.val]
  simp_rw [h]
  split_ifs with he
  · subst a
    simp [z, hc]
  have hn : z ≠ 1 := by
    intro hz'
    apply he
    apply hz.pow_inj ha hb
    calc
      _ = ζ ^ a * (ζ ^ b * conj (ζ ^ b)) := by rw [hc, mul_one]
      _ = z * ζ ^ b := by unfold z; ring
      _ = _ := by rw [hz', one_mul]
  have hp : z ^ m = 1 := by
    unfold z
    rw [mul_pow, ← map_pow, ← pow_mul, Nat.mul_comm a m, pow_mul, hz.pow_eq_one,
      ← pow_mul ζ, Nat.mul_comm b m, pow_mul, hz.pow_eq_one]; simp
  rw [Fin.sum_univ_eq_sum_range (fun j => z^j)]
  exact (mul_eq_zero.mp ((geom_sum_mul z m).trans (sub_eq_zero.mpr hp))).resolve_right
    (sub_ne_zero.mpr hn)

/-- Finite nodes and nonnegative weights, exact through bidegree (N,N). -/
structure Rule (N : ℕ) where
  S : Type
  [finite : Fintype S]
  w : S → ℝ
  Z : S → ℂ
  hw : ∀ i, 0 ≤ w i
  moment : ∀ a b : ℕ, a ≤ N → b ≤ N →
    ∑ i, (w i : ℂ) * (Z i ^ a * conj (Z i) ^ b) = if a = b then (a ! : ℂ) else 0

attribute [instance] Rule.finite

theorem rule_exists (N : ℕ) : Nonempty (Rule N) := by
  obtain ⟨ι, _, w, r, hw, hr, hm⟩ := radial N
  let m := N+1
  have hn : m ≠ 0 := Nat.succ_ne_zero _
  let ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hz : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp _ hn
  let s (i : ι) := (Real.sqrt (r i) : ℂ)
  refine ⟨⟨ι × Fin m, fun i => w i.1 / m, fun i => s i.1 * ζ ^ i.2.val,
    fun i => div_nonneg (hw _) (Nat.cast_nonneg _), ?_⟩⟩
  intro a b ha hb
  rw [Fintype.sum_prod_type]
  have helper (i : ι) :
      ∑ j : Fin m, ((w i / m : ℝ) : ℂ) *
        ((s i * ζ ^ j.val)^a * conj (s i * ζ ^ j.val)^b) =
        ((w i / m : ℝ) : ℂ) * (s i ^ a * s i ^ b) * (if a = b then (m : ℂ) else 0) := by
    rw [← phase hn hz (Nat.lt_succ_of_le ha) (Nat.lt_succ_of_le hb), Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hs : conj (s i) = s i := Complex.conj_ofReal _
    rw [map_mul, hs, mul_pow, mul_pow]
    ring
  simp_rw [helper]
  split_ifs with h
  · subst b
    have e : (∑ i, (w i : ℂ) * (r i : ℂ) ^ a) = (a ! : ℂ) := by
      exact_mod_cast hm a ha
    rw [← e]
    apply sum_congr rfl
    intro i _
    have hs : s i * s i = (r i : ℂ) := by
      unfold s; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hr i)]
    rw [← mul_pow, hs, Complex.ofReal_div, Complex.ofReal_natCast]
    have hn' : (m : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
  · simp
end YuanParriloPermanentSphere
