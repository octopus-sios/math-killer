import Conjectures.YiboGaoWeylConvexBalance.Volume
import Conjectures.YiboGaoWeylConvexBalance.Secant
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace YiboGaoWeylConvexBalance.Caps

/-! Coordinate cap fractions as a continuous cumulative
distribution. The mean is evaluated by layer cake. -/

open MeasureTheory Set intervalIntegral Filter Topology
noncomputable section

variable {ι : Type} [Fintype ι] {Q : Set (ι → ℝ)} (k : IsCompact Q)
    (i : ι)

include k in
lemma cap_continuous : Continuous (fraction Q i) := by
  let μ : Measure (ι → ℝ) := volume.restrict Q
  haveI : IsFiniteMeasure μ := ⟨by
    simp only [μ,Measure.restrict_apply_univ]
    exact k.measure_lt_top⟩
  let D (t : ℝ) := {x : ι → ℝ | x i ≤ t}
  let f (t : ℝ) := (D t).indicator (fun _ => (1:ℝ))
  have meas (t : ℝ) : MeasurableSet (D t) := measurableSet_le
    (measurable_pi_apply i) measurable_const
  have rep (t : ℝ) : (∫ x, f t x ∂μ) = volume.real (cap Q i t) := by
    unfold f
    rw [MeasureTheory.integral_indicator (meas t),setIntegral_const,
      smul_eq_mul,mul_one]
    unfold μ
    rw [Measure.real,Measure.real,Measure.restrict_apply (meas t),inter_comm]
    rfl
  suffices Continuous (fun t => ∫ x, f t x ∂μ) by
    unfold fraction
    simpa only [rep] using this.div_const (volume.real Q)
  rw [continuous_iff_continuousAt]
  intro t
  change Tendsto (fun s => ∫ x, f s x ∂μ) (𝓝 t) (𝓝 (∫ x, f t x ∂μ))
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun s =>
      (measurable_const.indicator (meas s)).aestronglyMeasurable
  · filter_upwards with s
    filter_upwards with x
    simp only [f,indicator]
    split <;> norm_num
  · exact integrable_const _
  · have off : ∀ᵐ x : ι → ℝ ∂μ, x i ≠ t :=
      ae_restrict_of_ae (ae_iff.mpr (by simpa using Gaps.plane i t))
    filter_upwards [off] with x hx
    apply tendsto_const_nhds.congr'
    rcases hx.lt_or_gt with lo|hi
    · filter_upwards [Ioi_mem_nhds lo] with s hs
      simp [f,D,lo.le,le_of_lt (show x i < s from hs)]
    · filter_upwards [Iio_mem_nhds hi] with s hs
      simp [f,D,not_le_of_gt hi,not_le_of_gt (show s < x i from hs)]

include k in
lemma layer {l r : ℝ} (p : l ≤ r) (lo : ∀ x ∈ Q, l ≤ x i) (hi : ∀ x ∈ Q, x i ≤ r)
    (pos : 0 < volume.real Q) :
    (∫ t in l..r, fraction Q i t) = r - (∫ x in Q, x i) / volume.real Q := by
  let g (x : ι → ℝ) := r - x i
  have h : IntegrableOn g Q := (continuous_const.sub (continuous_apply i)).continuousOn.integrableOn_compact k
  have m : (∫ x in Q, g x) = ∫ s in Ioc 0 (r-l), volume.real (cap Q i (r-s)) := by
    have l' : 0 ≤ᵐ[volume.restrict Q] g := by
      filter_upwards [ae_restrict_mem k.measurableSet] with x hx
      exact sub_nonneg.mpr (hi x hx)
    have h' : g ≤ᵐ[volume.restrict Q] (fun _ => r-l) := by
      filter_upwards [ae_restrict_mem k.measurableSet] with x hx
      exact sub_le_sub_left (lo x hx) r
    rw [Integrable.integral_eq_integral_Ioc_meas_le h l' h']
    apply MeasureTheory.integral_congr_ae
    filter_upwards with s
    have e : {a | s ≤ g a} = {a : ι → ℝ | a i ≤ r-s} := by
      ext x; simp only [mem_ofPred_eq,g]; constructor <;> intro <;> linarith
    rw [e,Measure.real,Measure.restrict_apply
      (measurableSet_le (measurable_pi_apply i) measurable_const),inter_comm]
    rfl
  have eq : (∫ t in l..r, volume.real (cap Q i t)) = ∫ x in Q, g x := by
    rw [m,← intervalIntegral.integral_of_le (sub_nonneg.mpr p),
      intervalIntegral.integral_comp_sub_left (fun t => volume.real (cap Q i t)) r,
      sub_sub_cancel,sub_zero]
  unfold fraction
  rw [intervalIntegral.integral_div,eq]
  unfold g
  rw [integral_sub (continuous_const.continuousOn.integrableOn_compact k)
      ((continuous_apply i).continuousOn.integrableOn_compact k),setIntegral_const,smul_eq_mul]
  field_simp

end

end YiboGaoWeylConvexBalance.Caps
