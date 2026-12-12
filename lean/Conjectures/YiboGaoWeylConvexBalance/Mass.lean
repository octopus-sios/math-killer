import Conjectures.YiboGaoWeylConvexBalance.Center
import Conjectures.YiboGaoWeylConvexBalance.Moment

namespace YiboGaoWeylConvexBalance.Gaps.Model

/-! Add actual chamber volumes and first moments. Null overlaps
are discarded only under the integral. The negative half-space
at the base chamber computes the actual inversion sector. -/

open MeasureTheory Set Finset Cuts
noncomputable section
open Classical

variable {B W : Type} [Group W] [Finite W] [Fintype B] {M : CoxeterMatrix B}
    {e : ℤ} (m : Model M e) (cs : CoxeterSystem M W)

lemma integrate (c : ℝ) (o : W) (C : Finset W) (f : (B → ℝ) → ℝ) (hf : Continuous f) :
    (∫ x in m.body cs c o C, f x) = ∑ y ∈ C, ∫ x in m.tile cs c o y, f x := by
  induction C using Finset.induction_on with
  | empty => simp [union_eq]
  | @insert y C hy ih =>
    have u : m.body cs c o (insert y C) = m.tile cs c o y ∪ m.body cs c o C := by
      rw [union_eq,Finset.set_biUnion_insert,union_eq]
    have disj : AEDisjoint volume (m.tile cs c o y) (m.body cs c o C) := by
      change volume (m.tile cs c o y ∩ m.body cs c o C) = 0
      rw [union_eq,inter_iUnion]
      apply measure_iUnion_null
      intro z
      rw [inter_iUnion]
      apply measure_iUnion_null
      intro hz
      exact m.null_inter cs c o (fun eq => hy (eq.symm ▸ hz))
    rw [u,setIntegral_union₀ disj (m.compact_body cs c o C).measurableSet.nullMeasurableSet
      (hf.continuousOn.integrableOn_compact (m.compact_tile cs c o y))
      (hf.continuousOn.integrableOn_compact (m.compact_body cs c o C)),ih,sum_insert hy]

lemma volume_body (c : ℝ) (o : W) (C : Finset W) :
    volume.real (m.body cs c o C) = C.card * volume.real (m.base c) := by
  have g := m.integrate cs c o C (fun _ => 1) continuous_const
  simpa only [setIntegral_const,smul_eq_mul,mul_one,Measure.real,m.tile_volume,
    sum_const,nsmul_eq_mul] using g

lemma negative (c : ℝ) (o : W) (C : Finset W) (i : B) :
    volume.real (m.body cs c o C ∩ {x | x i ≤ 0}) =
      (sector cs C o i).card * volume.real (m.base c) := by
  rw [← m.volume_body cs c o (sector cs C o i)]
  apply measureReal_congr
  have h : ∀ᵐ x : B → ℝ ∂volume, x i ≠ 0 := by
    exact ae_iff.mpr (by simpa using plane i 0)
  filter_upwards [h] with x hx
  apply propext
  constructor
  · rintro ⟨⟨y,hy,t⟩,s⟩
    have d : away cs o i y := by
      by_contra no
      exact hx (le_antisymm s (m.side_pos cs t no))
    exact ⟨y,mem_filter.mpr ⟨hy,d⟩,t⟩
  · rintro ⟨y,hy,t⟩
    obtain ⟨a,b⟩ := mem_filter.mp hy
    exact ⟨⟨y,a,t⟩,m.side_neg cs t b⟩

variable {c : ℝ}

lemma coordinate (scale : ∀ i, (m.d i : ℝ) * m.start i = c) (i : B) :
    ((Fintype.card B : ℝ)+1) * (∫ x in m.base c, x i) =
    volume.real (m.base c) * m.start i := by
  apply mul_left_cancel₀ (m.positive_d i).ne'
  have := m.base_center c i
  rw [mul_left_comm _ (volume.real _),scale]
  linarith

lemma tile_mean (scale : ∀ i, (m.d i : ℝ) * m.start i = c) (o y : W) (i : B) :
    ((Fintype.card B : ℝ)+1) * (∫ x in m.tile cs c o y, x i) =
    volume.real (m.base c) * m.value cs (y*o⁻¹) i := by
  rw [m.tile_integral cs _ _ _ (fun x => x i) (continuous_apply i)]
  unfold value
  rw [← System.turn_int]
  simp only [System.turn]
  rw [integral_finsetSum]
  · rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [integral_const_mul,mul_left_comm _ _ (∫ x in m.base c, x j),m.coordinate scale]
    ring
  · intro j _
    exact (continuous_const.mul (continuous_apply j)).continuousOn.integrableOn_compact (m.compact_base c)

theorem volume_mean (scale : ∀ i, (m.d i : ℝ) * m.start i = c)
    (o : W) (C : Finset W) (i : B) :
    ((Fintype.card B : ℝ)+1) * (∫ x in m.body cs c o C, x i) =
    volume.real (m.base c) * m.moment cs C o i := by
  rw [m.integrate cs _ _ _ (fun x => x i) (continuous_apply i),moment]
  simp only [mul_sum,m.tile_mean cs scale,Int.cast_sum]

end

end YiboGaoWeylConvexBalance.Gaps.Model
