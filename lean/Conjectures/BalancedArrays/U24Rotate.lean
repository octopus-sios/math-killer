import Conjectures.BalancedArrays.U24Local
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! A rotation identity for the angular correction. The three
orthogonal reflections replace the need for spherical coordinates. -/

open MeasureTheory Metric Set
abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem length_sq (v : Space) : ‖v‖^2 = len2 (v 0) (v 1) (v 2) := by
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,len2,add_assoc]

private def iso3 (T : Space → Space) (ha : ∀ v w, T (v+w) = T v + T w)
    (hs : ∀ (c : ℝ) v, T (c • v) = c • T v)
    (hi : ∀ v, T (T v) = v) (hn : ∀ v, ‖T v‖^2 = ‖v‖^2) :
    Space ≃ₗᵢ[ℝ] Space where
  toFun := T
  invFun := T
  map_add' := ha
  map_smul' := hs
  left_inv := hi
  right_inv := hi
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hn v)

private lemma rt2 (x y : ℝ) :
    ((x+y)/√2+(x-y)/√2)/√2 = x ∧ ((x+y)/√2-(x-y)/√2)/√2 = y ∧
    ((x+y)/√2)^2+((x-y)/√2)^2 = x^2+y^2 := by
  have he := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨?_,?_,?_⟩
  · rw [← add_div,div_eq_iff (by positivity),div_eq_iff (by positivity)]; nlinarith [congrArg (fun z => x*z) he,congrArg (fun z => y*z) he]
  · rw [← sub_div,div_eq_iff (by positivity),div_eq_iff (by positivity)]; nlinarith [congrArg (fun z => x*z) he,congrArg (fun z => y*z) he]
  rw [div_pow,div_pow,he];ring

def reflect1 : Space ≃ₗᵢ[ℝ] Space :=
  iso3 (fun v => !₂[(v 0+v 1)/√2, (v 0-v 1)/√2, v 2])
    (by intro v w; ext l; fin_cases l <;> simp <;> ring)
    (by intro c v; ext l; fin_cases l <;> simp <;> ring)
    (by
      intro v
      obtain ⟨h,h',_⟩ := rt2 (v 0) (v 1)
      ext l; fin_cases l <;> simp [h,h'])
    (by
      intro v
      rw [length_sq,length_sq]
      unfold len2
      change ((v 0+v 1)/√2)^2+((v 0-v 1)/√2)^2+v 2^2 = _
      linarith only [(rt2 (v 0) (v 1)).2.2])

def reflect2 : Space ≃ₗᵢ[ℝ] Space :=
  iso3 (fun v => !₂[(v 0+v 2)/√2, v 1, (v 0-v 2)/√2])
    (by intro v w; ext l; fin_cases l <;> simp <;> ring)
    (by intro c v; ext l; fin_cases l <;> simp <;> ring)
    (by
      intro v
      obtain ⟨h,h',_⟩ := rt2 (v 0) (v 2)
      ext l; fin_cases l <;> simp [h,h'])
    (by
      intro v
      rw [length_sq,length_sq]
      unfold len2
      change ((v 0+v 2)/√2)^2+v 1^2+((v 0-v 2)/√2)^2 = _
      linarith only [(rt2 (v 0) (v 2)).2.2])

def reflect3 : Space ≃ₗᵢ[ℝ] Space :=
  iso3 (fun v => !₂[v 0, (v 1+v 2)/√2, (v 1-v 2)/√2])
    (by intro v w; ext l; fin_cases l <;> simp <;> ring)
    (by intro c v; ext l; fin_cases l <;> simp <;> ring)
    (by
      intro v
      obtain ⟨h,h',_⟩ := rt2 (v 1) (v 2)
      ext l; fin_cases l <;> simp [h,h'])
    (by
      intro v
      rw [length_sq,length_sq]
      unfold len2
      change v 0^2+((v 1+v 2)/√2)^2+((v 1-v 2)/√2)^2 = _
      linarith only [(rt2 (v 1) (v 2)).2.2])

def potential (v : Space) : ℝ :=
  (22*((v 0)*(v 1)*(v 2))^2 - 2/3*(v 0^6 + v 1^6 + v 2^6))/‖v‖^6

def variation (v : Space) : ℝ :=
  potential (reflect1 v) + potential (reflect2 v) + potential (reflect3 v) - 3*potential v

private lemma identity3 (a b c : ℝ) :
    let F (i j k : ℝ) := 22*(i*j*k)^2 - 2/3*(i^6+j^6+k^6)
    F ((a+b)/√2) ((a-b)/√2) c +
    F ((a+c)/√2) b ((a-c)/√2) +
    F a ((b+c)/√2) ((b-c)/√2) - 3*F a b c =
    len2 a b c ^ 3 - 105*(a*b*c)^2 := by
  have h : (√2)^6 = 8 := by change (√2)^(2*3) = 8; rw [pow_mul,sq_sqrt (by norm_num)]; norm_num
  simp only [len2,mul_pow,div_pow,h,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem angular (v : Space) (hv : v ≠ 0) :
    factor ‖v‖ (v 0) (v 1) (v 2)^2 = 9/35 * (1-variation v) := by
  have he : variation v = (‖v‖^6 - 105*(v 0*v 1*v 2)^2)/‖v‖^6 := by
    simp only [variation,potential,LinearIsometryEquiv.norm_map,← add_div,← mul_div_assoc,← sub_div]
    congr 1
    rw [show ‖v‖^6 = len2 (v 0) (v 1) (v 2)^3 by rw [← length_sq,← pow_mul]]
    exact identity3 _ _ _
  rw [he,factor,div_pow,mul_pow,sq_sqrt (by norm_num),sq_abs]
  have h := norm_pos_iff.mpr hv
  field_simp
  ring

theorem potential_le (v : Space) : |potential v| ≤ 24 := by
  have h (i : Fin 3) : |v i| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le v i
  have h₁ (i : Fin 3) : v i ^ 6 ≤ ‖v‖^6 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (h i) 6
    rw [show |v i|^6 = v i^6 by rw [show (6:ℕ)=2*3 by rfl,pow_mul,sq_abs,pow_mul]] at hh
    exact hh
  have he : (v 0*v 1*v 2)^2 ≤ ‖v‖^6 := by
    have hh := pow_le_pow_left₀ (by positivity)
      (mul_le_mul (mul_le_mul (h 0) (h 1) (abs_nonneg _) (norm_nonneg _)) (h 2)
        (abs_nonneg _) (by positivity)) 2
    rw [mul_pow,mul_pow,sq_abs,sq_abs,sq_abs] at hh
    linarith only [hh]
  by_cases hv : v = 0
  · simp [potential,hv]
  rw [potential,abs_div,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),div_le_iff₀
    (pow_pos (norm_pos_iff.mpr hv) _),abs_le]
  constructor <;> linarith only [he,h₁ 0,h₁ 1,h₁ 2,sq_nonneg (v 0*v 1*v 2),
    show 0 ≤ v 0^6 by positivity, show 0 ≤ v 1^6 by positivity, show 0 ≤ v 2^6 by positivity,
    pow_nonneg (norm_nonneg v) 6]

lemma measurable_potential : Measurable potential := by unfold potential; fun_prop

variable {E : Set Space}

lemma pot_int (hE : volume E ≠ ⊤) (R : Space ≃ₗᵢ[ℝ] Space) :
    IntegrableOn (fun v => potential (R v)) E := by
  apply Integrable.mono' (integrableOn_const (C:=(24:ℝ)) hE)
    (measurable_potential.comp R.continuous.measurable).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun v => by simpa using potential_le (R v)

lemma pot_eq (hmE : MeasurableSet E) (hE : ∀ v w : Space, ‖v‖ = ‖w‖ → (v ∈ E ↔ w ∈ E))
    (R : Space ≃ₗᵢ[ℝ] Space) :
    (∫ v in E, potential (R v)) = ∫ v in E, potential v := by
  have he : R ⁻¹' E = E := Set.ext fun v => hE (R v) v (R.norm_map v)
  have hm := R.measurePreserving.restrict_preimage hmE
  rw [he] at hm
  exact hm.integral_comp R.toHomeomorph.measurableEmbedding _

lemma variation_int (hmE : MeasurableSet E) (hE : volume E ≠ ⊤)
    (h : ∀ v w : Space, ‖v‖ = ‖w‖ → (v ∈ E ↔ w ∈ E)) :
    IntegrableOn variation E ∧ (∫ v in E, variation v) = 0 := by
  have h₁ := pot_int hE reflect1
  have h₂ := pot_int hE reflect2
  have h₃ := pot_int hE reflect3
  have h₀ : IntegrableOn potential E := pot_int hE (LinearIsometryEquiv.refl ℝ Space)
  unfold variation
  constructor
  · exact ((h₁.add h₂).add h₃).sub (h₀.const_mul _)
  have h₄ : IntegrableOn (fun v => potential (reflect1 v) + potential (reflect2 v)) E := h₁.add h₂
  have h₅ : IntegrableOn (fun v => potential (reflect1 v) + potential (reflect2 v) + potential (reflect3 v)) E := h₄.add h₃
  rw [integral_sub h₅ (h₀.const_mul (3:ℝ)), integral_add h₄ h₃,integral_add h₁ h₂,integral_const_mul,
    pot_eq hmE h reflect1,pot_eq hmE h reflect2,pot_eq hmE h reflect3]
  ring

end
end BalancedArrays.U24.Shell
