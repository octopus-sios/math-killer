import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

namespace YiboGaoWeylConvexBalance.Gaps

/-! Lebesgue volume is invariant under the real action. The same
calculation covers affine involutions exchanging two barycentric
coordinates of a simplex. -/

open MeasureTheory Set
noncomputable section
open Classical

variable {B : Type} [Fintype B]

abbrev E (B : Type) := B → ℝ

def Preserves (f : E B → E B) :=
  Continuous f ∧ ∀ s, volume (f ⁻¹' s) = volume s

lemma Preserves.comp {f g : E B → E B} (u : Preserves f) (v : Preserves g) :
    Preserves (fun x => f (g x)) :=
  ⟨u.1.comp v.1,fun s => (v.2 (f ⁻¹' s)).trans (u.2 s)⟩

lemma Preserves.integral {f : E B → E B} (u : Preserves f)
    {s : Set (E B)} (hs : MeasurableSet s) (g : E B → ℝ) (hg : Continuous g) :
    (∫ x in s, g x) = ∫ y in f ⁻¹' s, g (f y) := by
  have map : Measure.map f volume = volume := by
    ext t ht
    rw [Measure.map_apply u.1.measurable ht,u.2]
  conv_lhs => rw [← map]
  exact setIntegral_map hs hg.measurable.aestronglyMeasurable u.1.measurable.aemeasurable

lemma involution {f : E B → E B} (L : E B →ₗ[ℝ] E B) (b : E B)
    (eq : ∀ x, f x = L x + b) (inv : Function.Involutive f) : Preserves f := by
  have g : L.comp L = LinearMap.id := by
    have h := inv 0
    rw [eq,eq,map_zero,zero_add] at h
    apply LinearMap.ext
    intro x
    have a := inv x
    rw [eq,eq,map_add,add_assoc,h,add_zero] at a
    exact a
  have det : |LinearMap.det L| = 1 := by
    have p := congrArg LinearMap.det g
    simp only [LinearMap.det_comp,LinearMap.det_id] at p
    have := congrArg abs p
    rw [abs_mul,abs_one] at this
    nlinarith [abs_nonneg (LinearMap.det L)]
  constructor
  · rw [show f = (fun x => L x + b) from funext eq]
    exact L.continuous_of_finiteDimensional.add continuous_const
  intro s
  have pre : f ⁻¹' s = (fun x => x + (-b)) ⁻¹' (L '' s) := by
    ext x
    change f x ∈ s ↔ ∃ z ∈ s, L z = x + -b
    constructor
    · intro h
      exact ⟨f x,h,by rw [← sub_eq_add_neg,eq_sub_iff_add_eq,← eq,inv x]⟩
    · rintro ⟨z,h,e⟩
      have a : f z = x := by rw [eq,e,add_assoc,neg_add_cancel,add_zero]
      rw [← a,inv z]
      exact h
  rw [pre,measure_preimage_add_right,Measure.addHaar_image_linearMap,det]
  simp

end

end YiboGaoWeylConvexBalance.Gaps
