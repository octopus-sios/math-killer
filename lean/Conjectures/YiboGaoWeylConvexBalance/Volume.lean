import Conjectures.YiboGaoWeylConvexBalance.Haar
import Conjectures.YiboGaoWeylConvexBalance.Solid

namespace YiboGaoWeylConvexBalance.Gaps

/-! Volume and null overlaps of the chamber simplices. -/

open MeasureTheory Set
noncomputable section
open Classical

variable {B W : Type} [Group W] [Fintype B] {M : CoxeterMatrix B}

lemma System.preserves (A : System M) (cs : CoxeterSystem M W) (w : W) :
    Preserves (A.turn cs w) := by
  induction w using cs.simple_induction_right with
  | one =>
    rw [show A.turn cs 1 = id from funext (A.turn_one cs)]
    exact ⟨continuous_id,fun _ => rfl⟩
  | mul_simple_right w i ih =>
    let s := cs.simple i
    let L : (B → ℝ) →ₗ[ℝ] (B → ℝ) :=
      { toFun := A.turn cs s
        map_add' := fun x y => A.turn_add cs x y s
        map_smul' := fun a x => A.turn_smul cs a x s }
    have p : Preserves (A.turn cs s) := by
      apply involution L 0 (fun x => (add_zero _).symm)
      intro x
      change A.turn cs (cs.simple i) (A.turn cs (cs.simple i) x) = x
      rw [← A.turn_mul,cs.simple_mul_simple_self,A.turn_one]
    rw [show A.turn cs (w*s) = (fun x => A.turn cs s (A.turn cs w x)) from
      funext (A.turn_mul cs w s)]
    exact p.comp ih

lemma plane (i : B) (a : ℝ) : volume {x : B → ℝ | x i = a} = 0 :=
  Measure.pi_hyperplane (α := fun _ : B => ℝ) (fun _ : B => (volume : Measure ℝ)) i a

namespace Model

variable {e : ℤ} (m : Model M e) (cs : CoxeterSystem M W)

lemma tile_volume (c : ℝ) (o y : W) :
    volume (m.tile cs c o y) = volume (m.base c) :=
  (m.toSystem.preserves cs (o*y⁻¹)).2 _

lemma null_inter (c : ℝ) (o : W) {y z : W} (ne : y ≠ z) :
    AEDisjoint volume (m.tile cs c o y) (m.tile cs c o z) := by
  obtain ⟨i,h⟩ := m.boundary cs ne c o
  apply measure_mono_null h
  exact ((m.toSystem.preserves cs (o*z⁻¹)).2 {x : B → ℝ | x i = 0}).trans (plane i _)

lemma tile_integral (c : ℝ) (o y : W) (f : (B → ℝ) → ℝ) (hf : Continuous f) :
    (∫ x in m.tile cs c o y, f x) =
    ∫ x in m.base c, f (m.toSystem.turn cs (y*o⁻¹) x) := by
  have eq : m.toSystem.turn cs (y*o⁻¹) ⁻¹' m.tile cs c o y = m.base c := by
    ext x
    change m.toSystem.turn cs (o*y⁻¹) (m.toSystem.turn cs (y*o⁻¹) x) ∈ m.base c ↔ x ∈ m.base c
    rw [← System.turn_mul,← mul_assoc,inv_mul_cancel_right,mul_inv_cancel,System.turn_one]
  rw [(m.toSystem.preserves cs (y*o⁻¹)).integral
    (m.compact_tile cs c o y).measurableSet f hf,eq]

end Model

end

end YiboGaoWeylConvexBalance.Gaps
