import Conjectures.BinderVecchiRefinedHodgeRoots.Koszul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace BinderVecchiRefinedHodgeRoots.Example
noncomputable section
open Classical Function Set
set_option autoImplicit false
set_option maxHeartbeats 800000

open LinearMap Module
variable {E : Type} [Fintype E] {r : ℕ} (M : Flats (Option E) r) (d : ℕ)

abbrev cycles := ker (Q M d).mulVecLin
abbrev boundaries := LinearMap.range (P M d).mulVecLin

theorem boundaries_le : boundaries M d ≤ cycles M d := by
  rintro _ ⟨x,rfl⟩
  rw [cycles,mem_ker]
  change (Q M d).mulVec ((P M d).mulVec x) = 0
  rw [Matrix.mulVec_mulVec,complex,Matrix.zero_mulVec]

/-- First Koszul homology in internal degree d+1, on monomial coordinates. -/
abbrev H₁ := (cycles M d) ⧸ (boundaries M d).comap (cycles M d).subtype

theorem hodge : finrank ℚ (H₁ M d) = betti M d := by
  let Z := cycles M d
  let B := boundaries M d
  let S := B.comap Z.subtype
  let e : S ≃ₗ[ℚ] B :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun y => ⟨⟨y.val,boundaries_le M d y.property⟩,y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have u : finrank ℚ (H₁ M d) + (P M d).rank = finrank ℚ (cycles M d) := by
    have t := Submodule.finrank_quotient_add_finrank S
    rw [e.finrank_eq] at t
    exact t
  have v : (Q M d).rank + finrank ℚ (cycles M d) = Fintype.card (Mon M d × E) := by
    have t := (Q M d).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at t
    exact t
  unfold betti
  omega

end
end BinderVecchiRefinedHodgeRoots.Example
