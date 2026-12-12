import Conjectures.QFanoPacking.Design
import Conjectures.QFanoPacking.Trade

/-!
# Binary q-Fano packing: at most nineteen beta-flats

The statements refer to algebraic dimensions and nonzero vectors over the
two-element field. The ambient module can be larger than the six-space H.
See results/q-fano-packing/PROOF.md for the source and proof outline.
-/

noncomputable section
open Finset
open scoped Classical
namespace QFanoPacking
attribute [local instance] Fintype.ofFinite
variable {E : Type*} [AddCommGroup E] [Module 𝔽 E] [Finite E]
variable {H V : Space E} {K D : Finset (Space E)}

/-- No extension to a design and no hypothesis on the span of the foci. -/
theorem Section.focal_bound (k : Section H K) : #(foc H K) ≤ 19 := by
  by_contra! h
  obtain ⟨F,b,g,w⟩ := k.polar h
  rcases w with ⟨rfl,z⟩ | ⟨e,z⟩
  · exact h.not_ge (g.spanning z)
  · exact (show Flat H K F (orth b F F) b from ⟨g,rfl,by omega,z,h⟩).impossible

/-- The nonfocal points of the section, denoted X_H in Kurz. -/
def nonfocal (H : Space E) (K : Finset (Space E)) := pts H \ foc H K

/-- Kurz Problems 8.1 and 8.2, upper side. -/
theorem section_bound (k : Section H K) :
    #(beta H K) ≤ 19 ∧ 44 ≤ #(nonfocal H K) := by
  have t := k.focal_bound
  rw [← k.count,nonfocal,card_sdiff_of_subset (show foc H K ⊆ pts H from filter_subset _ _),
    cp,k.six]
  omega

/-- Consequences for a putative binary 2-(7,3,1) design. -/
theorem design_bound (a : Design V D) :
    (#(alphas V D) ≤ 35 ∧ 92 ≤ #(pts V \ alphas V D)) ∧
    ∀ H : Space E, H ≤ V → d H = 6 → cnt (alphas V D) (· ∈ H) ≤ 19 :=
  a.transfer fun _ _ k => k.focal_bound

end QFanoPacking
