import Conjectures.TuzaFive.Small
import Conjectures.TuzaFive.Middle

/-! ## Endpoint and quantization outside the dense-packing regime -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

def middle_cutoff (c : ℕ) := 100*(2*(100*c+4)+2)^3*c + 12

theorem regime (s : Simple G) (c : ℕ) (large : middle_cutoff c ≤ Fintype.card V)
    (low : (Fintype.card V)^2 ≤ 4* #G + 4*c*Fintype.card V)
    (mid : Fintype.card V ≤ 100 * pk G)
    (cap : 100000 * pk G ≤ (Fintype.card V)^2) : cv G ≤ 2*pk G := by
  unfold middle_cutoff at large
  have n : 12 ≤ Fintype.card V := by omega
  by_cases k : c*Fintype.card V ≤ pk G
  · exact middle s 4 (by decide) n (by nlinarith) cap
  apply middle s (100*c+4) (by omega) n
  · nlinarith [Nat.mul_le_mul_left c mid]
  calc
    _ ≤ 100*(2*(100*c+4)+2)^3*(c*Fintype.card V) :=
      Nat.mul_le_mul_left _ (Nat.le_of_not_ge k)
    _ ≤ _ := by
      rw [← mul_assoc, sq]
      exact Nat.mul_le_mul_right _ (by omega)

/-- Explicit sufficient order for the two non-dense packing regimes. -/
def endpointOrder := 7000000000 + cutoff 7 (budget 4) + errorTerm 7 (budget 4) + middle_cutoff 3

/-- The §5 endpoint outside the dense-packing regime. The inequality
on ν is an additional hypothesis, not part of the written endpoint. -/
theorem near_mantel_sparse (G : SimpleGraph V)
    (large : endpointOrder ≤ Fintype.card V)
    (cap : 100000 * tuzaNu G ≤ (Fintype.card V)^2)
    (density : (Fintype.card V)^2 + 4*240540133549 ≤
      4* #(graphEdges G) + 12*Fintype.card V) : tuzaTau G ≤ 2 * tuzaNu G := by
  unfold endpointOrder at large
  rcases le_total (100*tuzaNu G) (Fintype.card V) with a|a
  · exact near_mantel_small G ((Nat.le_add_right _ _).trans large) a density
  have s : Simple (graphEdges G) := fun x e => G.loopless.irrefl x (mem_graphEdges.mp e)
  exact regime s 3 ((Nat.le_add_left _ _).trans large) (by omega) a cap

/-- Upper bound for all counterexamples outside the dense-packing
regime. The matching lower bound from any fixed example, with no
packing restriction, is `padding_lower`. -/
theorem quantization_sparse (s : Simple G) (bad : 2*pk G < cv G) (j : ℕ)
    (obs : Threshold G j) (cap : 100000 * pk G ≤ (Fintype.card V)^2)
    (large : 100*(j+2)+cutoff j (budget (j+1))+middle_cutoff j ≤ Fintype.card V) :
    4* #G + 2*j*Fintype.card V ≤ (Fintype.card V)^2+errorTerm j (budget (j+1)) := by
  rcases le_total (100*pk G) (Fintype.card V) with a|a
  · exact quantization_small s bad j obs a ((Nat.le_add_right _ _).trans large)
  have no : ¬ (Fintype.card V)^2 ≤ 4* #G + 4*j*Fintype.card V :=
    fun h => bad.not_ge (regime s j ((Nat.le_add_left _ _).trans large) h a cap)
  nlinarith [Nat.zero_le (errorTerm j (budget (j+1)))]

end
end TuzaFive
