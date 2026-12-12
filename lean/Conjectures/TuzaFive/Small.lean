import Conjectures.TuzaFive.Reduction
import Conjectures.TuzaFive.Lower

/-! ## Quantization and endpoint for small packing number -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

def errorTerm (j k : ℕ) := j^2 + 4*j*(3*k*(6*k+2))+4*k

def cutoff (j k : ℕ) := 3 * (3*k*(6*k+2))+j+1

/-- All counterexamples with packing number at most n/100 satisfy the
upper quantization law if j is a lower bound on the deletion number
of every counterexample. -/
theorem quantization_small (s : Simple G) (bad : 2*pk G < cv G) (j : ℕ)
    (obs : Threshold G j) (small : 100*pk G ≤ Fintype.card V)
    (large : 100*(j+2)+cutoff j (budget (j+1)) ≤ Fintype.card V) :
    4*#G + 2*j*Fintype.card V ≤ (Fintype.card V)^2+errorTerm j (budget (j+1)) := by
  by_cases low : (Fintype.card V)^2 ≤ 4*#G + 4*j*Fintype.card V
  · obtain ⟨H,sub,p,b,k,e⟩ := peel_bound s bad j (by omega) low small
    have := core_bound s (j := j) (fun _ a _ => obs _ (a.trans sub)) sub p b (budget (j+1))
      k (by omega) ((Nat.le_add_left _ _).trans large)
    unfold errorTerm; omega
  nlinarith [Nat.zero_le (errorTerm j (budget (j+1)))]

theorem endpoint_finish {H : Ed V} (s : Simple G) (sub : H ⊆ G)
    (p : Flat H) (bad : 2*pk H < cv H) (k : ℕ) (bound : pk H ≤ k)
    (lost : #G ≤ #H + pk H)
    (large : 7000000000 + cutoff 7 k + errorTerm 7 k ≤ Fintype.card V)
    (density : (Fintype.card V)^2 + 4*240540133549 ≤ 4*#G + 12*Fintype.card V) :
    False := by
  by_cases small : pk H ≤ 10935
  · have := core_bound s (j := 6) (fun _ a _ => six_threshold _ s _ (a.trans sub)) sub p bad
      10935 small (by omega) (by omega)
    omega
  have obs : SameThreshold H 7 := by
    intro D d eq b S t
    by_contra! h
    have m := gap_six (s.mono (d.trans sub)) t b (by omega)
    unfold pk at m
    rw [eq] at m
    exact small m
  have lim : cutoff 7 k ≤ Fintype.card V := by omega
  have := core_bound s obs sub p bad k bound (by omega) lim
  unfold errorTerm at large
  omega

/-- The §5 endpoint under the linear packing bound, including the
whole sublinear packing regime of §3. Only this extra packing
restriction, not an external theorem or codegree condition, is used. -/
theorem near_mantel_small (G : SimpleGraph V)
    (large : 7000000000 + cutoff 7 (budget 4) + errorTerm 7 (budget 4) ≤ Fintype.card V)
    (small : 100 * tuzaNu G ≤ Fintype.card V)
    (density : (Fintype.card V)^2 + 4*240540133549 ≤
      4*#(graphEdges G) + 12*Fintype.card V) : tuzaTau G ≤ 2 * tuzaNu G := by
  by_contra! bad
  have s : Simple (graphEdges G) := fun x e => G.loopless.irrefl x (mem_graphEdges.mp e)
  obtain ⟨H,sub,p,b,k,l⟩ := peel_bound s bad 3 (by omega) (by omega) small
  exact endpoint_finish s sub p b _ k l large density

end
end TuzaFive
