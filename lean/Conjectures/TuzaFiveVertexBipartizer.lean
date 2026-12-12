import Conjectures.TuzaFive.Rotate

/-!
# Tuza's inequality for graphs with a five-vertex bipartizer

See `results/tuza-five-vertex-bipartizer/SOURCE.tex`, Conjecture 1.1.
This proves the structural result of §§1–2 of the accompanying proof,
including an internal proof of the small-order cases. The hypothesis only
asks for a two-coloring off the exceptional vertices. Both graph parameters
are those of `TuzaConjecture`; see `le_tuzaNu_iff_adj` and `tuzaTau_le_iff`.
-/
open Finset TuzaBound

namespace TuzaFive
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Every deletion set of size at most five fails in a critical graph. -/
theorem Critical.obstruction {G : Ed V} (p : Critical G) {s : Finset V}
    (k : #s ≤ 5) (b : Two (J G (univ \ s))) : False := by
  obtain ⟨S,T,h,t,n⟩ := p.partition k b
  have sm : #T ≤ 4 := by
    rcases h.little t with l|⟨_,x,hx,z⟩
    · exact l
    exact (h.last_iso hx z t).elim
  have small : #(active G) ≤ 9 := by omega
  have dense : Dense G := by
    refine ⟨small,?_⟩
    intro x hx
    have := p.degree (mem_active.mp hx)
    by_contra! a
    exact p.notFive small (show #(nb G x) = 5 by omega)
  have no (x) (hx : x ∈ T) : 1 ≤ q (J G T) x := by
    by_contra! e
    exact h.last_iso hx (by omega) t
  by_cases a : 4 ≤ #(J G T)
  · exact h.four_cycle dense t a
  have m : #(J G T) ≠ 3 := h.noThree t
  have := p.large
  exact h.dense_low dense t no (card_pos.mp (by omega)) (by omega)

end TuzaFive

/-- Tuza for all finite simple graphs becoming bipartite after deletion
of at most five vertices. No density or codegree condition. -/
theorem tuza_five_vertex_bipartizer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : ∃ S : Finset V, S.card ≤ 5 ∧
      ∃ c : V → Bool, ∀ x y, x ∉ S → y ∉ S → G.Adj x y → c x ≠ c y) :
    tuzaTau G ≤ 2 * tuzaNu G := by
  obtain ⟨S,k,b⟩ := h
  by_contra! bad
  obtain ⟨D,_,p,t⟩ := TuzaFive.witness G (s := S) b bad
  exact p.obstruction k t
