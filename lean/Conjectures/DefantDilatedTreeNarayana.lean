import Conjectures.DefantDilatedTreeNarayana.LC
import Conjectures.DefantDilatedTreeNarayana.Reflection
import Conjectures.DefantDilatedTreeNarayana.Tree

/-!
# Log-concavity of Narayana sums over arbitrarily dilated trees

Colin Defant, arXiv:2611.13479v2, Further Directions,
question `ques:dilatedTrees`, log-concavity part only.

The formal statement uses the edge-allocation parametrization of
lattice points. Root the tree anywhere and build it with `Tree.leaf`
(base = the given positive translation minus one) and `Tree.graft`
(join the two roots by an edge of dilation m, retaining the first
root). The two trees in a graft use disjoint vertices. Every split of
m allocates k to the second root and m-k to the first. On a tree the
real edge splits for a given lattice point are unique and integral:
at a leaf they are forced by the leaf coordinate minus its base,
and then one removes that leaf. The geometric bijection itself is not
needed in this formulation. Even zero dilations are allowed.
-/

noncomputable section
namespace TreeNarayana
open Polynomial Finset

/-- N_q, with exponents j+1 ranging from 1 through q when q is positive. -/
def narayana (q : ℕ) : Polynomial ℝ :=
  if q = 0 then 1 else ∑ j ∈ range q, monomial (j+1) (narCoeff q (j+1))

theorem narayana_eq (n : ℕ) :
    narayana (n+1) = X * dehom (walk n 0 0) := by
  ext a
  rw [narayana,ite_eq_right (by omega),finsetSum_coeff]
  cases a with
  | zero => simp [coeff_monomial]
  | succ a =>
    rw [coeff_X_mul, (walk_good n).coeff]
    simp only [coeff_monomial,Nat.succ.injEq]
    rw [sum_ite_eq']
    by_cases h : a ≤ n
    · rw [ite_eq_left (by simp [h]),walk_ballot n 0 a (n-a) (by omega),
        ballot_eq (show n=a+(n-a) by omega)]
    rw [ite_eq_right (by simp [h])]
    symm
    exact le_antisymm (le_of_not_gt fun hc => by
      have := (walk_pos ..).mp hc; omega) (walk_nn ..)

/-- Finite set of choices and the list of vertex coordinates for each.
The natural argument to `coords` is an additional contribution at
the root (from the external parent edge, zero for the whole tree). -/
structure Alloc where
  Index : Type
  finite : Fintype Index
  coords : Index → ℕ → List ℕ

attribute [instance] Alloc.finite

namespace Tree

def graftAlloc (t u : Alloc) (m : ℕ) : Alloc :=
  ⟨Fin (m+1) × u.Index × t.Index, inferInstance, fun (k,i,j) r =>
    u.coords i k.val ++ t.coords j (r+(m-k.val))⟩

def allocations : Tree → Alloc
  | leaf n => ⟨Unit, inferInstance, fun _ r => [n+r+1]⟩
  | graft t u m => graftAlloc t.allocations u.allocations m

def vertices : Tree → ℕ
  | leaf _ => 1
  | graft t u _ => t.vertices + u.vertices

/-- Sum over all independent edge splits, of the product over all vertices. -/
def polynomial (t : Tree) (r : ℕ) : Polynomial ℝ :=
  ∑ i : t.allocations.Index, ((t.allocations.coords i r).map narayana).prod

theorem poly_graft (t u : Tree) (m r : ℕ) :
    (graft t u m).polynomial r =
      ∑ k ∈ range (m+1), u.polynomial k * t.polynomial (r+(m-k)) := by
  change (∑ i : Fin (m+1) × u.allocations.Index × t.allocations.Index,
    ((u.allocations.coords i.2.1 i.1.val ++ t.allocations.coords i.2.2 (r+(m-i.1.val))).map
      narayana).prod) = _
  simp only [Fintype.sum_prod_type,List.map_append,List.prod_append]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  simp only [polynomial,sum_mul,mul_sum]
  rw [sum_comm]

theorem polynomial_eq (t : Tree) (r : ℕ) :
    t.polynomial r = X ^ t.vertices * dehom (t.calcK r 0 0) := by
  induction t generalizing r with
  | leaf n =>
    change (∑ _ : Unit, ([n+r+1].map narayana).prod) = _
    simp [vertices,calcK,narayana_eq]
  | graft t u m ih jh =>
    rw [poly_graft,vertices,calcK,map_sum,mul_sum]
    exact sum_congr rfl fun k _ => by rw [ih,jh,map_mul,pow_add]; ring

/-- The coefficient inequalities, including nonnegativity. -/
theorem log_concave (t : Tree) : LC (t.polynomial 0) := by
  rw [polynomial_eq]
  exact t.state.good.lc.shift _

/-- The positive terms occupy exactly this interval. -/
theorem support (t : Tree) (a : ℕ) :
    0 < (t.polynomial 0).coeff a ↔ t.vertices ≤ a ∧ a ≤ t.vertices + t.deg := by
  rw [polynomial_eq,coeff_X_pow_mul']
  split
  · rw [t.state.good.pos t.state.full]
    omega
  exact iff_of_false (lt_irrefl _) (by intro h; exact absurd h.1 (by assumption))

end Tree
end TreeNarayana
