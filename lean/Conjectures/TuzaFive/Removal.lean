import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Conjectures.TuzaFive.Cheap

/-! ## Repairing arbitrary underpaid subgraphs by triangle removal -/
open Finset TuzaBound
open scoped Classical
noncomputable section
namespace TuzaFive
namespace Smooth
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : Ed V} {w : Ed V → ℝ}
  {l d : ℝ} {a b e : Sym2 V} {T : Ed V}

open SimpleGraph

theorem clique_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(G.cliqueFinset 3) ≤ #(graphTriangles G) := by
  have sub : G.cliqueFinset 3 ⊆ (graphTriangles G).image vertices := by
    intro U h
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp h)
    refine mem_image.mpr ⟨_,mem_graphTriangles_iff.mpr ⟨x,y,z,xy,xz,yz,rfl⟩,?_⟩
    ext a
    simp [vertices,Sym2.mem_iff]
    tauto
  exact (card_le_card sub).trans card_image_le

theorem cheap_removal (s : Simple H) (sub : H ⊆ G)
    (lt : (#(trianglesOn H) : ℝ) < triangleRemovalBound d * (Fintype.card V : ℝ)^3) :
    (cv G : ℝ) + #H ≤ #G + d*(Fintype.card V : ℝ)^2 := by
  let L := asGraph H s
  have eq : graphEdges L = H := asGraph_edges _ _
  have small : (#(L.cliqueFinset 3) : ℝ) < triangleRemovalBound d * (Fintype.card V : ℝ)^3 := by
    apply lt_of_le_of_lt (Nat.cast_le.mpr (clique_le L))
    rw [graphTriangles,eq]
    exact lt
  obtain ⟨M,ml,inst,n,t⟩ := triangle_removal small
  have p : graphEdges M ⊆ H := by
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact ml (pair_mem_graphEdges.mp he)
  have no : cv G ≤ #(G \ graphEdges M) := by
    apply cover
    intro x y z xy xz yz
    by_contra! h
    have m (a b) (e : s(a,b) ∈ G) (k : s(a,b) ∉ G \ graphEdges M) : M.Adj a b :=
      pair_mem_graphEdges.mp (by simpa [e] using k)
    exact t {x,y,z} (is3Clique_triple_iff.mpr ⟨m _ _ xy h.1,m _ _ xz h.2.1,m _ _ yz h.2.2⟩)
  have cards : (#(G \ graphEdges M) : ℝ) + #(graphEdges M) = #G :=
    by exact_mod_cast card_sdiff_add_card_eq_card (p.trans sub)
  have eL : L.edgeFinset = H := by
    rw [← eq];ext; simp
  have eM : M.edgeFinset = graphEdges M := by ext; simp
  rw [eL,eM] at n
  push_cast at n
  linarith [show (cv G : ℝ) ≤ #(G \ graphEdges M) by exact_mod_cast no]

theorem sq_bound (_s : Simple G) : (#G : ℝ) ≤ (Fintype.card V:ℝ)^2 := by
  have sub : G ⊆ Links G univ univ := by
    intro e he
    induction e using Sym2.ind with
    | _ a b => exact inLinks he (mem_univ _) (mem_univ _)
  have := (card_le_card sub).trans (links_size (G := G) (X := univ) (Y := univ)
    (fun _ _ => card_le_card inter_subset_right))
  rw [card_univ] at this
  rw [sq]; exact_mod_cast this

theorem Best.clean (h : Best G w l d) (p : Param l d) (s : Simple G)
    (n : 2*l < triangleRemovalBound d*d*Fintype.card V) :
    Clean G (inflate G w d) (d*(Fintype.card V:ℝ)^2) := by
  intro H sub low
  apply cheap_removal (s.mono sub) sub
  apply lt_of_mul_lt_mul_right _ p.pos.le
  have pos : 0 < (Fintype.card V:ℝ) := by
    by_contra! k
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (triangleRemovalBound_pos p.pos).le p.pos.le) k
    linarith [p.lp]
  linarith only [h.few p s sub low,
    mul_lt_mul_of_pos_right n (pow_pos pos 2),mul_le_mul_of_nonneg_left (sq_bound s) p.lp.le]

end Smooth
end TuzaFive
end
