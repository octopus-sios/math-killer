import Conjectures.YiboGaoWeylConvexBalance.Factors
import Conjectures.YiboGaoWeylConvexBalance.FiniteRank
import Conjectures.YiboGaoWeylConvexBalance.TypeA
import Conjectures.YiboGaoWeylConvexBalance.Dihedral
import Conjectures.YiboGaoWeylConvexBalance.Classical
import Conjectures.YiboGaoWeylConvexBalance.Census
import Conjectures.YiboGaoWeylConvexBalance.Small
import Conjectures.YiboGaoWeylConvexBalance.E7Census
import Conjectures.YiboGaoWeylConvexBalance.E8Census

namespace YiboGaoWeylConvexBalance

/-! Equality for fully commutative intervals, including disconnected
finite Coxeter diagrams. The quantifiers here are over the actual
system and reduced expression. No classification or geometric
representation hypothesis is required. -/

open Ideals Path Cuts Peaks Automaton

namespace Diagram

private lemma all_dep {n : ℕ} {N : CoxeterMatrix (Fin n)} (dep : ∀ i j, N i j ≠ 2) :
    Solved N := by
  intro a _ _ h
  have two : a.length = 2 := (chain_iff _).mp
    ((chain_model N a (fun i j => dep _ _)).oneThird_iff.mp ((dual_iff _).mpr h))
  refine TemplateUnion.reverse (E := dual (heap N a)) (.rename ?_ .two)
  apply same_of_edges (finCongr two.symm)
  intro i j
  apply Bool.eq_iff_iff.mpr
  simp only [p₂,dual,heap,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq]
  have lt : (finCongr two.symm i < finCongr two.symm j) ↔ i.val < j.val := Iff.rfl
  rw [lt]
  exact ⟨fun g => ⟨by omega,dep _ _⟩,fun g => by omega⟩

theorem standard_solved {n : ℕ} (N : CoxeterMatrix (Fin n)) (k : Standard N) :
    Solved N := by
  cases k with
  | pair m hm =>
    apply all_dep
    intro i j
    simp only [CoxeterMatrix.I,Matrix.of_apply]
    split <;> omega
  | path n =>
    intro a ra fc h'
    exact (typeA_classification _ ra fc).mp ((interval_oneThird_iff _ ra fc).mpr h')
  | bend n =>
    intro a ra fc h'
    exact (typeB_classification _ ra fc).mp ((interval_oneThird_iff _ ra fc).mpr h')
  | fork n h =>
    intro a ra fc h'
    exact (typeD_classification h _ ra fc).mp ((interval_oneThird_iff _ ra fc).mpr h')
  | e6 =>
    intro a ra fc h'
    exact (e6_classification _ ra fc).mp ((interval_oneThird_iff _ ra fc).mpr h')
  | e7 =>
    intro a ra fc h'
    exact (e7_classification _ ra fc).mp ((interval_oneThird_iff _ ra fc).mpr h')
  | e8 =>
    intro a ra fc h'
    exact (e8_classification _ ra fc).mp ((interval_oneThird_iff _ ra fc).mpr h')
  | f4 =>
    intro a ra fc h'
    exact (f4_classification _ ra fc).mp ((interval_oneThird_iff _ ra fc).mpr h')
  | h3 =>
    intro a ra fc h'
    exact (h3_classification _ ra fc).mp ((interval_oneThird_iff _ ra fc).mpr h')
  | h4 =>
    intro a ra fc h'
    exact (h4_classification _ ra fc).mp ((interval_oneThird_iff _ ra fc).mpr h')

end Diagram

namespace Cuts

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem finite_classification [Finite W] (cs : CoxeterSystem M W)
    {a : List B} (ra : cs.IsReduced a) (fc : FullyCommutative cs (cs.wordProd a)) :
    BalanceThird cs (Below cs (cs.wordProd a)) ↔ TemplateUnion (heap M a) := by
  have := Diagram.finite_rank M cs
  let _ := Fintype.ofFinite B
  exact ⟨fun h => Diagram.assemble_factors cs Diagram.standard_solved ra fc
    ((interval_oneThird_iff cs ra fc).mp h),template_interval cs ra fc⟩

end Cuts

end YiboGaoWeylConvexBalance
