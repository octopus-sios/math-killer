import Conjectures.YiboGaoWeylConvexBalance.Samples
import Conjectures.YiboGaoWeylConvexBalance.Counter

/-! # The classification from a covering list and exact cut checks -/

namespace YiboGaoWeylConvexBalance.Automaton

open Cuts CoxeterSystem

variable {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W)

noncomputable section

def census (M : CoxeterMatrix (Fin n)) (d : Masks n) (k : ℕ) :=
  ((d.words k 0 0).filter d.possible).all (keyMatch M)

theorem classify {d : Masks n} {k : ℕ} (ok : d.Correct M)
    (lt : d.count k 0 0 < 1000000) (check : census M d k = true)
    {a : List (Fin n)} (ra : cs.IsReduced a) (fc : FullyCommutative cs (cs.wordProd a)) :
    BalanceThird cs (Below cs (cs.wordProd a)) ↔ TemplateUnion (heap M a) := by
  refine ⟨fun h => ?_,template_interval cs ra fc⟩
  obtain ⟨b,hb,iso⟩ := Masks.heap_coverage cs ok lt ra fc
  have third := iso.oneThird_iff.mpr ((interval_oneThird_iff cs ra fc).mp h)
  have mem := List.mem_filter.mpr ⟨hb,Masks.possible_of_third ok third⟩
  exact .rename iso (matches_sound (List.all_eq_true.mp check _ mem))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem check_e6 : census CoxeterMatrix.E₆ e6 17 = true := by decide +kernel

theorem e6_classification (sys : CoxeterSystem CoxeterMatrix.E₆ W)
    {a : List (Fin 6)} (ra : sys.IsReduced a) (fc : FullyCommutative sys (sys.wordProd a)) :
    BalanceThird sys (Below sys (sys.wordProd a)) ↔ TemplateUnion (heap CoxeterMatrix.E₆ a) :=
  classify sys e6_correct (by rw [e6_count]; decide) check_e6 ra fc

end

end YiboGaoWeylConvexBalance.Automaton
