import Conjectures.YiboGaoWeylConvexBalance.Branch

/-! # The complete test for E₇ -/

namespace YiboGaoWeylConvexBalance.Automaton

open Cuts CoxeterSystem

variable {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W)

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 16384 in
theorem check_e7 : census CoxeterMatrix.E₇ e7 28 = true := by
  apply at_root
  apply descend
  · decide +kernel
  intro i
  fin_cases i <;> decide +kernel

theorem e7_classification (sys : CoxeterSystem CoxeterMatrix.E₇ W)
    {a : List (Fin 7)} (ra : sys.IsReduced a) (fc : FullyCommutative sys (sys.wordProd a)) :
    BalanceThird sys (Below sys (sys.wordProd a)) ↔ TemplateUnion (heap CoxeterMatrix.E₇ a) :=
  classify sys e7_correct (by rw [e7_count]; decide) check_e7 ra fc

end YiboGaoWeylConvexBalance.Automaton
