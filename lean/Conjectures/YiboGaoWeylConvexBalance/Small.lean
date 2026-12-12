import Conjectures.YiboGaoWeylConvexBalance.Sweep
import Mathlib.Tactic.FinCases

/-! # The finite tests for B₅, D₅, F₄, H₃ and H₄

As with the E diagrams the counts bound the covering languages;
the classification is about all actual FC intervals and both directions
are proved. We use the fork from the source for D, with no bond between
the prongs of the fork.
-/

namespace YiboGaoWeylConvexBalance.Automaton

open Cuts CoxeterSystem

variable {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W)

def fork5 : CoxeterMatrix (Fin 5) where
  M := !![1,3,2,2,2; 3,1,3,2,2; 2,3,1,3,3; 2,2,3,1,2; 2,2,3,2,1]
  off_diagonal := by intro i j; fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def b5 : Masks 5 :=
  ⟨![28,24,17,3,7], ![2,5,10,4,0]⟩

lemma b5_correct : b5.Correct (CoxeterMatrix.B 5) := by unfold Masks.Correct; decide +kernel

def b5Bond : Bond (CoxeterMatrix.B 5) := ⟨3,4,by decide +kernel,by decide +kernel⟩

theorem b5_count : b5Bond.scan b5 16 0 0 [] = 293 := by decide +kernel

theorem b5_classification (sys : CoxeterSystem (CoxeterMatrix.B 5) W)
    {a : List (Fin 5)} (ra : sys.IsReduced a) (fc : FullyCommutative sys (sys.wordProd a)) :
    BalanceThird sys (Below sys (sys.wordProd a)) ↔ TemplateUnion (heap (CoxeterMatrix.B 5) a) :=
  Bond.classify sys b5Bond b5 b5_correct (k := 16) (by rw [b5_count]; decide) ra fc

def f4 : Masks 4 :=
  ⟨![12,8,1,3], ![2,1,8,4]⟩

lemma f4_correct : f4.Correct CoxeterMatrix.F₄ := by unfold Masks.Correct; decide +kernel

def f4Bond : Bond CoxeterMatrix.F₄ := ⟨1,2,by decide +kernel,by decide +kernel⟩

theorem f4_count : f4Bond.scan f4 11 0 0 [] = 106 := by decide +kernel

theorem f4_classification (sys : CoxeterSystem CoxeterMatrix.F₄ W)
    {a : List (Fin 4)} (ra : sys.IsReduced a) (fc : FullyCommutative sys (sys.wordProd a)) :
    BalanceThird sys (Below sys (sys.wordProd a)) ↔ TemplateUnion (heap CoxeterMatrix.F₄ a) :=
  Bond.classify sys f4Bond f4 f4_correct (k := 11) (by rw [f4_count]; decide) ra fc

def h3 : Masks 3 :=
  ⟨![4,0,1], ![2,1,0]⟩

lemma h3_correct : h3.Correct CoxeterMatrix.H₃ := by unfold Masks.Correct; decide +kernel

def h3Bond : Bond CoxeterMatrix.H₃ := ⟨1,2,by decide +kernel,by decide +kernel⟩

theorem h3_count : h3Bond.scan h3 11 0 0 [] = 44 := by decide +kernel

theorem h3_classification (sys : CoxeterSystem CoxeterMatrix.H₃ W)
    {a : List (Fin 3)} (ra : sys.IsReduced a) (fc : FullyCommutative sys (sys.wordProd a)) :
    BalanceThird sys (Below sys (sys.wordProd a)) ↔ TemplateUnion (heap CoxeterMatrix.H₃ a) :=
  Bond.classify sys h3Bond h3 h3_correct (k := 11) (by rw [h3_count]; decide) ra fc

def h4 : Masks 4 :=
  ⟨![12,8,1,3], ![2,5,2,0]⟩

lemma h4_correct : h4.Correct CoxeterMatrix.H₄ := by unfold Masks.Correct; decide +kernel

def h4Bond : Bond CoxeterMatrix.H₄ := ⟨2,3,by decide +kernel,by decide +kernel⟩

theorem h4_count : h4Bond.scan h4 17 0 0 [] = 195 := by decide +kernel

theorem h4_classification (sys : CoxeterSystem CoxeterMatrix.H₄ W)
    {a : List (Fin 4)} (ra : sys.IsReduced a) (fc : FullyCommutative sys (sys.wordProd a)) :
    BalanceThird sys (Below sys (sys.wordProd a)) ↔ TemplateUnion (heap CoxeterMatrix.H₄ a) :=
  Bond.classify sys h4Bond h4 h4_correct (k := 17) (by rw [h4_count]; decide) ra fc

def d5 : Masks 5 :=
  ⟨![28,24,1,19,11], ![2,5,26,4,4]⟩

lemma d5_correct : d5.Correct fork5 := by unfold Masks.Correct; decide +kernel

lemma check_d5 : census fork5 d5 11 = true := by decide +kernel

theorem d5_count : d5.count 11 0 0 = 167 := by decide +kernel

theorem d5_classification (sys : CoxeterSystem fork5 W)
    {a : List (Fin 5)} (ra : sys.IsReduced a) (fc : FullyCommutative sys (sys.wordProd a)) :
    BalanceThird sys (Below sys (sys.wordProd a)) ↔ TemplateUnion (heap fork5 a) :=
  classify sys d5_correct (k := 11) (by rw [d5_count]; decide) check_d5 ra fc

end YiboGaoWeylConvexBalance.Automaton
