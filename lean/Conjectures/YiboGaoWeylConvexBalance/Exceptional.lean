import Conjectures.YiboGaoWeylConvexBalance.Machine

/-!
# Simply-laced exceptional diagrams: covering-language census

The numbers here are counts of all accepting paths of the automaton
(including the empty word); `Masks.cover` proves that *every* FC
element is represented. This is the coverage and depth stage, not a
claim that the balance tests on these candidates have been replayed.
-/

namespace YiboGaoWeylConvexBalance.Automaton

open Cuts CoxeterSystem

variable {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W)

def e6 : Masks 6 :=
  ⟨![58,53,50,33,7,15], ![4,8,9,22,40,16]⟩

lemma e6_correct : e6.Correct CoxeterMatrix.E₆ := by
  unfold Masks.Correct
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem e6_count : e6.count 17 0 0 = 662 := by
  decide +kernel

def e7 : Masks 7 :=
  ⟨![122,117,114,97,71,15,31], ![4,8,9,22,40,80,32]⟩

lemma e7_correct : e7.Correct CoxeterMatrix.E₇ := by
  unfold Masks.Correct
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem e7_count : e7.count 28 0 0 = 2670 := by
  decide +kernel

def e8 : Masks 8 :=
  ⟨![250,245,242,225,199,143,31,63], ![4,8,9,22,40,80,160,64]⟩

lemma e8_correct : e8.Correct CoxeterMatrix.E₈ := by
  unfold Masks.Correct
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem e8_count : e8.count 30 0 0 = 10846 := by
  decide +kernel

theorem e6_length (sys : CoxeterSystem CoxeterMatrix.E₆ W)
    {w : W} (fc : FullyCommutative sys w) : sys.length w ≤ 16 := by
  have lt := Masks.length_bound sys e6_correct
    (show e6.count 17 0 0 < 1000000 by rw [e6_count]; decide) fc
  omega

theorem e7_length (sys : CoxeterSystem CoxeterMatrix.E₇ W)
    {w : W} (fc : FullyCommutative sys w) : sys.length w ≤ 27 := by
  have lt := Masks.length_bound sys e7_correct
    (show e7.count 28 0 0 < 1000000 by rw [e7_count]; decide) fc
  omega

theorem e8_length (sys : CoxeterSystem CoxeterMatrix.E₈ W)
    {w : W} (fc : FullyCommutative sys w) : sys.length w ≤ 29 := by
  have lt := Masks.length_bound sys e8_correct
    (show e8.count 30 0 0 < 1000000 by rw [e8_count]; decide) fc
  omega

end YiboGaoWeylConvexBalance.Automaton
