import Conjectures.YiboGaoWeylConvexBalance.Census
import Mathlib.Tactic.FinCases

/-! # Splitting the E₈ test by bottom label

Each separate kernel check is on one subtree of the covering search.
This controls peak memory without enumerating group elements.
-/

namespace YiboGaoWeylConvexBalance.Automaton

open Cuts CoxeterSystem

variable {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W)

noncomputable section

def part (M : CoxeterMatrix (Fin n)) (d : Masks n) (k : ℕ) (i : Fin n) : Bool :=
  let X := d.words k (d.nextZ 0 i) (d.nextO 0 0 i)
  ((X.map (fun b => b ++ [i])).filter d.possible).all (keyMatch M)

theorem by_parts (M : CoxeterMatrix (Fin n)) (d : Masks n) (k : ℕ)
    (checks : ∀ i, part M d k i = true) :
    census M d (k+1) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨mem,test⟩ := List.mem_filter.mp ha
  rw [Masks.words,List.mem_cons] at mem
  rcases mem with rfl|mem
  · simp [Masks.possible,Masks.rows] at test
  obtain ⟨i,_,inpart⟩ := List.mem_flatMap.mp mem
  split at inpart
  · exact List.all_eq_true.mp (checks i) _ (List.mem_filter.mpr ⟨inpart,test⟩)
  · contradiction

private abbrev octant := part CoxeterMatrix.E₈ e8 29

set_option maxHeartbeats 12800000
set_option maxRecDepth 16384

private theorem part0 : octant 0 = true := by decide +kernel
private theorem part1 : octant 1 = true := by decide +kernel
private theorem part2 : octant 2 = true := by decide +kernel
private theorem part3 : octant 3 = true := by decide +kernel
private theorem part4 : octant 4 = true := by decide +kernel
private theorem part5 : octant 5 = true := by decide +kernel
private theorem part6 : octant 6 = true := by decide +kernel
private theorem part7 : octant 7 = true := by decide +kernel

theorem check_e8 : census CoxeterMatrix.E₈ e8 30 = true := by
  apply by_parts
  intro i
  fin_cases i
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7

theorem e8_classification (sys : CoxeterSystem CoxeterMatrix.E₈ W)
    {a : List (Fin 8)} (ra : sys.IsReduced a) (fc : FullyCommutative sys (sys.wordProd a)) :
    BalanceThird sys (Below sys (sys.wordProd a)) ↔ TemplateUnion (heap CoxeterMatrix.E₈ a) :=
  classify sys e8_correct (by rw [e8_count]; decide) check_e8 ra fc

end

end YiboGaoWeylConvexBalance.Automaton
