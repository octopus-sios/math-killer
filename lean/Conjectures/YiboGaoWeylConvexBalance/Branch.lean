import Conjectures.YiboGaoWeylConvexBalance.Census
import Mathlib.Tactic.FinCases

/-! # Kernel checking the census in smaller subtrees

The suffix a is already fixed. Enumerate just the remaining prefix,
from the corresponding masks. A split checks a itself and gives one
obligation per possible next letter. This lets memory-intensive
subtrees be checked in separate kernel calls.
-/

namespace YiboGaoWeylConvexBalance.Automaton

open Cuts CoxeterSystem

variable {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W)

noncomputable section

def subtree (M : CoxeterMatrix (Fin n)) (d : Masks n)
    (k z o : ℕ) (a : List (Fin n)) : Bool :=
  (((d.words k z o).map (· ++ a)).filter d.possible).all (keyMatch M)

theorem at_root {d : Masks n} {k : ℕ}
    (h : subtree M d k 0 0 [] = true) : census M d k = true := by
  simpa [subtree,census] using h

theorem descend {d : Masks n} {k z o : ℕ} {a : List (Fin n)}
    (here : d.possible a = true → keyMatch M a = true)
    (step : ∀ i, d.allow z o i = true →
      subtree M d k (d.nextZ z i) (d.nextO z o i) (i::a) = true) :
    subtree M d (k+1) z o a = true := by
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨mem,test⟩ := List.mem_filter.mp hb
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  rw [Masks.words,List.mem_cons] at hv
  rcases hv with rfl|hv
  · exact here test
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hv
  split at h
  · next hi =>
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    apply List.all_eq_true.mp (step i hi)
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨u,hu,by simp⟩,test⟩
  · contradiction

end

end YiboGaoWeylConvexBalance.Automaton
