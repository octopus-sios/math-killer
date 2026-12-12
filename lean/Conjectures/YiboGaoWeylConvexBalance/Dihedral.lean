import Conjectures.YiboGaoWeylConvexBalance.HeapInterval

/-! # The chain case in the actual Coxeter system -/

namespace YiboGaoWeylConvexBalance.Cuts

open CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

open Ideals

theorem chain_model (M : CoxeterMatrix B) (a : List B)
    (dep : ∀ i j, M (a.get i) (a.get j) ≠ 2) :
    SameHeap (dual (heap M a)) (chain a.length) := by
  refine ⟨Equiv.refl _,fun I => ?_⟩
  simp only [Closed,Equiv.refl_apply,Function.comp_apply,chain,dual,heap,decide_eq_true_eq]
  constructor
  · intro h x y lt
    exact h x y lt.1.le
  · intro h x y le
    rcases lt_or_eq_of_le le with lt|eq
    · exact h x y ⟨lt,dep x y⟩
    · rw [Fin.ext eq]; exact id

theorem chain_interval {a : List B} (ra : cs.IsReduced a) (fc : FullyCommutative cs (cs.wordProd a))
    (dep : ∀ i j, M (a.get i) (a.get j) ≠ 2) :
    BalanceThird cs (Below cs (cs.wordProd a)) ↔ a.length = 2 := by
  rw [interval_oneThird_iff cs ra fc,← dual_iff,(chain_model M a dep).oneThird_iff,chain_iff]

theorem dihedral {m : ℕ} (hm : 0 < m) (sys : CoxeterSystem (CoxeterMatrix.I m) W)
    {a : List (Fin 2)} (ra : sys.IsReduced a) (fc : FullyCommutative sys (sys.wordProd a)) :
    BalanceThird sys (Below sys (sys.wordProd a)) ↔ sys.length (sys.wordProd a) = 2 := by
  rw [ra.eq]
  exact chain_interval sys ra fc (by
    intro i j
    simp only [CoxeterMatrix.I,Matrix.of_apply]
    split <;> omega)

end YiboGaoWeylConvexBalance.Cuts
