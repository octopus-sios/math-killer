import Conjectures.YiboGaoWeylConvexBalance.BPeak
import Conjectures.YiboGaoWeylConvexBalance.Runs
import Conjectures.YiboGaoWeylConvexBalance.Components

/-! # Reduction on each occupied run of a fully commutative word -/

namespace YiboGaoWeylConvexBalance.Peaks

open Cuts Ideals CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable {n : ℕ} {d : Bool} {l : B → ℕ} {a : List B}

open Path Strip Walls

noncomputable section
open Classical

/-- A disjoint-run decomposition of a word heap. In the second
alternative of `model`, `Seam.fibre` is the encoding by a regular
walk and one terminal ideal. No gap hypothesis is needed to get
this encoding. Only the width bound needs the balance condition. -/
structure Reduction {X : Type} [LinearOrder X] [Fintype X] (E : Edges X)
    (L : X → ℕ) (n : ℕ) (d : Bool) : Prop where
  cover : ∀ x, ∃ b c, Window L n b c ∧ withinCols L b c x
  separate : ∀ b c, Window L n b c →
    SameHeap (Ideals.union (Window.bandE E L b c)
      (Path.restrict E fun x => ¬withinCols L b c x)) E
  model : ∀ b c, Window L n b c →
    (∃ G, SameHeap G (Window.bandE E L b c) ∧ Strip G (shift L b c) (c-b)) ∨
    ∃ q x y, Seam (Window.bandE E L b c) (shift L b c)
      (c-b) (if c = n then d else false) q x y
  width : Sparse E → ∀ b c, Window L n b c →
    c-b + (if c = n then d else false).toNat ≤ 5

theorem Laws.reduce {X : Type} [LinearOrder X] [Fintype X] {E : Edges X}
    {L : X → ℕ} (h : Laws E L n d) : Reduction E L n d where
  cover := h.locate
  separate b c w := split_edges (withinCols L b c) (w.apart h)
  model b c w := (w.laws h).decompose w.full
  width hs b c w := by
    have iso := split_edges (withinCols L b c) (w.apart h)
    exact (w.laws h).width w.full (sparse_split (sparse_of_same iso hs)).1

theorem reduction (beam : Beam M l n d) (r : cs.IsReduced a)
    (fc : FullyCommutative cs (cs.wordProd a)) :
    Reduction (dual (heap M a)) (label l a) n d :=
  (beam.laws cs r fc).reduce

theorem interval_width (beam : Beam M l n d) (r : cs.IsReduced a)
    (fc : FullyCommutative cs (cs.wordProd a))
    (eq : BalanceThird cs (Below cs (cs.wordProd a))) {b c : ℕ}
    (w : Window (label l a) n b c) : c-b + (if c = n then d else false).toNat ≤ 5 :=
  (reduction cs beam r fc).width
    ((dual_iff _).mpr ((interval_oneThird_iff cs r fc).mp eq)).2.1 b c w

end
end YiboGaoWeylConvexBalance.Peaks
