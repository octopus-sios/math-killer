import Conjectures.YiboGaoWeylConvexBalance.Bridge
import Conjectures.YiboGaoWeylConvexBalance.BoxBM

namespace YiboGaoWeylConvexBalance.Caps

/-! Universal bounds on arbitrary geodesically convex sets. -/

variable {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B}

/-- One eighth, with no restriction on the diagram or the support. -/
theorem uniform (cs : CoxeterSystem M W) {C : Finset W}
    (cv : Cuts.Convex cs C) (hn : 1 < C.card) : Cuts.AtLeast cs C 8 := by
  have cmp (n : ℕ) (h : 9 ≤ n) : BM (Fin n) := by
    letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    unfold BM
    intro A B C ha hb hc ca cb cc pa pb u v a b hu hv ua vb an bn ab h
    exact boxBM ha hb hc ca cb cc pa pb hu hv ua vb an bn ab h
  exact uniform_of_BM cmp cs cv hn

/-- The sharper exponential bound for the fork diagram. -/
theorem fork {n : ℕ} (cs : CoxeterSystem (Peaks.forkD n) W)
    {C : Finset W} (cv : Cuts.Convex cs C) (hn : 1 < C.card) : Cuts.RealCut cs C := by
  refine fork_of_BM ?_ cs cv hn
  unfold BM
  intro A B C ha hb hc ca cb cc pa pb u v a b hu hv ua vb an bn ab h
  exact boxBM ha hb hc ca cb cc pa pb hu hv ua vb an bn ab h

end YiboGaoWeylConvexBalance.Caps

namespace YiboGaoWeylConvexBalance.Cuts

/-! The two bounds explicitly in terms of reflection counts. -/

open Real

variable {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B}

theorem convex_one_eighth (cs : CoxeterSystem M W) {C : Finset W}
    (cv : Cuts.Convex cs C) (hn : 1 < C.card) :
    ∃ t, cs.IsReflection t ∧ C.card ≤ 8 * minority cs (· ∈ C) t :=
  Caps.uniform cs cv hn

/-- D has rank n+1, in the actual fork diagram. -/
theorem convex_D {n : ℕ} (cs : CoxeterSystem (Peaks.forkD n) W)
    {C : Finset W} (cv : Cuts.Convex cs C) (hn : 1 < C.card) :
    ∃ t, cs.IsReflection t ∧ (C.card : ℝ) ≤
      2 * exp (7/6) * minority cs (· ∈ C) t :=
  Caps.fork cs cv hn

end YiboGaoWeylConvexBalance.Cuts
