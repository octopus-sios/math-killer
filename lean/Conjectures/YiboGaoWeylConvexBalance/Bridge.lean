import Conjectures.YiboGaoWeylConvexBalance.Cake
import Conjectures.YiboGaoWeylConvexBalance.Law

namespace YiboGaoWeylConvexBalance.Caps

/-! Constructing the normalized cap distribution from the
Brunn–Minkowski volume comparison. -/

open MeasureTheory Set Real

theorem capLaw {ι : Type} [Fintype ι] [Nonempty ι] (bm : BM ι) : CapLaw ι := by
  intro Q i k cv p left right
  obtain ⟨x,hx,lx⟩ := left
  obtain ⟨y,hy,ry⟩ := right
  obtain ⟨u,hu,low⟩ := k.exists_isMinOn ⟨x,hx⟩ (continuous_apply i).continuousOn
  obtain ⟨v,hv,high⟩ := k.exists_isMaxOn ⟨y,hy⟩ (continuous_apply i).continuousOn
  have l : u i ≤ -1 := (low hx).trans_eq lx
  have r : 1 ≤ v i := ry.symm.trans_le (high hy)
  refine ⟨{
    l := u i
    r := v i
    left := l
    right := r
    F := fraction Q i
    cont := cap_continuous k i
    root := root Q i
    nn := fun _ _ => div_nonneg (rpow_nonneg measureReal_nonneg _)
      (rpow_nonneg measureReal_nonneg _)
    pow := fun s _ => root_pow Q i s
    origin := rfl
    full := ?_
    le := ?_
    mean := layer k i (by linarith) (fun _ h => low h) (fun _ h => high h) p
    secant := secant bm k cv ⟨u,hu,rfl⟩
    dilation := dilation k cv p ⟨y,hy,ry⟩ }⟩
  · intro t h
    have e : cap Q i t = Q := inter_eq_left.mpr (fun z hz => (high hz).trans h)
    rw [fraction,e,div_self p.ne']
  · intro t
    rw [fraction,div_le_iff₀ p,one_mul]
    exact measureReal_mono inter_subset_left k.measure_lt_top.ne

theorem uniform_of_BM (bm : ∀ n : ℕ, 9 ≤ n → BM (Fin n))
    {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {C : Finset W} (cv : Cuts.Convex cs C) (hn : 1 < C.card) :
    Cuts.AtLeast cs C 8 := by
  by_contra bad
  obtain ⟨n,h,fail⟩ := reduction cs cv hn bad
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  exact fail (capLaw (bm _ h))

theorem fork_of_BM {n : ℕ} (bm : BM (Fin (n+1)))
    {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (Peaks.forkD n) W)
    {C : Finset W} (cv : Cuts.Convex cs C) (hn : 1 < C.card) : Cuts.RealCut cs C := by
  by_contra bad
  exact reductionD cs cv hn bad (capLaw bm)

end YiboGaoWeylConvexBalance.Caps
