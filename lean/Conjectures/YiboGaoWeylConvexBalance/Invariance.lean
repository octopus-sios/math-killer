import Conjectures.YiboGaoWeylConvexBalance.HeapInterval

/-! # Heap invariance for fully commutative tops

Renaming vertices by the same right inversion preserves every lower
set. This permits testing just one canonical word per top.
-/

namespace YiboGaoWeylConvexBalance.Cuts

open CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

open Ideals

variable {a : List B} {w : W}

noncomputable def wallEquiv (r : cs.IsReduced a) (h : cs.wordProd a = w) : Fin a.length ≃ {t : W // cs.IsRightInversion w t} :=
  Equiv.ofBijective (β := {t : W // cs.IsRightInversion w t})
    (fun i => ⟨wall cs a i,h ▸ (rightInvSeq_iff cs r _).mp (mem_wall cs a i)⟩)
    (by
      constructor
      · intro i j e
        exact wall_injective cs r (congrArg Subtype.val e)
      · rintro ⟨t,ht⟩
        rw [← h,← rightInvSeq_iff cs r] at ht
        obtain ⟨i,hi⟩ := exists_wall cs ht
        exact ⟨i,Subtype.ext hi⟩)

variable (r : cs.IsReduced a) (h : cs.wordProd a = w)

include r h in
private lemma closed_iff_cut (fc : FullyCommutative cs w) (I : Fin a.length → Bool) :
    Closed (heap M a) I ↔ ∃ v, Below cs w v ∧
      ∀ i, I i = true ↔ cs.IsRightInversion v (wall cs a i) := by
  subst w
  constructor
  · intro p
    obtain ⟨v,hv⟩ := (intervalIdeals cs r fc).surjective ⟨I,p⟩
    refine ⟨v.val,v.property,?_⟩
    intro i
    simpa only [hv] using intervalIdeals_apply cs r fc v i
  · rintro ⟨v,hv,eq⟩
    let u : Interval cs (π a) := ⟨v,hv⟩
    have e : I = (intervalIdeals cs r fc u).val :=
      funext fun i => Bool.eq_iff_iff.mpr ((eq i).trans (intervalIdeals_apply cs r fc u i).symm)
    rw [e]
    exact (intervalIdeals cs r fc u).property

include r h in
theorem same_heap {b : List B} (rb : cs.IsReduced b) (hb : cs.wordProd b = w)
    (fc : FullyCommutative cs w) : SameHeap (heap M a) (heap M b) := by
  let e := (wallEquiv cs r h).trans (wallEquiv cs rb hb).symm
  have matchWall (i : Fin a.length) : wall cs b (e i) = wall cs a i :=
    congrArg Subtype.val ((wallEquiv cs rb hb).apply_symm_apply (wallEquiv cs r h i))
  refine ⟨e,fun I => ?_⟩
  rw [closed_iff_cut cs rb hb fc, closed_iff_cut cs r h fc]
  constructor
  · rintro ⟨v,hv,eq⟩
    exact ⟨v,hv,fun i => by simpa only [matchWall,Function.comp_apply] using eq (e i)⟩
  · rintro ⟨v,hv,eq⟩
    refine ⟨v,hv,?_⟩
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [matchWall]
    exact eq i

end YiboGaoWeylConvexBalance.Cuts
