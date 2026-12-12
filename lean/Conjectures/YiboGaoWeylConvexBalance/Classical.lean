import Conjectures.YiboGaoWeylConvexBalance.Assemble
import Conjectures.YiboGaoWeylConvexBalance.Families
import Conjectures.YiboGaoWeylConvexBalance.Six
import Conjectures.YiboGaoWeylConvexBalance.TraceBound

/-! # Equality in types B and D at arbitrary rank

Every occupied run with the gap condition has at most six order
ideals. Apply the six-ideal test to the actual restricted dependence
graph, then combine runs. No parabolic group identification or
connected-support hypothesis is required.
-/

namespace YiboGaoWeylConvexBalance.Peaks

open Path Strip Ideals Cuts

variable {X : Type} [LinearOrder X] [Fintype X] {L : X → ℕ} {E : Edges X}
  {d : Bool} {n b c : ℕ}

omit [LinearOrder X] [Fintype X] in
lemma Window.unique {s t : ℕ} (u : Window L n b c) (v : Window L n s t)
    {x : X} (hx : withinCols L b c x) (hy : withinCols L s t x) :
    (b,c) = (s,t) := by
  obtain ⟨bx,xc⟩ := hx
  obtain ⟨sx,xt⟩ := hy
  congr 1
  · rcases lt_trichotomy b s with lt|eq|gt
    · obtain ⟨y,e⟩ := u.hit s lt (by omega)
      exact False.elim (v.first y e)
    · exact eq
    · obtain ⟨y,e⟩ := v.hit b gt (by omega)
      exact False.elim (u.first y e)
  · rcases lt_trichotomy c t with lt|eq|gt
    · obtain ⟨y,e⟩ := v.hit (c+1) (by omega) lt
      exact False.elim (u.last y e)
    · exact eq
    · obtain ⟨y,e⟩ := u.hit (t+1) (by omega) gt
      exact False.elim (v.last y e)

theorem Window.templates (w : Window L n b c) (h : Laws E L n d)
    (hs : Sparse E) : TemplateUnion (bandE E L b c) := by
  classical
  have iso := split_edges (withinCols L b c) (w.apart h)
  have gap : Sparse (bandE E L b c) := (sparse_split (sparse_of_same iso hs)).1
  obtain ⟨x,hx⟩ := w.hit c w.lt le_rfl
  have ne : Nonempty (Band L b c) := ⟨⟨x,by unfold withinCols; rw [hx]; exact ⟨w.lt,le_rfl⟩⟩⟩
  exact sparse_six (fun u v e => ((w.laws h).edge u v e).1) gap ((w.laws h).small w.full gap)

theorem Laws.templates (h : Laws E L n d) (hs : Sparse E) [Nonempty X] :
    TemplateUnion E := by
  classical
  choose b c win mem using h.locate
  let f (x : X) := (b x,c x)
  have cls (x y : X) : f y = f x ↔ withinCols L (b x) (c x) y := by
    constructor
    · intro e
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      rw [← e₁,← e₂]
      exact mem y
    · exact (win y).unique (win x) (mem y)
  apply assemble f
  · intro x y he
    exact ((cls x y).mpr (((win x).apart h x y he).mp (mem x))).symm
  · intro x
    rw [show (fun y => f y = f x) = withinCols L (b x) (c x) from funext
      fun y => propext (cls x y)]
    exact (win x).templates h hs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem beam_classification (sys : CoxeterSystem M W) {l : B → ℕ} (beam : Beam M l n d)
    {a : List B} (ra : sys.IsReduced a) (fc : FullyCommutative sys (sys.wordProd a)) :
    BalanceThird sys (Below sys (sys.wordProd a)) ↔ TemplateUnion (heap M a) := by
  refine ⟨fun eq => ?_,template_interval sys ra fc⟩
  have third := (dual_iff _).mpr ((interval_oneThird_iff sys ra fc).mp eq)
  obtain ⟨x,_⟩ := third.2.2
  have ne : Nonempty (Fin a.length) := ⟨x⟩
  exact .reverse ((beam.laws sys ra fc).templates third.2.1)

theorem typeB_classification (sys : CoxeterSystem (CoxeterMatrix.B n) W)
    {a : List (Fin n)} (ra : sys.IsReduced a)
    (fc : FullyCommutative sys (sys.wordProd a)) :
    BalanceThird sys (Below sys (sys.wordProd a)) ↔ TemplateUnion (heap (CoxeterMatrix.B n) a) :=
  beam_classification sys (beamB n) ra fc

theorem typeD_classification (hn : 3 ≤ n) (sys : CoxeterSystem (forkD n) W)
    {a : List (Fin (n+1))} (ra : sys.IsReduced a)
    (fc : FullyCommutative sys (sys.wordProd a)) :
    BalanceThird sys (Below sys (sys.wordProd a)) ↔ TemplateUnion (heap (forkD n) a) :=
  beam_classification sys (beamD n hn) ra fc

end YiboGaoWeylConvexBalance.Peaks
