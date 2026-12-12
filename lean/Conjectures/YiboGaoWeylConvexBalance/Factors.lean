import Conjectures.YiboGaoWeylConvexBalance.Exhaustion
import Conjectures.YiboGaoWeylConvexBalance.ProjectHeap
import Conjectures.YiboGaoWeylConvexBalance.Rooted
import Conjectures.YiboGaoWeylConvexBalance.Assemble

namespace YiboGaoWeylConvexBalance.Diagram

/-! Each nonempty diagram factor of a sparse FC heap is itself
a one-third FC heap for the smaller presentation. -/

open Ideals Cuts Path Strip

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def part (M : CoxeterMatrix B) (x : B) : B → Prop := Linked M x

lemma related {x y : B} : part M y = part M x ↔ Linked M x y := by
  constructor
  · intro eq
    change part M x y; rw [← eq]; exact .refl _
  · intro h
    funext z
    exact propext ⟨fun p => .trans _ _ _ h p,fun p => .trans _ _ _ (.symm _ _ h) p⟩

lemma together {x y : B} (h : M x y ≠ 2) : part M y = part M x := by
  by_cases e : x = y
  · rw [e]
  exact related.mpr (.rel _ _ ⟨e,h⟩)

variable {n : ℕ} {N : CoxeterMatrix (Fin n)}

lemma project {r : B} (e : Fin n → B) (m : ∀ i j, M (e i) (e j) = N i j)
    (f : ∀ x, (∃ i, e i = x) ↔ Linked M r x) :
    ∃ g : Projection M N, ∀ x, (part M x = part M r ↔ ∃ j, g.p x = some j) := by
  classical
  let p (x : B) := if h : Linked M r x then some ((f x).mpr h).choose else none
  have eq (x : B) (j : Fin n) : p x = some j ↔ x = e j := by
    unfold p
    split
    next h =>
      have g := ((f x).mpr h).choose_spec
      simp only [Option.some.injEq]
      exact ⟨fun l => by rw [← l]; exact g.symm,fun l => embedding_inj m (g.trans l)⟩
    next h =>
      exact iff_of_false (by simp) (fun l => h ((f _).mp ⟨j,l.symm⟩))
  have apart (x : B) (hx : p x = none) (j : Fin n) : M x (e j) = 2 := by
    by_contra no
    have same := (together no).symm.trans (related.mpr ((f _).mp ⟨j,rfl⟩))
    obtain ⟨k,g⟩ := (f x).mpr (related.mp same)
    rw [(eq _ _).mpr g.symm] at hx
    contradiction
  refine ⟨⟨e,p,eq,m,apart⟩,fun x => ?_⟩
  change part M x = part M r ↔ ∃ j, p x = some j
  rw [related,← f]
  simp only [eq]
  exact exists_congr fun _ => eq_comm

def Solved (N : CoxeterMatrix (Fin n)) :=
  ∀ c : List (Fin n), N.toCoxeterSystem.IsReduced c →
    FullyCommutative N.toCoxeterSystem (N.toCoxeterSystem.wordProd c) →
    OneThird (heap N c) → TemplateUnion (heap N c)

theorem assemble_factors [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (solve : ∀ {k} (L : CoxeterMatrix (Fin k)), Standard L → Solved L)
    {a : List B} (ra : cs.IsReduced a) (fc : FullyCommutative cs (cs.wordProd a))
    (ht : OneThird (heap M a)) : TemplateUnion (heap M a) := by
  classical
  obtain ⟨q⟩ := hasBudget cs
  let h (i : Fin a.length) := part M (a.get i)
  have cut (x y : Fin a.length) (g : heap M a x y = true) : h x = h y :=
    together (of_decide_eq_true g).2
  obtain ⟨i,_⟩ := ht.2.2
  let _ : Nonempty (Fin a.length) := ⟨i⟩
  apply assemble h cut
  intro x
  let P (y : Fin a.length) := h y = h x
  have split := split_edges (E := heap M a) P (fun u v g => by unfold P; rw [cut u v g])
  have hs := (sparse_split (sparse_of_same split ht.2.1)).1
  obtain ⟨k,L,l,e,m,f⟩ := exhaustion cs (a.get x)
  obtain ⟨g,test⟩ := project e m f
  have iso := g.subheap a P (fun i => test _)
  have gap := sparse_of_same iso hs
  have nt : Nonempty (Fin (a.filterMap g.p).length) := by
    obtain ⟨u,_⟩ := iso
    exact ⟨u.symm ⟨x,rfl⟩⟩
  obtain ⟨d,t⟩ := rooted q e m
  have eq := Forest.third t _ gap
  obtain ⟨red,comm⟩ := g.factor cs L.toCoxeterSystem ra fc
  exact .rename iso (solve L l _ red comm eq)

end YiboGaoWeylConvexBalance.Diagram
