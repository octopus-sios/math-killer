import Conjectures.YiboGaoWeylConvexBalance.Project
import Conjectures.YiboGaoWeylConvexBalance.HeapInterval
import Conjectures.YiboGaoWeylConvexBalance.Components

namespace YiboGaoWeylConvexBalance.Diagram

/-! Indices retained by a projection, with their original word
order. We compare all generating edges, not just the covers. -/

open Ideals Cuts Path

variable {B D : Type} {M : CoxeterMatrix B} {N : CoxeterMatrix D}

private def Indexing (p : B → Option D) (a : List B) (c : List D) :=
  ∃ g : Fin c.length → Fin a.length, StrictMono g ∧
    (∀ i, p (a.get (g i)) = some (c.get i)) ∧
    ∀ i j, p (a.get i) = some j → ∃ k, g k = i

private lemma indexing (p : B → Option D) (a : List B) :
    Indexing p a (a.filterMap p) := by
  induction a with
  | nil => exact ⟨id,strictMono_id,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | cons x a ih =>
    let c := a.filterMap p
    change Indexing p a c at ih
    obtain ⟨g,inc,val,onto⟩ := ih
    cases e : p x with
    | none =>
      rw [List.filterMap_cons,e]
      change Indexing p (x::a) c
      refine ⟨fun i => (g i).succ,fun i j h => Fin.succ_lt_succ_iff.mpr (inc h),
        fun i => val i,?_⟩
      intro i
      refine Fin.cases ?_ (fun u => ?_) i
      · simp [e]
      · intro j h
        obtain ⟨k,l⟩ := onto u j h
        exact ⟨k,congrArg Fin.succ l⟩
    | some y =>
      rw [List.filterMap_cons,e]
      change Indexing p (x::a) (y::c)
      let f : Fin (c.length+1) → Fin (a.length+1) := Fin.cases 0 (fun i => (g i).succ)
      refine ⟨f,?_,?_,?_⟩
      · intro i j
        refine Fin.cases ?_ (fun u => ?_) i <;>
          refine Fin.cases ?_ (fun v => ?_) j
        · exact fun h => False.elim (lt_irrefl _ h)
        · exact fun _ => Fin.succ_pos _
        · exact fun h => False.elim ((Fin.not_lt_zero _) h)
        · exact fun h => Fin.succ_lt_succ_iff.mpr (inc (Fin.succ_lt_succ_iff.mp h))
      · intro i
        exact Fin.cases e (fun u => val u) i
      · intro i
        refine Fin.cases ?_ (fun u => ?_) i
        · exact fun _ _ => ⟨0,rfl⟩
        · intro j h
          obtain ⟨k,l⟩ := onto u j h
          exact ⟨k.succ,congrArg Fin.succ l⟩

namespace Projection
variable (f : Projection M N)

theorem subheap (a : List B) (P : Fin a.length → Prop)
    (test : ∀ i, P i ↔ ∃ j, f.p (a.get i) = some j) :
    SameHeap (heap N (a.filterMap f.p)) (restrict (heap M a) P) := by
  obtain ⟨g,inc,val,onto⟩ := indexing f.p a
  let h (i : Fin (a.filterMap f.p).length) : Subtype P :=
    ⟨g i,(test _).mpr ⟨_,val i⟩⟩
  have bi : Function.Bijective h := by
    refine ⟨fun i j eq => inc.injective (congrArg (fun z : Subtype P => z.val) eq),?_⟩
    rintro ⟨i,u⟩
    obtain ⟨j,v⟩ := (test i).mp u
    obtain ⟨k,e⟩ := onto i j v
    exact ⟨k,Subtype.ext e⟩
  apply same_of_edges (Equiv.ofBijective h bi)
  intro j i
  simp only [heap,restrict,Equiv.ofBijective_apply,h,inc.lt_iff_lt,
    (f.some_iff _ _).mp (val i),(f.some_iff _ _).mp (val j),f.entries]

end Projection

end YiboGaoWeylConvexBalance.Diagram
