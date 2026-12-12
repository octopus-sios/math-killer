import Conjectures.YiboGaoWeylConvexBalance.Components
import Conjectures.YiboGaoWeylConvexBalance.HeapInterval

/-! # The unlabelled dependency matrices surviving the E-type tests

We use sample words only to specify small matrices. Their correctness
is checked by testing all ideals under the indicated vertex bijections.
The samples need not be proved reduced for this implication.
-/

namespace YiboGaoWeylConvexBalance.Automaton

open Cuts Ideals

noncomputable section

def matrixKey {n : ℕ} (E : Edges (Fin n)) :=
  (List.finRange n).map fun i => (List.finRange n).map (fun j => E i j)

theorem same_key {n m : ℕ} {E : Edges (Fin n)} {G : Edges (Fin m)}
    (eq : matrixKey E = matrixKey G) : SameHeap E G := by
  have nm : n = m := by simpa [matrixKey] using congrArg List.length eq
  subst m
  apply Path.same_of_edges (Equiv.refl _)
  intro x y
  have e := List.map_inj_left.mp eq x (List.mem_finRange x)
  exact List.map_inj_left.mp e y (List.mem_finRange y)

def samples : List (List (Fin 8)) :=
  [[2,0],
   [5,4,2,0],
   [1,3,4,5,2,3,0],
   [4,3,2,1],
   [5,3,4,0,2,3,1],
   [4,2,3,1],
   [7,6,4,3,2,1],
   [7,6,4,2,3,1]]

private instance {X : Type} [Fintype X] (E : Edges X) (I : X → Bool) : Decidable (Closed E I) := by
  unfold Closed; infer_instance

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem sample_shape {a : List (Fin 8)} (h : a ∈ samples) :
    TemplateUnion (heap CoxeterMatrix.E₈ a) := by
  simp only [samples,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine TemplateUnion.rename (E := p₂) ⟨((Equiv.refl (Fin 2)).trans (Equiv.swap 0 1)),?_⟩ .two
    decide +kernel
  · refine TemplateUnion.rename (E := (Ideals.union p₂ p₂)) ⟨(((@finSumFinEquiv 2 2).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 3)),?_⟩ (.disjoint .two .two)
    decide +kernel
  · refine TemplateUnion.rename (E := p₇) ⟨(((((Equiv.refl (Fin 7)).trans (Equiv.swap 0 3)).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 6)).trans (Equiv.swap 0 2)),?_⟩ .seven
    decide +kernel
  · refine TemplateUnion.rename (E := p₄) ⟨((((Equiv.refl (Fin 4)).trans (Equiv.swap 0 2)).trans (Equiv.swap 1 3)).trans (Equiv.swap 0 1)),?_⟩ .four
    decide +kernel
  · refine TemplateUnion.rename (E := (dual p₇)) ⟨((Equiv.refl (Fin 7)).trans (Equiv.swap 2 3)),?_⟩ (.reverse .seven)
    decide +kernel
  · refine TemplateUnion.rename (E := (dual p₄)) ⟨(Equiv.refl (Fin 4)),?_⟩ (.reverse .four)
    decide +kernel
  · refine TemplateUnion.rename (E := (Ideals.union p₂ p₄)) ⟨(((((@finSumFinEquiv 2 4).trans (Equiv.swap 0 1)).trans (Equiv.swap 2 4)).trans (Equiv.swap 3 5)).trans (Equiv.swap 2 3)),?_⟩ (.disjoint .two .four)
    decide +kernel
  · refine TemplateUnion.rename (E := (dual (Ideals.union p₂ p₄))) ⟨(@finSumFinEquiv 2 4),?_⟩ (.reverse (.disjoint .two .four))
    decide +kernel

def keyMatch {n : ℕ} (M : CoxeterMatrix (Fin n)) (a : List (Fin n)) : Bool :=
  samples.any fun b => matrixKey (heap CoxeterMatrix.E₈ b) == matrixKey (heap M a)

lemma matches_sound {n : ℕ} {M : CoxeterMatrix (Fin n)} {a : List (Fin n)}
    (h : keyMatch M a) : TemplateUnion (heap M a) := by
  obtain ⟨b,hb,eq⟩ := List.any_eq_true.mp h
  exact TemplateUnion.rename (same_key (eq_of_beq eq)) (sample_shape hb)

end

end YiboGaoWeylConvexBalance.Automaton
