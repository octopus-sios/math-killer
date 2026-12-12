import Conjectures.YiboGaoWeylConvexBalance.Columns

/-! # The ideal gap passes to components

The condition every score is at most the one-third threshold is
invariant under relabelling and restricts to each piece of a disjoint
union. There is no need to assume a sharp lower bound for each piece.
-/

namespace YiboGaoWeylConvexBalance.Path

open Ideals Strip
variable {X Y : Type} {E : Edges X} {G : Edges Y}

lemma same_of_edges (e : X ≃ Y) (h : ∀ x y, E x y = G (e x) (e y)) : SameHeap E G := by
  refine ⟨e,?_⟩
  intro I
  constructor
  · intro p x y he
    exact p (e x) (e y) ((h x y) ▸ he)
  · intro p x y he
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    exact p a b (by rw [h]; exact he)

lemma sparse_of_same (iso : SameHeap E G) (hg : Sparse G) : Sparse E := by
  obtain ⟨e,h⟩ := iso
  let f := isoIdeals e h
  have n : total G = total E := Nat.card_congr f
  intro x
  have side_eq (b : Bool) : side G (e x) b = side E x b :=
    Nat.card_congr (Equiv.subtypeEquiv f fun _ => Iff.rfl)
  have := hg (e x)
  simpa only [score,side_eq,n] using this

lemma total_pos [Fintype X] (E : Edges X) : 0 < total E := by
  classical
  let _ : Nonempty (Ideal E) := ⟨⟨fun _ => false,by simp⟩⟩
  exact Nat.card_pos

lemma sparse_split [Fintype X] [Fintype Y] (h : Sparse (Ideals.union E G)) :
    Sparse E ∧ Sparse G := by
  have tot : total (Ideals.union E G) = total E * total G :=
    (Nat.card_congr (splitIdeal E G)).trans (Nat.card_prod _ _)
  constructor
  · intro x
    have := h (.inl x)
    rw [score_union_left,tot] at this
    exact Nat.le_of_mul_le_mul_right this (total_pos G)
  · intro y
    have := h (.inr y)
    rw [score_union_right,tot,Nat.mul_comm (total E)] at this
    exact Nat.le_of_mul_le_mul_right this (total_pos E)

def restrict (E : Edges X) (p : X → Prop) : Edges (Subtype p) := fun x y => E x.val y.val

lemma split_edges (p : X → Prop) (h : ∀ x y, E x y = true → (p x ↔ p y)) :
    SameHeap (Ideals.union (restrict E p) (restrict E fun x => ¬p x)) E := by
  classical
  apply same_of_edges (Equiv.sumCompl p)
  intro x y
  cases x with
  | inl x =>
    cases y with
    | inl y => rfl
    | inr y =>
      change false = E x.val y.val
      exact ((Bool.not_eq_true _).mp (fun eq => y.property ((h _ _ eq).mp x.property))).symm
  | inr x =>
    cases y with
    | inl y =>
      change false = E x.val y.val
      exact ((Bool.not_eq_true _).mp (fun eq => x.property ((h _ _ eq).mpr y.property))).symm
    | inr y => rfl

/-- A union of two possibly empty pieces, but not both empty. -/
lemma glue {Z : Type} {H : Edges Z} [Nonempty Z] (iso : SameHeap (Ideals.union E G) H)
    (a : Nonempty X → TemplateUnion E) (b : Nonempty Y → TemplateUnion G) :
    TemplateUnion H := by
  apply TemplateUnion.rename iso
  cases isEmpty_or_nonempty X with
  | inl ex =>
    have ny : Nonempty Y := by
      obtain ⟨e,_⟩ := iso
      obtain ⟨z⟩ := ‹Nonempty Z›
      cases e.symm z with
      | inl x => exact isEmptyElim x
      | inr y => exact ⟨y⟩
    exact .rename (same_of_edges (Equiv.emptySum X Y).symm (fun _ _ => rfl)) (b ny)
  | inr nx =>
    cases isEmpty_or_nonempty Y with
    | inl ey => exact .rename (same_of_edges (Equiv.sumEmpty X Y).symm (fun _ _ => rfl)) (a nx)
    | inr ny => exact .disjoint (a nx) (b ny)

end YiboGaoWeylConvexBalance.Path
