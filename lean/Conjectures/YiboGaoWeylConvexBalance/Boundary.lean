import Conjectures.YiboGaoWeylConvexBalance.Components

/-! # The boundary of the majority ideal

The maximum over a disjoint union need not have an equality witness
on each factor just by arithmetic. To use the individual classifications
on factors, we prove the one-third lower bound for forest heaps.

This file gives the counting step. If all membership probabilities lie
strictly outside the closed middle third, a maximal common point must
have two distinct immediate successors. Otherwise removing that point
from an ideal gives an injection, with exceptions covered by at most
one rare event. Duality gives the corresponding statement for rare
points.
-/

namespace YiboGaoWeylConvexBalance.Forest

open Ideals Finset
noncomputable section
open Classical

variable {X : Type} [Fintype X] {E : Edges X}

def Rare (E : Edges X) (x : X) := 3 * side E x true < total E
def Common (E : Edges X) (x : X) := 2 * total E < 3 * side E x true
def Strict (E : Edges X) := ∀ x, Rare E x ∨ Common E x
def Mark (E : Edges X) (x : X) :=
  Common E x ∧ ∀ y, E x y = true → Rare E y

lemma partition (E : Edges X) (x : X) :
    side E x true + side E x false = total E := by
  simp only [side,total,Side,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simpa using card_filter_add_card_filter_not (s := univ) (fun I : Ideal E => I.val x = true)

omit [Fintype X] in
private def invert (E : Edges X) : Ideal E ≃ Ideal (dual E) :=
  let flip {G : Edges X} (I : Ideal G) : Ideal (dual G) :=
    ⟨fun i => !(I.val i), fun i j h hj => by
      have := I.property j i h
      cases hi : I.val i <;> cases hj' : I.val j <;> simp_all⟩
  { toFun := flip
    invFun := flip
    left_inv := fun _ => by apply Subtype.ext; funext i; simp [flip]
    right_inv := fun _ => by apply Subtype.ext; funext i; simp [flip] }

lemma rare_dual (E : Edges X) (x : X) : Rare (dual E) x ↔ Common E x := by
  have n : total E = total (dual E) := Nat.card_congr (invert E)
  have f : side E x false = side (dual E) x true :=
    Nat.card_congr (Equiv.subtypeEquiv (invert E) (by intro I; change I.val x = false ↔ (!I.val x) = true; simp))
  have := partition E x
  unfold Rare Common
  rw [← n,← f]
  omega

lemma common_dual (E : Edges X) (x : X) : Common (dual E) x ↔ Rare E x :=
  (rare_dual (dual E) x).symm

lemma Strict.reverse (h : Strict E) : Strict (dual E) := by
  intro x
  rw [rare_dual,common_dual,or_comm]
  exact h x

lemma monotone {x y : X} (e : E x y = true) : side E y true ≤ side E x true := by
  let f : Side E y true → Side E x true :=
    fun I => ⟨I.val,I.val.property _ _ e I.property⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (congrArg (fun i : Side E x true => i.val) h))

def Occupied (E : Edges X) (x : X) (I : Ideal E) :=
  ∃ y, E x y = true ∧ I.val y = true

private def erase (x : X) (I : Side E x true) (h : ¬Occupied E x I.val) :
    Side E x false :=
  ⟨⟨fun i => if i = x then false else I.val.val i,by
    intro i j e hj
    dsimp only at hj ⊢
    have old : I.val.val j = true := by split at hj <;> simp_all
    have ne : i ≠ x := by rintro rfl; exact h ⟨j,e,old⟩
    rw [if_neg ne]
    exact I.val.property _ _ e old⟩,by simp⟩

private lemma erase_inj {x : X} {I J : Side E x true}
    {hi : ¬Occupied E x I.val} {hj : ¬Occupied E x J.val}
    (eq : erase x I hi = erase x J hj) : I = J := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  by_cases h : i = x
  · subst i; exact I.property.trans J.property.symm
  simpa [erase,h] using congrArg (fun U : Side E x false => U.val.val i) eq

lemma Mark.many {x : X} (m : Mark E x) :
    total E < 3 * Nat.card (Subtype (Occupied E x)) := by
  let f (I : Side E x true) : Side E x false ⊕ Subtype (Occupied E x) :=
    if h : Occupied E x I.val then .inr ⟨I.val,h⟩ else .inl (erase x I h)
  have hf : Function.Injective f := by
    intro I J eq
    unfold f at eq
    split_ifs at eq
    · exact Subtype.ext (congrArg (fun i : Subtype (Occupied E x) => i.val) (Sum.inr.inj eq))
    · exact erase_inj (Sum.inl.inj eq)
  have le := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum] at le
  have := m.1
  have := partition E x
  unfold Common side at *
  omega

/-- No generator edge from x to y can be shortened through a third
point. This weaker version of a cover suffices for the counting step. -/
def Near (E : Edges X) (x y : X) :=
  E x y = true ∧ ∀ z, E x z = true → E z y ≠ true

lemma Mark.branches {x : X} (m : Mark E x) (t : X → ℤ)
    (ord : ∀ i j, E i j = true → t i < t j) :
    ∃ y z, Near E x y ∧ Near E x z ∧ y ≠ z := by
  have first (I : Subtype (Occupied E x)) : ∃ y, Near E x y ∧ I.val.val y = true := by
    let A := univ.filter fun y => E x y = true ∧ I.val.val y = true
    obtain ⟨u,hu⟩ := I.property
    obtain ⟨y,hy,minimal⟩ := exists_min_image A t ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
    obtain ⟨xy,hit⟩ := (mem_filter.mp hy).2
    exact ⟨y,⟨xy,fun z xz zy => (ord _ _ zy).not_ge (minimal z (mem_filter.mpr
      ⟨mem_univ _,xz,I.val.property z y zy hit⟩))⟩,hit⟩
  have many := m.many
  obtain ⟨I⟩ := (Nat.card_pos_iff.mp
    (show 0 < Nat.card (Subtype (Occupied E x)) by omega)).1
  obtain ⟨y,hy,_⟩ := first I
  by_contra no
  have hit (J : Subtype (Occupied E x)) : J.val.val y = true := by
    obtain ⟨z,hz,h⟩ := first J
    rwa [show y = z from Classical.byContradiction (fun ne => no ⟨y,z,hy,hz,ne⟩)]
  let f : Subtype (Occupied E x) → Side E y true := fun J => ⟨J.val,hit J⟩
  have le : Nat.card (Subtype (Occupied E x)) ≤ side E y true :=
    Nat.card_le_card_of_injective f fun _ _ h => Subtype.ext (congrArg (fun i : Side E y true => i.val) h)
  exact (m.2 y hy.1).not_ge (many.le.trans (Nat.mul_le_mul_left _ le))

end
end YiboGaoWeylConvexBalance.Forest
