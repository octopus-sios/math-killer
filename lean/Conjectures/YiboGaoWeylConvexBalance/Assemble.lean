import Conjectures.YiboGaoWeylConvexBalance.Components

/-! # Reassembly across separated classes of points

Templates are closed under nonempty finite unions, even when the
indexing partition has empty parts. There is no need to identify the
classes with the connected components.
-/

namespace YiboGaoWeylConvexBalance.Path

open Ideals

theorem assemble {X A : Type} [Fintype X] [Nonempty X] {E : Edges X}
    (f : X → A) (apart : ∀ x y, E x y = true → f x = f y)
    (part : ∀ x, TemplateUnion (restrict E fun y => f y = f x)) :
    TemplateUnion E := by
  classical
  induction hn : Fintype.card X using Nat.strong_induction_on generalizing X with
  | h n ih =>
    obtain ⟨x⟩ := ‹Nonempty X›
    let P (y : X) := f y = f x
    have iso := split_edges (E := E) P (fun u v h => by unfold P; rw [apart u v h])
    refine glue iso (fun _ => part x) ?_
    intro rest
    let Y := {y // ¬P y}
    have lt : Fintype.card Y < n := by
      rw [← hn]
      apply Fintype.card_lt_of_injective_not_surjective (fun y : Y => y.val) Subtype.val_injective
      intro onto
      obtain ⟨y,e⟩ := onto x
      exact y.property (congrArg f e)
    let g (y : Y) := f y.val
    refine ih _ lt g (fun u v h => apart _ _ h) ?_ rfl
    intro y
    have out (z : X) (hz : f z = f y.val) : ¬P z :=
      fun eq => y.property (hz.symm.trans eq)
    let e : {z // f z = f y.val} ≃ {z // g z = g y} :=
      { toFun := fun z => ⟨⟨z.val,out z.val z.property⟩,z.property⟩
        invFun := fun z => ⟨z.val.val,z.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact .rename (same_of_edges e fun _ _ => rfl) (part y.val)

end YiboGaoWeylConvexBalance.Path
