import Conjectures.YiboGaoWeylConvexBalance.Numbers

namespace YiboGaoWeylConvexBalance.Diagram

/-! Finite rank is a conclusion, not an additional hypothesis.

On each finite set of labels use the affine firing action. On
families modulo eventual equality, every relation holds: each one
only needs two labels to have been included. This action separates
the generators already on the all-zero family. -/

noncomputable section
open Classical

variable {B W : Type} [Group W] (M : CoxeterMatrix B)

private def sub (s : Finset B) : CoxeterMatrix (↥s) where
  M := Matrix.of fun i j => M i.val j.val
  isSymm := by ext i j; exact M.symmetric _ _
  diagonal i := M.diagonal _
  off_diagonal i j h := M.off_diagonal _ _ fun eq => h (Subtype.ext eq)

private abbrev Family (B : Type) := (s : Finset B) → (↥s → ℝ)

private def stable (B : Type) : Setoid (Family B) where
  r x y := ∃ t : Finset B, ∀ s, t ⊆ s → x s = y s
  iseqv := by
    constructor
    · exact fun _ => ⟨∅,fun _ _ => rfl⟩
    · rintro x y ⟨t,h⟩
      exact ⟨t, fun s l => (h s l).symm⟩
    · rintro x y z ⟨u,h⟩ ⟨v,g⟩
      exact ⟨u ∪ v,fun s l => (h s (Finset.Subset.trans Finset.subset_union_left l)).trans
        (g s (Finset.Subset.trans Finset.subset_union_right l))⟩

private abbrev Space (B : Type) := Quotient (stable B)

private def move (i : B) : Function.End (Family B) := fun x s =>
  if h : i ∈ s then fire (sub M s) ⟨i,h⟩ (x s) else x s

private def action (i : B) : Function.End (Space B) :=
  Quotient.map (move M i) (by
    rintro x y ⟨t,h⟩
    refine ⟨t,fun s l => ?_⟩
    simp only [move,h s l])

private lemma acts (i j : B) (n : ℕ) (x : Family B) :
    ((action M i * action M j) ^ n) (Quotient.mk (stable B) x) =
    Quotient.mk (stable B) (((move M i * move M j) ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' (move M i * move M j)]
    change action M i (action M j (((action M i * action M j) ^ n) _)) = _
    rw [ih]
    rfl

private lemma acts_on (i j : B) (n : ℕ) (x : Family B) (s : Finset B)
    (hi : i ∈ s) (hj : j ∈ s) :
    ((move M i * move M j) ^ n) x s =
    ((fire (sub M s) ⟨i,hi⟩ * fire (sub M s) ⟨j,hj⟩) ^ n) (x s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' (fire _ _ * fire _ _)]
    change move M i (move M j (((move M i * move M j) ^ n) x)) s = _
    simp only [move,dite_eq_left hi,dite_eq_left hj,ih]
    <;> rfl

private lemma relations : M.IsLiftable (action M) := by
  intro i j
  funext z
  refine Quotient.inductionOn z ?_
  intro x
  rw [acts]
  apply Quotient.sound
  refine ⟨{i,j},fun s l => ?_⟩
  have hi := l (show i ∈ ({i,j} : Finset B) by simp)
  have hj := l (show j ∈ ({i,j} : Finset B) by simp)
  rw [acts_on M i j _ x s hi hj]
  exact congrFun (rel (sub M s) ⟨i,hi⟩ ⟨j,hj⟩) (x s)

theorem injective (cs : CoxeterSystem M W) : Function.Injective cs.simple := by
  intro i j e
  have fg := congrArg (cs.lift ⟨action M,relations M⟩) e
  rw [cs.lift_apply_simple (relations M),cs.lift_apply_simple (relations M)] at fg
  have eq : Quotient.mk (stable B) (move M i 0) = Quotient.mk (stable B) (move M j 0) :=
    congrFun fg (Quotient.mk (stable B) 0)
  obtain ⟨t,h⟩ := Quotient.exact eq
  let s := insert i (insert j t)
  have hi : i ∈ s := by simp [s]
  have hj : j ∈ s := by simp [s]
  have v := congrFun (h s (by intro k hk; simp [s,hk])) (⟨i,hi⟩ : ↥s)
  by_contra ne
  have diff : (⟨i,hi⟩ : ↥s) ≠ ⟨j,hj⟩ := fun a => ne (congrArg Subtype.val a)
  simp [move,hi,hj,fire,diff] at v

theorem finite_rank [Finite W] (cs : CoxeterSystem M W) : Finite B :=
  Finite.of_injective _ (injective M cs)

end

end YiboGaoWeylConvexBalance.Diagram
