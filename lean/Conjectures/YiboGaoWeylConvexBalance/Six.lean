import Conjectures.YiboGaoWeylConvexBalance.Components
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! # The six-ideal test

For the folded classical diagrams we only need a very small order test.
Five or more vertices already give three distinct initial segments
on each side of the third vertex. On at most four vertices we can
test every upper triangular dependence matrix, including all choices
of redundant edges. The test only needs the gap condition, not the
existence of an equality cut on the particular component.
-/

namespace YiboGaoWeylConvexBalance.Path

open Ideals Strip

namespace Six

private lemma bound {n : ℕ} (E : Edges (Fin n))
    (ord : ∀ i j, E i j = true → i < j)
    (hs : Sparse E) (small : total E ≤ 6) : n ≤ 4 := by
  by_contra! h
  let x : Fin n := ⟨2,by omega⟩
  let start (k : ℕ) : Ideal E :=
    ⟨fun i => decide (i.val < k), fun i j he hj =>
      decide_eq_true (lt_trans (ord i j he) (of_decide_eq_true hj))⟩
  have inj (k l : ℕ) (hk : k ≤ n) (hl : l ≤ n) (e : start k = start l) : k = l := by
    have same (i : Fin n) : i.val < k ↔ i.val < l := by
      simpa only [start,decide_eq_decide] using
        congrArg (fun I : Ideal E => I.val i) e
    rcases lt_trichotomy k l with lt|eq|gt
    · exact False.elim ((lt_irrefl k) ((same ⟨k,by omega⟩).mpr lt))
    · exact eq
    · exact False.elim ((lt_irrefl l) ((same ⟨l,by omega⟩).mp gt))
  have hi : 3 ≤ side E x true := by
    let f : Fin 3 → Side E x true :=
      fun i => ⟨start (3+i.val),decide_eq_true (show 2 < 3+i.val by omega)⟩
    have hf : Function.Injective f := by
      intro i j e
      exact Fin.ext (Nat.add_left_cancel (inj (3+i.val) (3+j.val)
        (by omega) (by omega) (congrArg Subtype.val e)))
    simpa [side] using Nat.card_le_card_of_injective f hf
  have lo : 3 ≤ side E x false := by
    let f : Fin 3 → Side E x false :=
      fun i => ⟨start i.val,decide_eq_false (show ¬2 < i.val by omega)⟩
    have hf : Function.Injective f := by
      intro i j e
      exact Fin.ext (inj i.val j.val (by omega) (by omega) (congrArg Subtype.val e))
    simpa [side] using Nat.card_le_card_of_injective f hf
  have := hs x
  unfold score at this
  omega

private def test {n : ℕ} (E : Edges (Fin n)) : Bool :=
  let N := Fintype.card (Ideal E)
  decide (N ≤ 6 ∧ ∀ x, 3 * min (Fintype.card (Side E x true))
    (Fintype.card (Side E x false)) ≤ N)

private def pair (a : Bool) : Edges (Fin 2) :=
  fun i j => if i = 0 ∧ j = 1 then a else false

private def triple (a b c : Bool) : Edges (Fin 3) :=
  fun i j => if i = 0 ∧ j = 1 then a else if i = 0 ∧ j = 2 then b else
    if i = 1 ∧ j = 2 then c else false

private def quad (a b c d e f : Bool) : Edges (Fin 4) :=
  fun i j => if i = 0 ∧ j = 1 then a else if i = 0 ∧ j = 2 then b else
    if i = 0 ∧ j = 3 then c else if i = 1 ∧ j = 2 then d else
    if i = 1 ∧ j = 3 then e else if i = 2 ∧ j = 3 then f else false

private instance {n : ℕ} (E : Edges (Fin n)) (I : Fin n → Bool) : Decidable (Closed E I) := by
  unfold Closed; infer_instance

private lemma two : ∀ a : Bool, test (pair a) →
    ∀ I, Closed (pair a) I ↔ Closed p₂ I := by decide +kernel

private lemma three : ∀ a b c : Bool, test (triple a b c) = false := by decide +kernel

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
private lemma four : ∀ a b c d e f : Bool, test (quad a b c d e f) →
    (∀ I, Closed (quad a b c d e f) I ↔ Closed p₄ I) ∨
    (∀ I, Closed (quad a b c d e f) I ↔ Closed (dual p₄) (I ∘ Fin.revPerm)) := by
  decide +kernel

private lemma classify {n : ℕ} (E : Edges (Fin n))
    (ord : ∀ i j, E i j = true → i < j) (hn : 0 < n)
    (hs : Sparse E) (small : total E ≤ 6) : TemplateUnion E := by
  have le := bound E ord hs small
  have good : test E := by
    simpa only [test,decide_eq_true_eq,total,Sparse,score,side,Nat.card_eq_fintype_card]
      using And.intro small hs
  have off (i j) (h : ¬ i < j) : E i j = false :=
    (Bool.not_eq_true _).mp fun e => h (ord _ _ e)
  interval_cases n
  · have eq : E = fun _ _ => false := by
      funext i j; exact off i j (by omega)
    rw [eq] at good
    exact False.elim ((by decide : ¬ test (fun _ _ : Fin 1 => false)) good)
  · have eq : E = pair (E 0 1) := by
      funext i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact off _ _ (by decide)
    rw [eq] at good ⊢
    exact .rename ⟨Equiv.refl _,two _ good⟩ .two
  · have eq : E = triple (E 0 1) (E 0 2) (E 1 2) := by
      funext i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact off _ _ (by decide)
    rw [eq,three] at good
    contradiction
  · have eq : E = quad (E 0 1) (E 0 2) (E 0 3) (E 1 2) (E 1 3) (E 2 3) := by
      funext i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact off _ _ (by decide)
    rw [eq] at good ⊢
    rcases four _ _ _ _ _ _ good with h|h
    · exact .rename ⟨Equiv.refl _,h⟩ .four
    · exact .rename ⟨Fin.revPerm,h⟩ (.reverse .four)

end Six

/-- A nonempty sparse heap with at most six ideals, given a linear extension. -/
theorem sparse_six {X : Type} [LinearOrder X] [Fintype X] [Nonempty X] {E : Edges X}
    (ord : ∀ x y, E x y = true → x < y)
    (hs : Sparse E) (small : total E ≤ 6) : TemplateUnion E := by
  let e := Fintype.orderIsoFinOfCardEq X (rfl : Fintype.card X = Fintype.card X)
  let G : Edges (Fin (Fintype.card X)) := fun i j => E (e i) (e j)
  have iso : SameHeap G E := same_of_edges e.toEquiv fun _ _ => rfl
  have eq : total E = total G := by
    obtain ⟨f,h⟩ := iso
    exact Nat.card_congr (isoIdeals f h)
  exact .rename iso (Six.classify G (fun i j h => e.lt_iff_lt.mp (ord _ _ h))
    Fintype.card_pos (sparse_of_same iso hs) (eq ▸ small))

end YiboGaoWeylConvexBalance.Path
