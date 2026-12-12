import Mathlib.Algebra.BigOperators.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Conjectures.BalancedArrays.Orientation

/-!
Two-copy (red/blue) counts. A cell used in exactly one copy acts as an
oriented edge: its two directions are the two choices of colour. This
avoids introducing dummy rows or dividing by refinement multiplicities.
-/

namespace BalancedArrays
noncomputable section
namespace Orient
variable {V : Type} [DecidableEq V] [Fintype V]

def jump (a b : V) := e a - e b

def mix : List (V × V) → ((V → ℤ) → ℕ) → (V → ℤ) → (V → ℤ) → ℕ
  | [], f, x, y => f x * f y
  | (a,b) :: G, f, x, y =>
    mix G f (x + jump a b) y + mix G f x (y + jump a b)

def Good (f : (V → ℤ) → ℕ) : Prop :=
  ∀ G x y u w, x+y = u+w → Closer (x-y) (u-w) → mix G f x y ≤ mix G f u w

def test (E : V → Prop) (x : V → ℤ) : ℕ :=
  open Classical in if ∀ i, 0 ≤ x i ∧ (E i → x i = 0) then 1 else 0

def width (x : V → ℤ) : V → ℕ := fun i => (x i).toNat

def total : List (V × V) → V → ℤ
  | [] => 0
  | (a,b) :: G => jump a b + total G

theorem mix_test (G : List (V × V)) (E : V → Prop) (x y : V → ℤ) :
    mix G (test E) x y = test E (x+y+total G) * T G (width (x+y+total G)) (x-y) := by
  classical
  induction G generalizing x y with
  | nil =>
    simp only [mix, total, add_zero]
    simp only [T, walk, test, box, width, Pi.add_apply, Pi.sub_apply]
    have h : ((∀ i, 0 ≤ x i ∧ (E i → x i = 0)) ∧ (∀ i, 0 ≤ y i ∧ (E i → y i = 0))) ↔
        ((∀ i, 0 ≤ x i + y i ∧ (E i → x i + y i = 0)) ∧
          ∀ i, -((x i + y i).toNat : ℤ) ≤ x i - y i ∧
            x i - y i ≤ (x i + y i).toNat) := by
      constructor
      · rintro ⟨a,b⟩
        constructor <;> intro i <;> specialize a i <;> specialize b i
        · exact ⟨by omega, fun e => by rw [a.2 e, b.2 e, zero_add]⟩
        omega
      · rintro ⟨a,b⟩
        constructor <;> intro i <;> specialize a i <;> specialize b i <;>
          exact ⟨by omega, fun e => by have := a.2 e; omega⟩
    have pair (P Q : Prop) [Decidable P] [Decidable Q] :
        (if P then 1 else 0) * (if Q then 1 else 0) = (if P ∧ Q then 1 else 0 : ℕ) := by
      split_ifs <;> first | rfl | tauto
    erw [pair, pair]
    congr 1
    exact propext h
  | cons a G ih =>
    rcases a with ⟨a,b⟩
    rw [mix, ih, ih, total, show x + jump a b + y + total G = x+y+(jump a b+total G) by abel,
      show x + (y + jump a b) + total G = x+y+(jump a b+total G) by abel, ← mul_add]
    unfold T
    rw [walk, jump, show x+(e a-e b)-y = x-y+e a-e b by abel,
      show x-(y+(e a-e b)) = x-y+e b-e a by abel]

theorem good_test (E : V → Prop) : Good (test E) := by
  intro G x y u w he hc
  rw [mix_test, mix_test, he]
  exact Nat.mul_le_mul_left _ (compare G _ _ _ hc)

omit [Fintype V] in
/-- Closing a cell: either both arrays have the same bit there, or it
becomes a new orientation variable. -/
theorem expand (G : List (V × V)) (f : (V → ℤ) → ℕ) (a b : V) (x y : V → ℤ) :
    mix G (fun z => f (z + jump a b) + f z) x y =
      mix G f (x + jump a b) (y + jump a b) + mix G f x y +
        mix ((a,b)::G) f x y := by
  induction G generalizing x y with
  | nil =>
    simp only [mix]
    ring
  | cons c G ih =>
    rcases c with ⟨c,d⟩
    rw [mix, ih, ih, mix, mix]
    simp only [mix, show x+jump c d+jump a b = x+jump a b+jump c d by abel,
      show y+jump c d+jump a b = y+jump a b+jump c d by abel]
    omega

omit [Fintype V] in
theorem Good.cell {f : (V → ℤ) → ℕ} (h : Good f) (a b : V) :
    Good (fun x => f (x + jump a b) + f x) := by
  intro G x y u w he hc
  rw [expand, expand]
  refine Nat.add_le_add (Nat.add_le_add (h G _ _ _ _ ?_ ?_) (h G _ _ _ _ he hc))
    (h _ _ _ _ _ he hc)
  · rw [show x+jump a b+(y+jump a b) = x+y+(jump a b+jump a b) by abel, he]
    abel
  simpa using hc

open Classical in
def cells {I : Type} [Fintype I] (D : I → V × V) (f : (V → ℤ) → ℕ) (x : V → ℤ) :=
  ∑ A : I → Bool, f (x + ∑ i, if A i then jump (D i).1 (D i).2 else 0)

omit [Fintype V] in
theorem Good.many {f : (V → ℤ) → ℕ} (hf : Good f) (I : Type) [Fintype I]
    (D : I → V × V) : Good (cells D f) := by
  classical
  revert D
  refine Fintype.induction_empty_option (P := fun I _ => ∀ D : I → V × V, Good (Orient.cells D f))
    ?_ ?_ ?_ I
  · intro I J _ e ih D
    let _ := Fintype.ofEquiv J e.symm
    have eq : cells D f = cells (D ∘ e) f := by
      ext x
      unfold Orient.cells
      apply Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool))
      intro A
      congr 2
      apply Fintype.sum_equiv e.symm
      intro i
      simp
    rw [eq]
    exact ih _
  · intro D
    have eq : cells D f = f := by ext x; simp [Orient.cells]
    rw [eq]; exact hf
  · intro I _ ih D
    let d := D ∘ some
    have eq : cells D f = fun x =>
        cells d f (x + jump (D none).1 (D none).2) + cells d f x := by
      ext x
      unfold Orient.cells
      let E : (Option I → Bool) ≃ Bool × (I → Bool) := Equiv.piOptionEquivProd
      let F := fun t : Bool × (I → Bool) =>
        f (x + (if t.1 then jump (D none).1 (D none).2 else 0) +
          ∑ i, if t.2 i then jump (d i).1 (d i).2 else 0)
      trans ∑ t, F t
      · apply @Fintype.sum_equiv _ _ _
          (@Pi.instFintype (Option I) (fun _ => Bool) (fun _ _ => Classical.propDecidable _) _ _) _ _ E
        intro A
        simp [F, E, Fintype.sum_option, d, add_assoc]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [F]
    rw [eq]
    exact (ih d).cell _ _

end Orient
open Orient
variable {d n : ℕ}

abbrev Row (d : ℕ) := Fin d → Bool
abbrev Matrix01 (n d : ℕ) := Fin n → Row d

def bit (a : Bool) : ℤ := if a then 1 else 0
def bits (s : Row d) (i : Fin d) := bit (s i)
def weight (s : Row d) : ℤ := ∑ i, bits s i
def column (A : Matrix01 n d) (i : Fin d) : ℤ := ∑ j, bits (A j) i

/-- All column sums prescribed, with the cap enforced separately on every row. -/
def valid (r : ℕ) (v : Fin d → ℤ) (A : Matrix01 n d) : Prop :=
  (∀ i, column A i = v i) ∧ (∀ j, weight (A j) ≤ r)

open Classical in
def C (n r : ℕ) (v : Fin d → ℤ) : ℕ :=
  ∑ A : Matrix01 n d, if valid r v A then 1 else 0

def a (n d r k : ℕ) : ℕ := C n r (fun _ : Fin d => (k:ℤ))

theorem a_card (n d r k : ℕ) :
    a n d r k = Nat.card {A : Matrix01 n d // valid r (fun _ => k) A} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [a, C, Finset.sum_boole]

private def cell (ji : Fin n × Fin d) : (Fin d ⊕ Fin n) × (Fin d ⊕ Fin n) :=
  (.inl ji.2, .inr ji.1)

private def init (n r : ℕ) (v : Fin d → ℤ) : Fin d ⊕ Fin n → ℤ :=
  Sum.elim (fun i => -v i) (fun _ => r)

private def exactCol (i : Fin d ⊕ Fin n) := i.isLeft = true

private theorem cells_count (n r : ℕ) (v : Fin d → ℤ) :
    C n r v = cells cell (test exactCol) (init n r v) := by
  classical
  unfold C cells
  symm
  apply @Fintype.sum_equiv _ _ _
    (@Pi.instFintype (Fin n × Fin d) (fun _ => Bool) (fun _ _ => Classical.propDecidable _) _ _)
    _ _ (Equiv.curry _ _ _)
  intro A
  let z := init n r v + ∑ ji, if A ji then jump (cell ji).1 (cell ji).2 else 0
  let B := Equiv.curry (Fin n) (Fin d) Bool A
  have hc (i : Fin d) : z (.inl i) = -v i + column B i := by
    simp only [z, Pi.add_apply, Finset.sum_apply, Fintype.sum_prod_type, column]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single i]
    · cases h : A (j,i) <;> simp [B, cell, jump, e, bits, bit, h]
    · intro l _ hl
      cases h : A (j,l) <;> simp [cell, jump, e, Ne.symm hl]
    simp
  have hr (j : Fin n) : z (.inr j) = r - weight (B j) := by
    simp only [z, Pi.add_apply, Finset.sum_apply, Fintype.sum_prod_type, weight, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · apply Finset.sum_congr rfl
      intro i _
      cases h : A (j,i) <;> simp [B, cell, jump, e, bits, bit, h]
    · intro l _ hl
      apply Finset.sum_eq_zero
      intro i _
      cases h : A (l,i) <;> simp [cell, jump, e, Ne.symm hl]
    simp
  unfold test
  congr 1
  apply propext
  change (∀ i, 0 ≤ z i ∧ (exactCol i → z i = 0)) ↔ valid r v B
  simp only [Sum.forall, hc, hr, valid, exactCol]
  simp [neg_add_eq_zero]
  grind

/-- Distinct-column comparison in one step, without feasibility hypotheses.
In particular, raising margin i has smaller relative effect at w. -/
theorem margins (n r : ℕ) {v w : Fin d → ℤ} (i : Fin d)
    (h : v ≤ w) (hi : v i = w i) :
    C n r v * C n r (w + e i) ≤ C n r (v + e i) * C n r w := by
  simp only [cells_count]
  apply (good_test exactCol).many _ cell [] (init n r v) (init n r (w + e i))
    (init n r (v + e i)) (init n r w)
  · ext j
    cases j <;> simp [init]
    ring
  intro j
  cases j with
  | inr j => simp [init]
  | inl j =>
    specialize h j
    simp only [Pi.sub_apply, init, Sum.elim_inl, Pi.add_apply, e]
    split <;> grind

end
end BalancedArrays
