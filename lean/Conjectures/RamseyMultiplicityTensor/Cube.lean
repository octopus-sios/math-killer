import Conjectures.RamseyMultiplicityTensor.Core

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

/-- A binary vector space, encoded least significant coordinate first. -/
structure X (n : ℕ) where
  v : ℕ
  lt : v < 2 ^ n
deriving DecidableEq

namespace X
variable {n : ℕ}

theorem ext {x y : X n} (h : x.v = y.v) : x = y := by cases x; cases y; congr

def enum (n : ℕ) : Fin (2^n) ≃ X n :=
  ⟨fun i => ⟨i.val, i.isLt⟩, fun x => ⟨x.v, x.lt⟩, fun _ => rfl, fun _ => rfl⟩

instance : Fintype (X n) := Fintype.ofEquiv _ (enum n)
@[simp] theorem card (n : ℕ) : Fintype.card (X n) = 2^n := by
  rw [← Fintype.card_congr (enum n), Fintype.card_fin]

instance : Zero (X n) := ⟨⟨0, by exact Nat.pow_pos (by decide)⟩⟩
instance : Add (X n) := ⟨fun x y => ⟨x.v ^^^ y.v, Nat.xor_lt_two_pow x.lt y.lt⟩⟩
@[simp] theorem vzero : (0 : X n).v = 0 := rfl
@[simp] theorem vadd (x y : X n) : (x+y).v = x.v ^^^ y.v := rfl

instance : Neg (X n) := ⟨id⟩
instance : AddCommGroup (X n) where
  add_assoc a b c := ext (Nat.xor_assoc _ _ _)
  zero_add a := ext (Nat.zero_xor _)
  add_zero a := ext (Nat.xor_zero _)
  add_comm a b := ext (Nat.xor_comm _ _)
  neg_add_cancel a := ext (Nat.xor_self _)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem sum [AddCommMonoid R] (f : ℕ → R) :
    (∑ x : X n, f x.v) = ∑ i ∈ range (2^n), f i := by
  rw [← Equiv.sum_comp (enum n) (fun x => f x.v)]
  exact Fin.sum_univ_eq_sum_range f _

end X

abbrev Y (n : ℕ) := X 6 × X n
abbrev V (n : ℕ) := Y n × Fin 3

variable {n : ℕ}
@[simp] theorem minus (x y : Y n) : x-y = x+y := by rw [sub_eq_add_neg]; rfl
@[simp] theorem twice (x : Y n) : x + x = 0 := neg_add_cancel x
@[simp] theorem twice' (x y : Y n) : x + y + y = x := by rw [add_assoc, twice, add_zero]
@[simp] theorem twiceL (x y : Y n) : x + (x+y) = y := by rw [← add_assoc, twice, zero_add]

/-- Bit pair tests from the three M₄ factors. -/
def bitPair (v i : ℕ) := v.testBit i && v.testBit (i+1)
def red (v : ℕ) := bitPair v 0 ^^ bitPair v 2 ^^ bitPair v 4
def sg (b : Bool) : ℝ := if b then -1 else 1
def Q (x : X 6) := sg (red x.v)
def q (x : Y n) := Q x.1

theorem sq (x : Y n) : q x * q x = 1 := by unfold q Q sg; split <;> norm_num

theorem sp (a b : Bool) : sg (a ^^ b) = sg a * sg b := by cases a <;> cases b <;> norm_num [sg]

private theorem pair (x y z i : ℕ) :
    sg (bitPair x i) * sg (bitPair y i) * sg (bitPair z i) *
    sg (bitPair (x ^^^ y) i) * sg (bitPair (x ^^^ z) i) * sg (bitPair (y ^^^ z) i) =
    sg (bitPair (x ^^^ y ^^^ z) i) := by
  simp only [bitPair, Nat.testBit_xor]
  generalize x.testBit i = a
  generalize y.testBit i = b
  generalize z.testBit i = c
  generalize x.testBit (i+1) = d
  generalize y.testBit (i+1) = e
  generalize z.testBit (i+1) = f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> norm_num [sg]

theorem six (x y z : Y n) :
    q x * q y * q z * q (x+y) * q (x+z) * q (y+z) = q (x+y+z) := by
  simp only [q, Q, red, Prod.fst_add, X.vadd, sp]
  rw [← pair _ _ _ 0, ← pair _ _ _ 2, ← pair _ _ _ 4]
  ring

end RamseyTensor
