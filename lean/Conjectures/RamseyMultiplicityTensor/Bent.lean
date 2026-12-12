import Conjectures.RamseyMultiplicityTensor.Cube

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

variable {n : ℕ}

/- The tensor sign is bent; certify both moments at the six-bit level. -/
def tot {R : Type} [AddMonoid R] (n : ℕ) (f : ℕ → R) : R :=
  Nat.rec 0 (fun i a => a + f i) n

theorem tot_eq {R : Type} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    tot n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem AQ : A Q = 1/8 := by
  have hh : tot 64 ((fun i => if red i then 0 else 1) : ℕ → ℕ) = 36 := by decide +kernel
  have hn := congrArg (Nat.cast : ℕ → ℝ) hh
  rw [tot_eq] at hn
  push_cast at hn
  have eq (i : ℕ) : sg (red i) = 2 * (if red i then 0 else 1) - 1 := by
    unfold sg; split <;> norm_num
  rw [A, X.card, show (∑ x : X 6, Q x) = ∑ i ∈ range 64, sg (red i) from X.sum (n:=6) (fun i => sg (red i))]
  simp only [eq, sum_sub_distrib, ← mul_sum, hn]; norm_num

def zeroBit (x : Y n) : ℝ := if x.1.v = 0 then 1 else 0

theorem QQ (x : X 6) : A (fun y => Q y * Q (x+y)) = if x.v = 0 then 1 else 0 := by
  have test : ∀ i : Fin 64,
      tot 64 ((fun j => if red j == red (i.val ^^^ j) then 1 else 0) : ℕ → ℕ) =
        if i.val = 0 then 64 else 32 := by decide +kernel
  have hn := congrArg (Nat.cast : ℕ → ℝ) (test ⟨x.v, x.lt⟩)
  rw [tot_eq] at hn
  push_cast at hn
  have eq (a b : Bool) : sg a * sg b = 2 * (if a == b then 1 else 0) - 1 := by
    cases a <;> cases b <;> norm_num [sg]
  rw [A, X.card, show (∑ y : X 6, Q y * Q (x+y)) =
    ∑ i ∈ range 64, sg (red i) * sg (red (x.v ^^^ i)) from X.sum (n:=6) (fun i => sg (red i) * sg (red (x.v ^^^ i)))]
  simp only [eq, sum_sub_distrib, ← mul_sum, hn]; split <;> norm_num

theorem Aq : A (q : Y n → ℝ) = 1/8 := by
  rw [prodA]; simp only [q, Ac, AQ]

theorem corr (x : Y n) : A (fun y => q y * q (x+y)) = zeroBit x := by
  rw [prodA]; simp only [q, Prod.fst_add, Ac, QQ, zeroBit]

theorem Az : A (zeroBit : Y n → ℝ) = 1/64 := by
  rw [prodA]; change A (fun x : X 6 => A fun _ : X n => if x.v = 0 then 1 else 0) = _
  simp_rw [Ac]
  rw [A, X.card]
  have h (x : X 6) : x.v = 0 ↔ x = 0 := ⟨fun h => X.ext h, fun h => by rw [h]; rfl⟩
  norm_num [h]

theorem slide (x : Y n) (f : Y n → ℝ) : A (fun y => f (x+y)) = A f := by
  simp_rw [add_comm x]; exact shift _ _

theorem aq (x : Y n) : A (fun y => q (x+y)) = 1/8 := (slide _ _).trans Aq

theorem doubleCorr (x y : Y n) :
    A (fun z => q (x+z) * q (y+z)) = zeroBit (x+y) := by
  conv_lhs => rw [← slide x]
  simp only [twiceL, ← add_assoc y x, add_comm y x, corr]

theorem qz (x : Y n) : q x * zeroBit x = zeroBit x := by
  unfold zeroBit; split
  next h => unfold q Q; rw [h, mul_one]; rfl
  · ring

def Support (f : Y n → ℝ) := ∀ x, f x ≠ 0 → q x = -1

theorem Support.away {f : Y n → ℝ} (hf : Support f) (x : Y n) : f x * zeroBit x = 0 := by
  by_cases h : f x = 0
  · rw [h, zero_mul]
  have he := qz x
  rw [hf x h] at he
  rw [show zeroBit x = 0 by linarith, mul_zero]

end RamseyTensor
