import Conjectures.RamseyMultiplicityTensor.Blowup
import Conjectures.RamseyMultiplicityTensor.CountFull

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

/-- Special blue rows; W is parametrized by its *red* weights. -/
def blue (five : Bool) : Rows ℝ := fun i t => row five i t / (120:ℝ)
def V4 := weight (labels (n:=4) (blue false))
def V5 := weight (labels (n:=5) (blue true))
def W (g d : ℝ) := weight (labels (n:=4) (wrow (1-g) (1-d)))

variable {n : ℕ}

/-- On all other differences this is exactly the exclusive-or of the
three pair tests and the nonzero test on the ternary coordinate. -/
theorem rule (r : Rows ℝ) (i : V n) :
    weight (labels r) i =
    if i.2 = 0 ∧ special i.1.1.v then 1 - r (idx i.1.1.v) i.1.2.v
    else if red i.1.1.v ^^ decide (i.2 ≠ 0) then 1 else 0 := by
  by_cases a : i.2 = 0
  · cases b : special i.1.1.v
    · simp [weight, mix, ten, sig, pt, m, labels, pad, a, b, q, Q, sg]
      split <;> norm_num
    · have hq : q i.1 = -1 := redSpecial _ b
      simp [weight, mix, ten, sig, pt, m, labels, pad, a, b, hq]; ring
  · simp [weight, mix, ten, sig, pt, a, q, Q, sg]
    cases red i.1.1.v <;> norm_num

theorem valid (r : Rows ℝ)
    (h : ∀ i : Fin 13, ∀ t : Fin (2^n), 0 ≤ r i t ∧ r i t ≤ 1) :
    Valid (weight (labels (n:=n) r)) := by
  refine ⟨ws _, ?_⟩
  intro i
  rw [rule]
  split
  next e =>
    have bound : ∀ x : Fin 64, special x.val → idx x.val < 13 := by decide +kernel
    have hh := h ⟨_,bound ⟨i.1.1.v,i.1.1.lt⟩ e.2⟩ ⟨_,i.1.2.lt⟩
    dsimp at hh; constructor <;> linarith
  · split <;> norm_num

theorem validV (five : Bool) :
    Valid (weight (labels (n:=if five then 5 else 4) (blue five))) := by
  apply valid
  have b : ∀ i : Fin 13, ∀ t : Fin (2^(if five then 5 else 4)),
      row five i.val t.val ≤ 120 := by cases five <;> decide +kernel
  intro i t
  have hh : (row five i t : ℝ) ≤ 120 := by exact_mod_cast b i t
  unfold blue; constructor
  · positivity
  · linarith

theorem validW {g d : ℝ} (hg : 0 ≤ g ∧ g ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) :
    Valid (W g d) := by
  apply valid
  intro i t; unfold wrow
  split <;> split <;> constructor <;> linarith

theorem vCover (five : Bool) :
    Covers n (nz (row five)) (blue five) := by
  intro x i h
  simp [nz] at h
  simp only [pad, blue] at *
  split <;> simp_all

theorem wCover (g d : ℝ) :
    Covers n (nz (wrow 1 1)) (wrow g d) := by
  intro x i h
  simp [nz, pad, wrow] at h
  unfold pad wrow
  split_ifs <;> simp_all

end RamseyTensor
