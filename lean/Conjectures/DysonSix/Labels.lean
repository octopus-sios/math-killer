import Conjectures.DysonSix.Codec
import Conjectures.DysonSix.Symmetries

/-! ## Palindromes and their complement partners -/

noncomputable section

namespace DysonSix.Raw

open Search

def alt (i : Nat) := bif Nat.beq (Nat.mod (Nat.div i 35) 2) 0 then Nat.add i 35 else Nat.sub i 35

def labelOK (j : Nat) :=
  pal (shorter j) &&
    (bif Nat.blt (partner j) 640 then
      allN (fun i => Nat.beq (digit72 (shorter (partner j)) i)
        (digit72 (shorter j) (alt i))) 140
    else true)

def validLabels (i : Nat) : Nat → Bool
  | 0 => true
  | n+1 => labelOK i && validLabels (i+1) n

def Labels (i : Nat) := ∀ j, i ≤ j → j < 640 → labelOK j = true

private theorem combineLabels {i n : Nat} (h : validLabels i n = true) (next : Labels (i+n)) :
    Labels i := by
  induction n generalizing i with
  | zero => exact next
  | succ n ih =>
    rw [validLabels,Bool.and_eq_true] at h
    intro j hj lt
    rcases Nat.eq_or_lt_of_le hj with rfl | l
    · exact h.1
    · exact ih h.2 (by rwa [show i+1+n = i+(n+1) by omega]) j l lt

def exchange : Equiv.Perm (Fin 140) :=
  let f (i : Fin 140) : Fin 140 := ⟨alt i, (show ∀ j : Fin 140, alt j < 140 by decide +kernel) i⟩
  let t : Function.Involutive f := by
    unfold Function.Involutive
    dsimp [f]
    decide +kernel
  ⟨f,f,t,t⟩

theorem label_mate (all : Labels 0) {j : ℕ} (hj : j < 640) (hp : partner j < 640)
    (i : Fin 140) :
    vector (shorter (partner j)) i = vector (shorter j) (exchange i) := by
  have t := (Bool.and_eq_true _ _).mp (all j (Nat.zero_le _) hj) |>.2
  rw [Nat.blt_eq.mpr hp,Bool.cond_true] at t
  have e := Nat.beq_eq.mp (allN_spec _ _ t i i.isLt)
  unfold vector
  rw [e]
  rfl

set_option exponentiation.threshold 11000 in
set_option maxRecDepth 8192 in
theorem label_rep (all : Labels 0) {j : ℕ} (hj : j < 640) :
    Represents (n := 138) radix 65536 (labels j) (vector (shorter j)) := by
  have t := (Bool.and_eq_true _ _).mp (all j (Nat.zero_le _) hj) |>.1
  have e : shorter j < 2^10080 := by
    have le : shorter j ≤ mask 10080 := Nat.and_le_right
    have lt : mask 10080 < 2^10080 := by decide +kernel
    exact le.trans_lt lt
  have a : labels j = 2^10080 + shorter j - bias := by
    rw [show labels j = value j by cases j <;> rfl, value,
      show offset = bias by decide +kernel,show Nat.shiftLeft 1 10080 = 2^10080 by decide +kernel]
    rfl
  rw [a]
  exact represents_of_pal e t

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
private theorem blockLabel0 : validLabels 0 32 = true := by decide +kernel
private theorem blockLabel32 : validLabels 32 32 = true := by decide +kernel
private theorem blockLabel64 : validLabels 64 32 = true := by decide +kernel
private theorem blockLabel96 : validLabels 96 32 = true := by decide +kernel
private theorem blockLabel128 : validLabels 128 32 = true := by decide +kernel
private theorem blockLabel160 : validLabels 160 32 = true := by decide +kernel
private theorem blockLabel192 : validLabels 192 32 = true := by decide +kernel
private theorem blockLabel224 : validLabels 224 32 = true := by decide +kernel
private theorem blockLabel256 : validLabels 256 32 = true := by decide +kernel
private theorem blockLabel288 : validLabels 288 32 = true := by decide +kernel
private theorem blockLabel320 : validLabels 320 32 = true := by decide +kernel
private theorem blockLabel352 : validLabels 352 32 = true := by decide +kernel
private theorem blockLabel384 : validLabels 384 32 = true := by decide +kernel
private theorem blockLabel416 : validLabels 416 32 = true := by decide +kernel
private theorem blockLabel448 : validLabels 448 32 = true := by decide +kernel
private theorem blockLabel480 : validLabels 480 32 = true := by decide +kernel
private theorem blockLabel512 : validLabels 512 32 = true := by decide +kernel
private theorem blockLabel544 : validLabels 544 32 = true := by decide +kernel
private theorem blockLabel576 : validLabels 576 32 = true := by decide +kernel
private theorem blockLabel608 : validLabels 608 32 = true := by decide +kernel

theorem allLabels : Labels 0 :=
  combineLabels blockLabel0 (
  combineLabels blockLabel32 (
  combineLabels blockLabel64 (
  combineLabels blockLabel96 (
  combineLabels blockLabel128 (
  combineLabels blockLabel160 (
  combineLabels blockLabel192 (
  combineLabels blockLabel224 (
  combineLabels blockLabel256 (
  combineLabels blockLabel288 (
  combineLabels blockLabel320 (
  combineLabels blockLabel352 (
  combineLabels blockLabel384 (
  combineLabels blockLabel416 (
  combineLabels blockLabel448 (
  combineLabels blockLabel480 (
  combineLabels blockLabel512 (
  combineLabels blockLabel544 (
  combineLabels blockLabel576 (
  combineLabels blockLabel608 (by intro j hj lt; omega))))))))))))))))))))

end DysonSix.Raw

end
