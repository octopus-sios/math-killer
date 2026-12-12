import Conjectures.Schrijver.Pins
import Mathlib.Tactic.Positivity

/-! Parallel exact integer comparisons by guard digits. Each lane contains
n payload bits and a high bit. Operand bounds are certified independently. -/

namespace SchrijverEulerianOrientations.Five
variable {α : Type*}

theorem pack_add (n : ℕ) (f g : α → ℕ) (xs : List α) :
    pack n f xs + pack n g xs = pack n (fun x => f x + g x) xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => rw [pack,pack,pack,← ih]; ring

theorem pack_mul (n : ℕ) (a : ℕ) (f : α → ℕ) (xs : List α) :
    a * pack n f xs = pack n (fun x => a * f x) xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => rw [pack,pack,← ih]; ring

def compareAll (n : ℕ) (xs : List α) (a b : ℕ) :=
  (flags n xs + b - a) &&& flags n xs = flags n xs

theorem compare_sound (n : ℕ) (xs : List α) (f g : α → ℕ)
    (hf : ∀ x ∈ xs, f x ≤ 2^n) (hg : ∀ x ∈ xs, g x < 2^n)
    (h : compareAll n xs (pack n f xs) (pack n g xs)) :
    ∀ x ∈ xs, f x ≤ g x := by
  have hd (ys : List α) (hy : ∀ x ∈ ys, f x ≤ 2^n) :
      pack n f ys ≤ flags n ys := by
    unfold flags
    induction ys with
    | nil => simp [pack]
    | cons x ys ih =>
      rw [pack,pack]
      exact Nat.add_le_add (hy _ (by simp))
        (Nat.mul_le_mul_left _ (ih (fun i hi => hy i (by simp [hi]))))
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hfx := hf x (by simp)
    have hgx := hg x (by simp)
    have hf' : ∀ i ∈ xs, f i ≤ 2^n := fun i hi => hf i (by simp [hi])
    have hg' : ∀ i ∈ xs, g i < 2^n := fun i hi => hg i (by simp [hi])
    have ht := hd xs hf'
    have hh : 2^n + g x - f x < 2^(n+1) := by rw [pow_succ]; omega
    have hh' : 2^n < 2^(n+1) := by rw [pow_succ]; omega
    have he : flags n (x::xs) + pack n g (x::xs) - pack n f (x::xs) =
        2^n + g x - f x + 2^(n+1) * (flags n xs + pack n g xs - pack n f xs) := by
      change 2^n + 2^(n+1)*flags n xs + (g x + 2^(n+1)*pack n g xs) -
        (f x + 2^(n+1)*pack n f xs) = _
      rw [Nat.mul_sub, Nat.mul_add]
      have := Nat.mul_le_mul_left (2^(n+1)) ht
      omega
    unfold compareAll at h
    rw [he, show flags n (x::xs) = 2^n + 2^(n+1)*flags n xs from rfl] at h
    have hs := congrArg (fun m => m >>> (n+1)) h
    rw [Nat.shiftRight_and_distrib] at hs
    simp only [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _
      _ (by positivity : 0 < 2^(n+1)), Nat.div_eq_of_lt hh, Nat.div_eq_of_lt hh', zero_add] at hs
    have hm := congrArg (fun m => m % 2^(n+1)) h
    simp only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh,
      Nat.mod_eq_of_lt hh'] at hm
    have ha := @Nat.and_le_left (2^n + g x - f x) (2^n)
    rw [hm] at ha
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    exact ih hf' hg' hs i hi

end SchrijverEulerianOrientations.Five
