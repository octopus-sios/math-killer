import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Push

/-!
# Permutation slices in Gessel–Zhuang, Conjecture 7.1

Use size `m+1` throughout. Biruns are counted as one plus the changes in the
adjacent comparison word (one birun for the singleton). A fall and a rise of
that word mark the two possible junctions of maximal monotone pieces.
-/

namespace GesselZhuang
open Finset Polynomial
open scoped BigOperators

abbrev Perm (m : ℕ) := Equiv.Perm (Fin (m + 1))
abbrev Word (m : ℕ) := Fin m → Bool
variable {m : ℕ}

def desc (p : Perm m) : Word m := fun i => decide (p i.succ < p i.castSucc)

def flip (a : Word m) : Word m := fun i => !(a i)

/-- Count 0-to-1 transitions starting at bit `b`. -/
def rises (b : Bool) (a : Word m) : ℕ :=
  #{i : Fin m | Fin.cons (α := fun _ => Bool) b a i.castSucc < a i}

/-- Peaks: the first edge cannot contribute, even when it is a descent. -/
def pk (p : Perm m) := rises true (desc p)

def lpk (p : Perm m) := rises false (desc p)

def br (p : Perm m) := 1 + pk p + rises true (flip (desc p))

def udr (p : Perm m) := 1 + lpk p + rises true (flip (desc p))

inductive Family | a | b | c | d | e | f | g
  deriving DecidableEq

def stat (fam : Family) (p : Perm m) := match fam with
  | .a | .d => pk p
  | .b | .c => lpk p
  | .e | .f => udr p
  | .g => br p

def left : Family → Bool
  | .b | .d | .f => true
  | _ => false

noncomputable def wt (L : Bool) (a : Word m) : ℝ[X] :=
  if L then X ^ rises false a else X ^ (rises true a + 1)

/-- The literal polynomials (a)–(g), including the shift of the peak column. -/
noncomputable def row (m : ℕ) (fam : Family) (k : ℕ) : ℝ[X] :=
  ∑ p : Perm m, if stat fam p = k then wt (left fam) (desc p.symm) else 0

def index (fam : Family) (k : ℕ) := match fam with
  | .a | .d => 2 * k + 2
  | .b | .c => 2 * k + 1
  | _ => k

@[simp] theorem desc_true (p : Perm m) (i : Fin m) :
    desc p i = true ↔ p i.succ < p i.castSucc := by simp [desc]

@[simp] theorem desc_false (p : Perm m) (i : Fin m) :
    desc p i = false ↔ p i.castSucc < p i.succ := by
  have h : p i.castSucc ≠ p i.succ := p.injective.ne (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne
  simp [desc, le_iff_lt_or_eq, h]

@[simp] theorem flip_flip (a : Word m) : flip (flip a) = a := by
  ext i
  simp [flip]

theorem rises_zero (b : Bool) (a : Word m) :
    rises b a = 0 ↔ ∀ i : Fin m, a i ≤ Fin.cons (α := fun _ => Bool) b a i.castSucc := by
  simp [rises, Finset.filter_eq_empty_iff]

theorem internal_zero (a : Word m) : rises true a = 0 ↔ Antitone a := by
  rw [rises_zero]
  cases m with
  | zero => simp [Antitone]
  | succ m =>
    rw [Fin.antitone_iff_succ_le]
    constructor
    · intro h i
      simpa using h i.succ
    · intro h i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using h j

theorem initial_zero (a : Word m) : rises false a = 0 ↔ ∀ i, a i = false := by
  rw [rises_zero]
  constructor
  · intro h i
    have hb : ∀ b : Bool, b ≤ false ↔ b = false := by decide
    cases m with
    | zero => exact Fin.elim0 i
    | succ m =>
      induction i using Fin.induction with
      | zero => simpa [hb] using h 0
      | succ i ih => simpa [ih, hb] using h i.succ
  · intro h i
    simp [h]

theorem peaks_le_one (b : Bool) {a : Word m} (h : Monotone a) :
    rises b a ≤ 1 := by
  let S := univ.filter (fun i : Fin m => Fin.cons (α := fun _ => Bool) b a i.castSucc < a i)
  have noTwo : ∀ i ∈ S, ∀ j ∈ S, ¬i < j := by
    intro i hi j hj hij
    have hu := (mem_filter.mp hi).2
    have hv := (mem_filter.mp hj).2
    cases m with
    | zero => exact Fin.elim0 j
    | succ m =>
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show j ≠ 0 from ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij))
      have hk := h (show i ≤ k.castSucc from Nat.le_of_lt_succ (show i.val < k.val + 1 from hij))
      simp only [Fin.castSucc_succ, Fin.cons_succ] at hv
      have impossible : ∀ a b c d : Bool, a < b → b ≤ c → c < d → False := by decide
      exact impossible _ _ _ _ hu hk hv
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact le_antisymm (not_lt.mp (noTwo j hj i hi)) (not_lt.mp (noTwo i hi j hj))

theorem anti_flip (a : Word m) : Antitone (flip a) ↔ Monotone a := by
  have e : ∀ b c : Bool, ((!b) ≤ (!c)) ↔ c ≤ b := by decide
  simp only [Antitone, Monotone, flip, e]

def Valley (p : Perm m) := Antitone (desc p)
def Mountain (p : Perm m) := Monotone (desc p)

theorem pk_zero (p : Perm m) : pk p = 0 ↔ Valley p := internal_zero _
theorem lpk_zero (p : Perm m) : lpk p = 0 ↔ ∀ i, desc p i = false := initial_zero _

theorem udr_le_two (p : Perm m) : udr p ≤ 2 ↔ Mountain p := by
  have e : rises true (flip (desc p)) = 0 ↔ Mountain p :=
    (internal_zero _).trans (anti_flip _)
  unfold udr
  constructor
  · intro h
    by_cases h0 : lpk p = 0
    · intro i j _
      simp [(lpk_zero _).mp h0]
    · apply e.mp
      omega
  · intro h
    rw [e.mpr h]
    have := peaks_le_one false h
    unfold lpk
    omega

theorem br_le_two (p : Perm m) : br p ≤ 2 ↔ Valley p ∨ Mountain p := by
  have e : rises true (flip (desc p)) = 0 ↔ Mountain p :=
    (internal_zero _).trans (anti_flip _)
  unfold br
  constructor
  · rw [← pk_zero, ← e]
    omega
  · rintro (h | h)
    · rw [(pk_zero p).mpr h]
      have h' : Monotone (flip (desc p)) := (anti_flip _).mp (by simpa using (show Antitone (desc p) from h))
      have := peaks_le_one true h'
      omega
    · rw [e.mpr h]
      have := peaks_le_one true h
      unfold pk
      omega

theorem br_one (p : Perm m) : br p = 1 ↔ Valley p ∧ Mountain p := by
  have e : rises true (flip (desc p)) = 0 ↔ Mountain p :=
    (internal_zero _).trans (anti_flip _)
  rw [← pk_zero, ← e]
  unfold br
  omega

end GesselZhuang
