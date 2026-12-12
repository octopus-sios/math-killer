import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Power sums and the elementary column

Use coefficients indexed by actual partitions (multisets of positive
parts). The elementary function is given by its cycle-index expansion.
We derive both the elementary norm recurrence and the p₁ matrix element
directly from the α-scalar product, not from a Jack norm or Pieri formula.
-/

namespace StanleyJackNearPieri.Power

open Nat.Partition Finset

def z (s : Multiset ℕ) : ℕ :=
  ∏ i ∈ s.toFinset, i ^ s.count i * Nat.factorial (s.count i)

theorem z_cons (j : ℕ) (s : Multiset ℕ) :
    z (j ::ₘ s) = (s.count j+1)*j*z s := by
  let f (t : Multiset ℕ) (i : ℕ) := i ^ t.count i * Nat.factorial (t.count i)
  have old : z s = ∏ i ∈ insert j s.toFinset, f s i := by
    by_cases h : j ∈ s.toFinset
    · rw [insert_eq_of_mem h]; rfl
    · rw [prod_insert h]
      have h₀ : s.count j = 0 := Multiset.count_eq_zero.mpr (by simpa using h)
      have h₁ : f s j = 1 := by simp [f, h₀]
      rw [h₁, one_mul]; rfl
  have hj : j ∈ insert j s.toFinset := mem_insert_self ..
  have change₁ : f (j ::ₘ s) j = (s.count j+1)*j*f s j := by
    simp only [f, Multiset.count_cons_self, pow_succ, Nat.factorial_succ]
    ring
  have change₂ :
      (∏ i ∈ (insert j s.toFinset).erase j, f (j ::ₘ s) i) =
      ∏ i ∈ (insert j s.toFinset).erase j, f s i := by
    refine prod_congr rfl fun i hi => ?_
    simp only [f, Multiset.count_cons_of_ne (mem_erase.mp hi).1]
  rw [old, show z (j ::ₘ s) = ∏ i ∈ insert j s.toFinset, f (j ::ₘ s) i by
    unfold z; rw [Multiset.toFinset_cons]]
  rw [← mul_prod_erase _ (f (j ::ₘ s)) hj, ← mul_prod_erase _ (f s) hj,
    change₁, change₂, mul_assoc]

variable {R : Type*} [Field R] [CharZero R] {n : ℕ}

theorem z_ne (p : Nat.Partition n) : (z p.parts : R) ≠ 0 := by
  have hz : z p.parts ≠ 0 := by
    unfold z
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact (Nat.mul_pos (Nat.pow_pos (p.parts_pos (Multiset.mem_toFinset.mp hi)))
      (Nat.factorial_pos _)).ne'
  exact_mod_cast hz

abbrev Sym (R : Type*) (n : ℕ) := Nat.Partition n → R

/-- Stanley's α-scalar product in power-sum coordinates. -/
def scalar (a : R) (F G : Sym R n) : R :=
  ∑ p, F p * G p * (z p.parts : R) * a^p.parts.card

/-- Coefficient of p_ρ in eₙ. -/
def elem (R : Type*) [Field R] (n : ℕ) : Sym R n :=
  fun p => (-1 : R)^(n+p.parts.card) / (z p.parts : R)

/-- Add one 1 to the multiset indexing a power-sum monomial. -/
def timesOne (F : Sym R n) : Sym R (n+1) :=
  fun p => if h : 1 ∈ p.parts then
      F (partitionWithPartEquiv (a := 1) (by decide) (Nat.succ_pos n) ⟨p,h⟩)
    else 0

def massAt (a : R) (p : Nat.Partition n) := a^p.parts.card / (z p.parts : R)
def mass (a : R) (n : ℕ) := ∑ p : Nat.Partition n, massAt a p

theorem elem_square (a : R) (p : Nat.Partition n) :
    elem R n p * elem R n p * (z p.parts : R) * a^p.parts.card = massAt a p := by
  have he : (-1 : R)^(n+p.parts.card)*(-1 : R)^(n+p.parts.card) = 1 := by
    rw [← mul_pow]; simp
  unfold elem massAt
  have hz : (z p.parts : R) ≠ 0 := z_ne p
  rw [div_mul_div_comm, he]
  field_simp

theorem norm_elem (a : R) (n : ℕ) : scalar a (elem R n) (elem R n) = mass a n :=
  sum_congr rfl fun p _ => elem_square a p

theorem timesOne_elem (n : ℕ) (p : Nat.Partition (n+1)) :
    timesOne (elem R n) p = (p.parts.count 1 : R) * elem R (n+1) p := by
  unfold timesOne
  split
  next h =>
    let q := partitionWithPartEquiv (a := 1) (by decide) (Nat.succ_pos n) ⟨p,h⟩
    have hq : p.parts = 1 ::ₘ q.parts := (Multiset.cons_erase h).symm
    have hz : (z q.parts : R) ≠ 0 := z_ne q
    have hn : (q.parts.count 1 : R)+1 ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero (q.parts.count 1))
    change elem R n q = _
    unfold elem
    rw [hq, z_cons, Multiset.count_cons_self, Multiset.card_cons,
      show n + 1 + (q.parts.card+1) = n+q.parts.card+2 by omega, pow_add]
    push_cast
    field_simp
    ring
  next h => simp [Multiset.count_eq_zero.mpr h]

/-- Removing a marked part, with a test function on the full cycle type. -/
theorem mark (a : R) (j : ℕ) (hj : 1 ≤ j) (hn : j ≤ n) (f : Multiset ℕ → R) :
    (∑ p : Nat.Partition n, (p.parts.count j : R)*j*massAt a p*f p.parts) =
      a * ∑ q : Nat.Partition (n-j), massAt a q*f (j ::ₘ q.parts) := by
  let g (p : Nat.Partition n) := (p.parts.count j : R)*j*massAt a p*f p.parts
  let has (p : Nat.Partition n) := j ∈ p.parts
  have ho : (∑ p : {p : Nat.Partition n // ¬has p}, g p) = 0 := by
    apply sum_eq_zero
    intro p _
    have ht : p.val.parts.count j = 0 := Multiset.count_eq_zero.mpr p.property
    simp [g, ht]
  change ∑ p, g p = _
  rw [← Fintype.sum_subtype_add_sum_subtype has g, ho, add_zero, Finset.mul_sum]
  let e := partitionWithPartEquiv hj hn
  rw [← Equiv.sum_comp e.symm (fun p => g p.val)]
  refine sum_congr rfl fun q _ => ?_
  have hz : (z q.parts : R) ≠ 0 := z_ne q
  have h₁ : (j : R) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have h₂ : (q.parts.count j : R)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (q.parts.count j)
  simp only [g, e, massAt, partitionWithPartEquiv_symm_apply_parts, z_cons,
    Multiset.count_cons_self, Multiset.card_cons, pow_succ]
  push_cast
  field_simp

private theorem count_sum (p : Nat.Partition n) :
    (n : R) = ∑ i ∈ range n, (p.parts.count (i+1) : R)*((i+1 : ℕ) : R) := by
  have hs : p.parts.toFinset ⊆ range (n+1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_of_mem_parts (Multiset.mem_toFinset.mp hi)))
  have he := sum_multiset_count_of_subset p.parts _ hs
  rw [p.parts_sum, sum_range_succ'] at he
  simp only [smul_eq_mul, mul_zero, add_zero] at he
  exact_mod_cast he

theorem mass_euler (a : R) (n : ℕ) :
    (n : R) * mass a n = a * ∑ i ∈ range n, mass a i := by
  calc
    _ = ∑ p : Nat.Partition n, ∑ i ∈ range n,
        (p.parts.count (i+1) : R)*((i+1 : ℕ) : R)*massAt a p := by
      unfold mass
      rw [Finset.mul_sum]
      exact sum_congr rfl fun p _ => by rw [count_sum p, Finset.sum_mul]
    _ = ∑ i ∈ range n, a * mass a (n-1-i) := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i hi => ?_
      have he := mark a (i+1) (by omega) (mem_range.mp hi) (fun _ => 1)
      rw [show n-1-i = n-(i+1) by omega]
      simpa only [mul_one, mass] using he
    _ = _ := by rw [← Finset.mul_sum, sum_range_reflect]

theorem mass_succ (a : R) (n : ℕ) :
    ((n : R)+1)*mass a (n+1) = (a+n)*mass a n := by
  have he := mass_euler a (n+1)
  rw [sum_range_succ, mul_add, ← mass_euler, Nat.cast_add, Nat.cast_one] at he
  rw [he]; ring

theorem one_elem (a : R) (n : ℕ) :
    scalar a (timesOne (elem R n)) (elem R (n+1)) = a * mass a n := by
  have he := mark (n := n+1) a 1 (by decide) (Nat.succ_pos n) (fun _ => 1)
  simp only [Nat.cast_one, mul_one] at he
  rw [show a*mass a n = _ from he.symm]
  refine sum_congr rfl fun p _ => ?_
  rw [timesOne_elem, ← elem_square]
  ring

end StanleyJackNearPieri.Power
