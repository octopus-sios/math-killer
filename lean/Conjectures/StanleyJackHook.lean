import Conjectures.StanleyJackPower
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Integral Jack column and near-column from the first two Gram rows

In the elementary-product triangular basis indexed by conjugates, the
bottom two shapes in degree r+2 are represented by e_{r+2} and
e_{r+1}e₁. Thus we can do this Gram calculation *in power-sum
coordinates* without constructing the rest of the basis. Normalization
is coefficient 1 at p₁ⁿ (only this power-sum monomial can give a
squarefree term, and gives it n! times).
-/

namespace StanleyJackNearPieri.Power

open Finset

variable {R : Type*} [Field R] [CharZero R] {n : ℕ}

def ones (n : ℕ) : Nat.Partition n where
  parts := Multiset.replicate n 1
  parts_pos := by intro i hi; have := (Multiset.mem_replicate.mp hi).2; omega
  parts_sum := by simp

theorem z_ones (n : ℕ) : z (ones n).parts = Nat.factorial n := by
  change z (Multiset.replicate n 1) = _
  induction n with
  | zero => simp [z]
  | succ n ih =>
    rw [Multiset.replicate_succ, z_cons, Multiset.count_replicate_self, ih,
      Nat.factorial_succ, mul_one]

omit [CharZero R] in
theorem elem_ones (n : ℕ) : elem R n (ones n) = 1 / (Nat.factorial n : R) := by
  unfold elem
  rw [z_ones, show (ones n).parts.card = n from Multiset.card_replicate ..,
    pow_add, ← mul_pow]
  simp

def rising (a : R) (n : ℕ) := ∏ i ∈ range n, (a+i)

theorem mass_fact (a : R) (n : ℕ) :
    (Nat.factorial n : R)*mass a n = rising a n := by
  induction n with
  | zero => simp [mass, massAt, z, rising]
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, rising, prod_range_succ,
      ← rising, ← ih]
    calc
      _ = (Nat.factorial n : R) * (((n:R)+1)*mass a (n+1)) := by ring
      _ = _ := by rw [mass_succ]; ring

omit [CharZero R] in
theorem scalar_swap (a : R) (F G : Sym R n) : scalar a F G = scalar a G F := by
  refine sum_congr rfl fun p _ => ?_
  ring

omit [CharZero R] in
theorem scalar_mix (a u v : R) (F G H : Sym R n) :
    scalar a (fun p => u*F p+v*G p) H = u*scalar a F H+v*scalar a G H := by
  unfold scalar
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  ring

omit [CharZero R] in
theorem scalar_scale (a u : R) (F G : Sym R n) :
    scalar a (fun p => u*F p) G = u*scalar a F G := by
  unfold scalar
  rw [Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  ring

def second (R : Type*) [Field R] (n : ℕ) := timesOne (elem R (n+1))

theorem second_moment (a : R) (r : ℕ) :
    scalar a (second R r) (second R r) =
      a * (a * mass a r + mass a (r+1)) := by
  have he := mark (n := r+2) a 1 (by decide) (by omega)
    (fun s => (s.count 1 : R))
  have hf := mark (n := r+1) a 1 (by decide) (by omega) (fun _ => 1)
  simp only [Nat.cast_one, mul_one] at hf
  simp only [Nat.cast_one, mul_one, Multiset.count_cons_self, Nat.cast_add] at he
  calc
    _ = ∑ p : Nat.Partition (r+2),
        (p.parts.count 1 : R)*massAt a p*(p.parts.count 1 : R) := by
      refine sum_congr rfl fun p _ => ?_
      unfold second
      rw [timesOne_elem, ← elem_square]
      ring
    _ = _ := by
      rw [he, ← show (∑ p : Nat.Partition (r+1), (p.parts.count 1 : R)*massAt a p)
        = a*mass a r from hf]
      unfold mass
      rw [← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun p _ => ?_
      ring

def column (R : Type*) [Field R] (n : ℕ) : Sym R n :=
  fun p => (Nat.factorial n : R)*elem R n p

def lower (a : R) (r : ℕ) := (Nat.factorial r : R)*(a+r+1)
def upper (a : R) (r : ℕ) := a*(2*a+r)*rising a r

/-- Formula (1), with m=r+2. -/
def near (a : R) (r : ℕ) : Sym R (r+2) :=
  fun p => lower a r * second R r p +
    (-((Nat.factorial r : R)*(r+2)*a))*elem R (r+2) p

theorem column_ones (n : ℕ) : column R n (ones n) = 1 := by
  have hf : (Nat.factorial n : R) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [column, elem_ones]; field_simp

theorem column_pair (a : R) (n : ℕ) :
    scalar a (column R n) (elem R n) = rising a n := by
  unfold column
  rw [scalar_scale, norm_elem, mass_fact]

theorem column_norm (a : R) (n : ℕ) :
    scalar a (column R n) (column R n) = (Nat.factorial n : R)*rising a n := by
  rw [show scalar a (column R n) (column R n) =
    (Nat.factorial n : R)*scalar a (elem R n) (column R n) from
    scalar_scale a _ (elem R n) (column R n), scalar_swap, column_pair]

theorem near_ones (a : R) (r : ℕ) : near a r (ones (r+2)) = 1 := by
  have hf : (Nat.factorial r : R) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
  have hg : (r:R)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have hh : (r:R)+2 ≠ 0 := by exact_mod_cast (show r+2 ≠ 0 by omega)
  unfold near second lower
  rw [timesOne_elem, elem_ones, show (ones (r+2)).parts.count 1 = r+2 from
    Multiset.count_replicate_self .., Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  rw [show (r:R)+1+1 = r+2 by ring]
  field_simp
  ring

theorem near_orthogonal (a : R) (r : ℕ) :
    scalar a (near a r) (elem R (r+2)) = 0 := by
  unfold near second lower
  rw [scalar_mix, one_elem, norm_elem]
  have he := mass_succ a (r+1)
  push_cast at he
  linear_combination - (Nat.factorial r : R)*a * he

theorem near_pair (a : R) (r : ℕ) :
    scalar a (near a r) (second R r) = upper a r := by
  unfold near lower upper
  rw [scalar_mix, second_moment, scalar_swap a (elem R (r+2)), ← mass_fact]
  unfold second
  rw [one_elem]
  linear_combination (Nat.factorial r : R)*a*(1-a) * mass_succ a r

theorem near_norm (a : R) (r : ℕ) :
    scalar a (near a r) (near a r) = lower a r * upper a r := by
  calc
    _ = lower a r * scalar a (second R r) (near a r) +
        (-((Nat.factorial r : R)*(r+2)*a))*scalar a (elem R (r+2)) (near a r) :=
      scalar_mix ..
    _ = _ := by rw [scalar_swap, near_pair, scalar_swap, near_orthogonal, mul_zero, add_zero]

/-- The second Gram row, with its normalization imposed independently
of the explicit formula. -/
def IsNear (a : R) (r : ℕ) (F : Sym R (r+2)) : Prop :=
  (∃ u v : R, ∀ p, F p = u*second R r p + v*elem R (r+2) p) ∧
  F (ones (r+2)) = 1 ∧ scalar a F (elem R (r+2)) = 0

theorem isNear (a : R) (r : ℕ) : IsNear a r (near a r) :=
  ⟨⟨_,_,fun _ => rfl⟩, near_ones a r, near_orthogonal a r⟩

private theorem coefficients (a : R) (r : ℕ) (F : Sym R (r+2))
    (hf : IsNear a r F) (hn : mass a (r+1) ≠ 0) :
    ∃ u v : R, (∀ p, F p = u*second R r p + v*elem R (r+2) p) ∧
      u*((r:R)+2)+v = Nat.factorial (r+2) ∧
      ((r:R)+2)*u*a + v*(a+r+1) = 0 := by
  obtain ⟨⟨u,v,he⟩,hm,ho⟩ := hf
  refine ⟨u,v,he,?_,?_⟩
  · have hz : (Nat.factorial (r+2) : R) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (r+2)).ne'
    rw [he, second, timesOne_elem, elem_ones, show (ones (r+2)).parts.count 1 = r+2 from
      Multiset.count_replicate_self .., Nat.cast_add, Nat.cast_ofNat] at hm
    field_simp at hm
    linear_combination hm
  · rw [funext he, scalar_mix, norm_elem, second, one_elem] at ho
    have hm' := mass_succ a (r+1)
    push_cast at hm'
    apply mul_right_cancel₀ hn
    linear_combination ((r:R)+2)*ho - v*hm'

theorem near_unique (a : R) (r : ℕ) (F : Sym R (r+2))
    (hf : IsNear a r F) (hn : mass a (r+1) ≠ 0) : F = near a r := by
  obtain ⟨u,v,he,hs,ht⟩ := coefficients a r F hf hn
  obtain ⟨x,y,hj,hk,hl⟩ := coefficients a r (near a r) (isNear a r) hn
  have hc : ((r:R)+2)*((r:R)+1) ≠ 0 := by
    exact_mod_cast (show (r+2)*(r+1) ≠ 0 from mul_ne_zero (by omega) (by omega))
  have hu : u = x := by
    apply mul_right_cancel₀ hc
    linear_combination (a+r+1)*hs - (a+r+1)*hk - ht + hl
  have hv : v = y := by rw [hu] at hs; exact add_left_cancel (hs.trans hk.symm)
  funext p
  rw [he, hj, hu, hv]

noncomputable section

/-- In the rational-function field the Gram denominator never vanishes. -/
theorem mass_ne (r : ℕ) : mass (RatFunc.X : RatFunc ℚ) r ≠ 0 := by
  have h : rising (RatFunc.X : RatFunc ℚ) r ≠ 0 := by
    unfold rising
    apply prod_ne_zero_iff.mpr
    intro i _
    have hi : (Polynomial.X : Polynomial ℚ) + (i : Polynomial ℚ) ≠ 0 := by
      intro he
      have hh := congrArg (Polynomial.eval (1:ℚ)) he
      have ht : (1:ℚ)+i ≠ 0 := by exact_mod_cast (show 1+i ≠ 0 by omega)
      exact ht (by simpa using hh)
    simpa only [map_add, map_natCast, RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero hi
  intro he
  rw [← mass_fact, he, mul_zero] at h
  exact h rfl

theorem gram_iff (r : ℕ) (F : Sym (RatFunc ℚ) (r+2)) :
    IsNear RatFunc.X r F ↔ F = near RatFunc.X r :=
  ⟨fun h => near_unique _ _ _ h (mass_ne _), fun h => h.symm ▸ isNear _ _⟩

end
end StanleyJackNearPieri.Power
