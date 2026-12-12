import Conjectures.StanleyJackHook

/-!
# An integral near-column family by direct power-sum convolution

For m=r+2 and n≥0, compute the scalar for input shapes (1ⁿ), (2,1ʳ)
and output (2,1ⁿ⁺ʳ). In fact pairing against the near-column after
multiplication by J_(2,1ʳ) depends on the other factor only through
its pairing with eₙ. No general Pieri theorem is used.
-/

namespace StanleyJackNearPieri.Power

open Finset

variable {R : Type*} [Field R] {n m : ℕ}

def join (p : Nat.Partition n) (q : Nat.Partition m) : Nat.Partition (n+m) where
  parts := p.parts+q.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.mp hi with h|h
    · exact p.parts_pos h
    · exact q.parts_pos h
  parts_sum := by rw [Multiset.sum_add, p.parts_sum, q.parts_sum]

/-- Product in the power-sum basis: p_ρ p_σ = p_(ρ∪σ). -/
def mul (F : Sym R n) (G : Sym R m) : Sym R (n+m) :=
  fun t => ∑ p, ∑ q, if join p q = t then F p * G q else 0

def test (F H : Sym R n) := ∑ p, F p * H p

theorem test_mul (F : Sym R n) (G : Sym R m) (H : Sym R (n+m)) :
    test (mul F G) H = ∑ p, ∑ q, F p*G q*H (join p q) := by
  unfold test mul
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  simp [ite_mul]

def signEval (a : R) (p : Nat.Partition n) : R :=
  (-1 : R)^(n+p.parts.card)*a^p.parts.card

def markEval (a : R) (p : Nat.Partition n) : R :=
  (p.parts.count 1 : R)*signEval a p

theorem sign_join (a : R) (p : Nat.Partition n) (q : Nat.Partition m) :
    signEval a (join p q) = signEval a p*signEval a q := by
  simp only [signEval, join, Multiset.card_add, pow_add]
  ring

theorem mark_join (a : R) (p : Nat.Partition n) (q : Nat.Partition m) :
    markEval a (join p q) = markEval a p*signEval a q+signEval a p*markEval a q := by
  unfold markEval
  rw [sign_join, show (join p q).parts.count 1 = p.parts.count 1 + q.parts.count 1
    from Multiset.count_add .., Nat.cast_add]
  ring

private theorem outerSum (F H : Sym R n) (G J : Sym R m) :
    (∑ p, ∑ q, F p*G q*(H p*J q)) = test F H * test G J := by
  unfold test
  rw [Finset.sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun q _ => by ring

theorem test_sign (a : R) (F : Sym R n) (G : Sym R m) :
    test (mul F G) (signEval a) = test F (signEval a) * test G (signEval a) := by
  rw [test_mul]
  simp only [sign_join]
  exact outerSum ..

theorem test_mark (a : R) (F : Sym R n) (G : Sym R m) :
    test (mul F G) (markEval a) = test F (markEval a) * test G (signEval a) +
      test F (signEval a) * test G (markEval a) := by
  rw [test_mul]
  simp only [mark_join, mul_add, Finset.sum_add_distrib]
  rw [outerSum, outerSum]

variable [CharZero R]

theorem test_elem (a : R) (F : Sym R n) :
    test F (signEval a) = scalar a F (elem R n) := by
  refine sum_congr rfl fun p _ => ?_
  have hz : (z p.parts : R) ≠ 0 := z_ne p
  unfold signEval elem
  field_simp

theorem test_second (a : R) (r : ℕ) (F : Sym R (r+2)) :
    test F (markEval a) = scalar a F (second R r) := by
  refine sum_congr rfl fun p _ => ?_
  have hz : (z p.parts : R) ≠ 0 := z_ne p
  unfold second
  rw [timesOne_elem]
  unfold markEval signEval elem
  field_simp

theorem mul_column_zero (a : R) (F : Sym R n) (r : ℕ) :
    scalar a (mul F (near a r)) (column R (n+(r+2))) = 0 := by
  rw [scalar_swap]
  unfold column
  rw [scalar_scale, scalar_swap, ← test_elem, test_sign,
    test_elem a (near a r), near_orthogonal, mul_zero, mul_zero]

theorem scalar_near (a : R) (r : ℕ) (H : Sym R (r+2)) :
    scalar a H (near a r) =
      lower a r * test H (markEval a) +
        (-((Nat.factorial r : R)*(r+2)*a))*test H (signEval a) := by
  rw [scalar_swap, test_second, test_elem, scalar_swap a H (second R r),
    scalar_swap a H (elem R (r+2))]
  exact scalar_mix a _ _ (second R r) (elem R (r+2)) H

theorem mul_near_output (a : R) (F : Sym R n) (r : ℕ) :
    scalar a (mul F (near a r)) (near a (n+r)) =
      lower a (n+r) * (scalar a F (elem R n) * upper a r) := by
  have he : test (near a r) (signEval a) = 0 := by rw [test_elem, near_orthogonal]
  have hu : test (near a r) (markEval a) = upper a r := by rw [test_second, near_pair]
  let U := mul F (near a r)
  have hz : test U (signEval a) = 0 := by
    unfold U
    rw [test_sign, he, mul_zero]
  have hm : test U (markEval a) = scalar a F (elem R n) * upper a r := by
    unfold U
    rw [test_mark, he, hu, mul_zero, zero_add, test_elem]
  have eq : scalar a U (near a (n+r)) = lower a (n+r) * test U (markEval a) +
      (-((Nat.factorial (n+r) : R)*((↑(n+r) : R)+2)*a))*test U (signEval a) :=
    scalar_near a (n+r) U
  rw [hz, hm, mul_zero, add_zero] at eq
  exact eq

theorem column_near (a : R) (n r : ℕ) :
    scalar a (mul (column R n) (near a r)) (near a (n+r)) =
      lower a (n+r) * (rising a n * upper a r) := by
  rw [mul_near_output, column_pair]

/-- The factorization actually lifts to ℕ[X]. -/
noncomputable def answer (n r : ℕ) : Polynomial ℕ :=
  let X := (Polynomial.X : Polynomial ℕ)
  let rise (j : ℕ) := ∏ i ∈ range j, (X+i)
  ((Nat.factorial (n+r) : Polynomial ℕ)*(X+↑(n+r)+1)) *
    (rise n * (X*(2*X+r)*rise r))

/-- The two Gram rows are selected by their independent specifications.
Existence and uniqueness for every degree follow from isNear and gram_iff. -/
theorem integral_product (n r : ℕ) (F : Sym (RatFunc ℚ) (r+2))
    (G : Sym (RatFunc ℚ) (n+r+2)) (hf : IsNear RatFunc.X r F)
    (hg : IsNear RatFunc.X (n+r) G) :
    scalar RatFunc.X (mul (column (RatFunc ℚ) n) F) G =
      Polynomial.eval₂RingHom (Nat.castRingHom (RatFunc ℚ)) RatFunc.X (answer n r) := by
  rw [(gram_iff ..).mp hf, (gram_iff ..).mp hg, column_near]
  simp only [answer, lower, upper, rising, map_prod, map_add, map_mul, map_one, map_natCast,
    map_ofNat]
  simp

end StanleyJackNearPieri.Power
