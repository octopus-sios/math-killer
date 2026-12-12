import Conjectures.StanleyJackCycleSwap
import Conjectures.StanleyJackProduct

/-! The normalized cycle coordinates used in the exchange calculation
are honest power coefficients: multiplying by the elementary cycle
index recovers both the α-scalar product and elementary multiplication. -/

namespace StanleyJackNearPieri.Power

open Finset
variable {R : Type*} [Field R] [CharZero R]

def encode (n : ℕ) (g : Cycles → R) : Sym R n :=
  fun p => elem R n p * g p.parts

theorem scalar_encode (a : R) (n : ℕ) (f g : Cycles → R) :
    scalar a (encode n f) (encode n g) = avg a n (fun s => f s * g s) := by
  refine sum_congr rfl fun p _ => ?_
  unfold encode
  rw [← elem_square]
  ring

omit [CharZero R] in
private theorem elem_sign (a : R) (n : ℕ) (p : Nat.Partition n) :
    elem R n p * signEval a p = massAt a p := by
  have he : (-1:R)^(n+p.parts.card) * (-1:R)^(n+p.parts.card) = 1 := by rw [← mul_pow]; simp
  unfold elem signEval massAt
  rw [div_mul_eq_mul_div, ← mul_assoc, he, one_mul]

def probe (a : R) (n : ℕ) (h : Cycles → R) : Sym R n :=
  fun p => signEval a p * h p.parts

omit [CharZero R] in
theorem encode_test (a : R) (n : ℕ) (g h : Cycles → R) :
    test (encode n g) (probe a n h) = avg a n (fun s => g s * h s) := by
  refine sum_congr rfl fun p _ => ?_
  unfold encode probe
  rw [mul_mul_mul_comm, elem_sign]

private theorem cut_pair (a : R) (i n : ℕ) (g h : Cycles → R) :
    avg a (i+n) (fun s => cut i g s * h s) =
      avg a i (fun u => avg a n (fun v => g v * h (u+v))) := by
  let F (u v : Cycles) := g v * h (u+v)
  calc
    _ = avg a (i+n) (part i F) := by
      refine avg_congr _ _ fun p => ?_
      unfold cut part
      rw [mul_comm, ← splits_mul]
      refine splits_congr _ fun u v he => ?_
      by_cases hg : u.sum=i <;> simp [select,F,hg,he,mul_comm]
    _ = _ := by rw [mass_split a (i+n) i (by omega), Nat.add_sub_cancel_left]

theorem encode_cut (i n : ℕ) (g : Cycles → R) :
    encode (i+n) (cut i g) = mul (elem R i) (encode n g) := by
  have hh (h : Cycles → R) :
      test (encode (i+n) (cut i g)) (probe 1 (i+n) h) =
        test (mul (elem R i) (encode n g)) (probe 1 (i+n) h) := by
    rw [encode_test, cut_pair, test_mul]
    unfold avg
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    unfold probe encode
    rw [sign_join, ← elem_sign, ← elem_sign]
    unfold join
    ring
  funext p
  let h (s : Cycles) : R := if s = p.parts then 1 else 0
  have val (G : Sym R (i+n)) : test G (probe 1 (i+n) h) = G p * signEval 1 p := by
    unfold test
    rw [sum_eq_single p]
    · simp [probe,h]
    · intro q _ hq
      have hne : q.parts ≠ p.parts := fun he => hq (Nat.Partition.ext he)
      simp [probe,h,hne]
    · simp
  have hn : signEval (1:R) p ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ one_ne_zero)
  exact mul_right_cancel₀ hn ((val _).symm.trans ((hh h).trans (val _)))

end StanleyJackNearPieri.Power
