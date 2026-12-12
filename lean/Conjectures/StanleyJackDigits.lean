import Conjectures.StanleyJackSmall

/-! Carry-free evaluation. A collection of monomials is represented by a
multiset of exponents. A coefficientwise subcollection can be certified
by a single bitwise test, with no inference from the order on ℕ. -/

namespace StanleyJackNearPieri.Packed
open Multiset
open scoped Classical
noncomputable section

variable {b : ℕ}

def total {R : Type*} [AddCommMonoid R] (f : ℕ → R) (s : Multiset ℕ) :=
  (s.map f).sum

def pack (b : ℕ) := total (fun i => b^i)

private theorem step (b : ℕ) (s : Multiset ℕ) :
    ∃ t : Multiset ℕ, t.card ≤ s.card ∧
      (∀ i, t.count i = s.count (i+1)) ∧ pack b s = s.count 0 + b*pack b t := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,by simp [pack,total]⟩
  | @cons a s ih =>
    obtain ⟨t,ht,he,hp⟩ := ih
    have hh (n : ℕ) (s : Multiset ℕ) : pack b (n ::ₘ s) = b^n + pack b s :=
      by simp [pack,total]
    cases a with
    | zero =>
      refine ⟨t,by simp; omega,fun i => by simp [he],?_⟩
      rw [hh,hp,count_cons_self,pow_zero]; ring
    | succ a =>
      refine ⟨a ::ₘ t,by simpa using ht,fun i => by simp [count_cons,he],?_⟩
      rw [hh,hp,hh,count_cons_of_ne (Nat.succ_ne_zero _).symm,pow_succ]; ring

theorem packed_digit (hb : 1 < b) (s : Multiset ℕ) (hs : s.card < b) (i : ℕ) :
    pack b s / b^i % b = s.count i := by
  induction i generalizing s with
  | zero =>
    obtain ⟨t,_,_,hp⟩ := step b s
    rw [pow_zero,Nat.div_one,hp,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ((count_le_card ..).trans_lt hs)]
  | succ i ih =>
    obtain ⟨t,ht,he,hp⟩ := step b s
    rw [pow_succ',← Nat.div_div_eq_div_mul,hp,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt ((count_le_card ..).trans_lt hs),zero_add,ih t (by omega),he]

theorem inject (hb : 1 < b) {s t : Multiset ℕ} (hs : s.card < b) (ht : t.card < b)
    (h : pack b s = pack b t) : s=t := by
  apply Multiset.ext.mpr
  intro i
  rw [← packed_digit hb _ hs,← packed_digit hb _ ht,h]

theorem digits_exist (hb : 1 < b) (n : ℕ) :
    ∃ s : Multiset ℕ, pack b s = n ∧ ∀ i, s.count i = n / b^i % b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · exact ⟨0,by simp [pack,total,hz]⟩
    obtain ⟨t,he,ht⟩ := ih _ (Nat.div_lt_self (by omega) hb)
    refine ⟨replicate (n%b) 0 + t.map Nat.succ,?_,?_⟩
    · have h : pack b (t.map Nat.succ) = b * pack b t := by
        simp only [pack,total,map_map,Function.comp_def,pow_succ',sum_map_mul_left]
      rw [show pack b (replicate (n%b) 0 + t.map Nat.succ) =
          n%b + pack b (t.map Nat.succ) by simp [pack,total],h,he,Nat.mod_add_div]
    · intro i
      clear he
      cases i with
      | zero => simp
      | succ i =>
        have hw : count (i+1) (map Nat.succ t) = count i t := by
          clear ht
          induction t using Multiset.induction_on with
          | empty => simp
          | cons a t ih => rw [map_cons,count_cons,count_cons,ih]; simp
        rw [count_add,hw,pow_succ',← Nat.div_div_eq_div_mul,ht]
        simp [count_replicate]

theorem take (k n : ℕ) (hk : 1 < 2^k) (s : Multiset ℕ) (hs : s.card < 2^k)
    (h : n &&& pack (2^k) s = n) :
    ∃ t ≤ s, pack (2^k) t = n := by
  obtain ⟨t,he,ht⟩ := digits_exist hk n
  refine ⟨t,le_iff_count.mpr fun i => ?_,he⟩
  rw [ht,← packed_digit hk _ hs,← Nat.pow_mul,← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_eq_div_pow]
  have hw : (n >>> (k*i)) &&& (pack (2^k) s >>> (k*i)) = n >>> (k*i) := by
    conv_rhs => rw [← h]
    apply Nat.eq_of_testBit_eq
    intro j
    simp [Nat.testBit_shiftRight]
  have hm := Nat.and_mod_two_pow (a := n >>> (k*i)) (b := pack (2^k) s >>> (k*i)) (n := k)
  rw [hw] at hm
  conv_lhs => rw [hm]
  exact Nat.and_le_right

end
end StanleyJackNearPieri.Packed
