import Conjectures.StanleyJackDigits

/-! A signed digit check for a single packed difference. Use total mass
only to bound each input digit; the mask itself need not have small mass. -/

namespace StanleyJackNearPieri.Exchange.Twin
open Three (Good natPoly interaction)
noncomputable section

open Multiset Packed

/-- Each slot omits its high bit. -/
def stencil (k n : ℕ) := ((1 <<< ((k+1)*n))-1) / ((1 <<< (k+1))-1) * ((1 <<< k)-1)

private theorem geo (b n : ℕ) (hb : 1 < b) :
    (b^n-1)/(b-1) = ∑ i ∈ Finset.range n, b^i := by
  have he : b^n-1 = (b-1)*(∑ i ∈ Finset.range n, b^i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,mul_add,← ih,Nat.sub_mul,one_mul,pow_succ']
      have hp : 0 < b^n := by positivity
      have hl := Nat.mul_le_mul_right (b^n) hb.le
      omega
  rw [he,Nat.mul_div_cancel_left _ (by omega : 0 < b-1)]

private theorem highDigit (k n i : ℕ) (hi : i < n) :
    (stencil k n >>> ((k+1)*i)) % (2^(k+1)) = 2^k-1 := by
  let b := 2^(k+1)
  have hb : 1 < b := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
  have hk : 2^k < b := by
    unfold b; rw [pow_succ]
    have : 0 < (2:ℕ)^k := by positivity
    omega
  have hk' : 2^k-1 < b := by omega
  have he : stencil k n = (∑ i ∈ Finset.range n, b^i)*(2^k-1) := by
    simp only [stencil,Nat.shiftLeft_eq,one_mul,pow_mul,b,geo _ n hb]
  rw [he, Nat.shiftRight_eq_div_pow,pow_mul]
  change ((∑ i ∈ Finset.range n, b^i)*(2^k-1)) / b^i % b = _
  clear he
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_zero,Nat.div_one,Finset.sum_range_succ',pow_zero,
        show (∑ i ∈ Finset.range n,b^(i+1)) = b*(∑ i ∈ Finset.range n,b^i)
          by simp only [pow_succ',Finset.mul_sum],
        add_comm,add_mul,one_mul,mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk']
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Finset.sum_range_succ',pow_zero,
        show (∑ i ∈ Finset.range n,b^(i+1)) = b*(∑ i ∈ Finset.range n,b^i)
          by simp only [pow_succ',Finset.mul_sum],
        add_comm,add_mul,one_mul,mul_assoc,pow_succ' _ (i),
        ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hk',zero_add]
      exact ih n (by omega)

/-- Count comparison even if the difference has many digits. -/
theorem subcounts {k n t : ℕ} (p q : Multiset ℕ)
    (hp : p.card < 2^k) (hq : q.card < 2^k)
    (hi : ∀ i ∈ q, i < n)
    (he : pack (2^(k+1)) p = pack (2^(k+1)) q + t)
    (mask : t &&& stencil k n = t) : q ≤ p := by
  let b := 2^(k+1)
  have hb : 1 < b := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
  have hk : 2^k < b := by
    unfold b; rw [pow_succ]
    have : 0 < (2:ℕ)^k := by positivity
    omega
  apply Multiset.le_iff_count.mpr
  intro i
  by_cases hm : i ∈ q
  · have hc : t / b^i % b < 2^k := by
      have hw : (t >>> ((k+1)*i)) &&& (stencil k n >>> ((k+1)*i)) =
          t >>> ((k+1)*i) := by
        conv_rhs => rw [← mask]
        apply Nat.eq_of_testBit_eq
        intro j
        simp [Nat.testBit_shiftRight]
      have hv := Nat.and_mod_two_pow (a := t >>> ((k+1)*i))
        (b := stencil k n >>> ((k+1)*i)) (n := k+1)
      rw [hw,highDigit k n i (hi i hm)] at hv
      unfold b
      rw [← pow_mul,← Nat.shiftRight_eq_div_pow]
      conv_lhs => rw [hv]
      have : 0 < (2:ℕ)^k := by positivity
      exact lt_of_le_of_lt Nat.and_le_right (by omega)
    rw [← packed_digit hb q (hq.trans hk),← packed_digit hb p (hp.trans hk),he]
    have hq' := packed_digit hb q (hq.trans hk) i
    have := count_le_card i q
    suffices ∀ x d : ℕ, 0 < d → x/d%b < 2^k → t/d%b < 2^k →
        x/d%b ≤ (x+t)/d%b from this _ _ (by positivity) (by omega) hc
    intro x d hd hx ht
    have heq : (x+t)/d = x/d+t/d+(x%d+t%d)/d := by
      have hh : x+t = (x%d+t%d)+d*(x/d+t/d) := by
        rw [mul_add]; have := Nat.mod_add_div x d; have := Nat.mod_add_div t d; omega
      conv_lhs => rw [hh,Nat.add_mul_div_left _ _ hd,add_comm]
    have hl : (x%d+t%d)/d < 2 :=
      (Nat.div_lt_iff_lt_mul hd).mpr (by have := Nat.mod_lt x hd; have := Nat.mod_lt t hd; omega)
    have hb' : b = 2^k*2 := pow_succ ..
    rw [heq,Nat.add_mod,Nat.add_mod (x/d),Nat.mod_eq_of_lt (by omega : (x/d%b+t/d%b) < b),
      Nat.mod_eq_of_lt (by omega : (x%d+t%d)/d < b),Nat.mod_eq_of_lt (by omega : x/d%b+t/d%b+(x%d+t%d)/d < b)]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · simp [count_eq_zero.mpr hm]

end
end StanleyJackNearPieri.Exchange.Twin
