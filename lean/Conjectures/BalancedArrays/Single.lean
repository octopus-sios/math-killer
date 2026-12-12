import Conjectures.BalancedArrays.Binomial

/-! Exact factorial formula for cap one, proved by exposing one bit in
any column with positive demand. -/
namespace BalancedArrays.Single
noncomputable section
open Finset Orient
open scoped Classical
variable {d n k : ℕ}

theorem unique_hit (s : Row d) (i : Fin d) (hs : weight s ≤ 1) (hi : s i = true) :
    bits s = e i := by
  ext j
  by_cases hj : j = i
  · simp [hj,bits,bit,hi,e]
  have h : bits s i + bits s j ≤ weight s := by
    have H := sum_le_sum_of_subset_of_nonneg (f:=bits s) (subset_univ ({i,j} : Finset _))
      (fun a _ _ => (bit_bounds _).1)
    rw [sum_pair (Ne.symm hj)] at H
    exact H
  cases h' : s j
  · simp [bits,bit,hj,h',e]
  simp [bits,bit,h',hi] at h
  omega

theorem expose (n : ℕ) (v : Fin d → ℤ) (i : Fin d) :
    v i * C (n+1) 1 v = (n+1:ℤ)*C n 1 (v-e i) := by
  rw [← mark_hit,mark_remove]
  let s : Row d := fun j => decide (j = i)
  have he : bits s = e i := by ext; simp [s,bits,bit,e]
  have hw : weight s = 1 := by simp [weight,he,e]
  rw [sum_eq_single s]
  · simp [hw,he,e]
  · intro t _ ht
    split
    · rename_i h
      by_cases h' : t i = true
      · have hb := unique_hit t i (by simpa using h) h'
        apply (ht _).elim
        ext j
        have hh := congrFun (hb.trans he.symm) j
        cases h₁ : t j <;> cases h₂ : s j <;> simp [bits,bit,h₁,h₂] at hh ⊢
      simp [bits,bit,h']
    rfl
  simp

theorem expose_all (k : ℕ) (S : Finset (Fin d)) (n : ℕ) :
    (k+1)^S.card * C (n+S.card) 1 (fun i => (k:ℤ)+if i ∈ S then 1 else 0) =
      (n+S.card).descFactorial S.card * a n d 1 k := by
  induction S using Finset.induction_on with
  | empty => simp [a]
  | @insert i S hi ih =>
    let v := fun j => (k:ℤ)+if j ∈ insert i S then 1 else 0
    have he : v - e i = fun j => (k:ℤ)+if j ∈ S then 1 else 0 := by
      ext j
      by_cases hj : j = i <;> simp [v,hj,e,hi]
    have H := expose (n+S.card) v i
    rw [he,show v i = k+1 by simp [v]] at H
    have H' : (k+1) * C (n+S.card+1) 1 v = (n+S.card+1) * C (n+S.card) 1
        (fun j => (k:ℤ)+if j ∈ S then 1 else 0) := by exact_mod_cast H
    rw [card_insert_of_notMem hi, ← Nat.add_assoc, Nat.succ_descFactorial_succ,pow_succ,
      mul_assoc,H',mul_left_comm,ih,mul_assoc]

theorem formula (d n k : ℕ) :
    k.factorial^d * a n d 1 k = n.descFactorial (d*k) := by
  induction k generalizing n with
  | zero => simp [a_zero]
  | succ k ih =>
    by_cases hn : d*(k+1) ≤ n
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le
        (show d ≤ n by nlinarith)
      rw [add_comm d m]
      have h := expose_all k (univ : Finset (Fin d)) m
      simp only [card_univ,Fintype.card_fin, mem_univ, ite_true] at h
      have hh : (k+1)^d * a (m+d) d 1 (k+1) = (m+d).descFactorial d * a m d 1 k := by
        simpa [a] using h
      rw [Nat.factorial_succ,mul_pow, mul_comm ((k+1)^d),mul_assoc,hh,mul_left_comm,
        ih,Nat.mul_succ, Nat.add_comm (d*k) d]
      have hc : d + d*k ≤ m+d := by nlinarith
      apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (m+d-(d+d*k)))
      rw [Nat.factorial_mul_descFactorial hc,mul_left_comm,
        show m+d-(d+d*k) = m-d*k by omega,
        Nat.factorial_mul_descFactorial (show d*k ≤ m by omega),mul_comm]
      simpa using Nat.factorial_mul_descFactorial (show d ≤ m+d by omega)
    have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
    have hz : a n d 1 (k+1) = 0 := Nat.eq_zero_of_not_pos fun h => hn (by
      have := (Nat.le_div_iff_mul_le hd).mp ((a_pos hd hd n _).mp h)
      simpa [mul_comm] using this)
    simp [hz,Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hn)]

end
end BalancedArrays.Single
