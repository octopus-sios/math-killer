import Conjectures.GesselZhuang.Phase
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Spaced factorials in the small-index regime

When M = jr + p - 1 ≤ r²/4, the sample x = Mθ / sin θ lies in
[M,M+1]. On the arithmetic progression through M with step r, the
absolute exponential-series terms decrease geometrically on both
sides of M, strongly enough to dominate both tails together.
-/

namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

def eTerm (x : ℝ) (k : ℕ) := x^k / (k.factorial : ℝ)

theorem eTerm_pos {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < eTerm x k :=
  div_pos (pow_pos hx _) (Nat.cast_pos.mpr (Nat.factorial_pos _))

private theorem total_decay {r M : ℕ} (hr : 8 ≤ r) (hM : 4*M ≤ r^2) :
    exp (-(∑ i ∈ range r, (i:ℝ)) / (M+r)) ≤ 8/25 := by
  have hr' : (8:ℝ) ≤ r := by exact_mod_cast hr
  have hM' : (4:ℝ)*M ≤ (r:ℝ)^2 := by exact_mod_cast hM
  have hs : (∑ i ∈ range r, (i:ℝ)) * 2 = r * (r-1:ℝ) := by
    have hh := congrArg (Nat.cast (R := ℝ)) (sum_range_id_mul_two r)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)] at hh
    simpa using hh
  have he : (7:ℝ)/6 ≤ (∑ i ∈ range r, (i:ℝ)) / (M+r) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [neg_div, exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  have he' : (25:ℝ)/8 ≤ exp (7/6) := by
    rw [show (7:ℝ)/6 = 1+1/6 by norm_num, exp_add]
    nlinarith [exp_one_gt_d9, add_one_le_exp (1/6)]
  linarith [he'.trans (exp_le_exp.mpr he)]

private theorem block_decay {r M : ℕ} (hr : 8 ≤ r) (hM : 4*M ≤ r^2)
    (f : ℕ → ℝ) (hf : ∀ i < r, 0 ≤ f i)
    (hside : (∀ i < r, f i ≤ 1 - i/(M+r:ℝ)) ∨
      (∀ i < r, f i ≤ 1 - ((r:ℝ)-1-i)/(M+r:ℝ))) :
    ∏ i ∈ range r, f i ≤ 8/25 := by
  apply le_trans _ (total_decay hr hM)
  rcases hside with h | h
  · rw [← sum_neg_distrib, div_eq_mul_inv, Finset.sum_mul, Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun i hi => hf i (mem_range.mp hi))
    intro i hi
    rw [← div_eq_mul_inv]
    apply (h i (mem_range.mp hi)).trans
    rw [neg_div, sub_eq_add_neg, add_comm]
    exact add_one_le_exp _
  · have hs : (∑ i ∈ range r, ((r:ℝ)-1-i)) = ∑ i ∈ range r, (i:ℝ) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      have hh := congrArg (Nat.cast (R := ℝ)) (sum_range_id_mul_two r)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)] at hh
      push_cast at hh
      linarith
    rw [← hs, ← sum_neg_distrib, div_eq_mul_inv, Finset.sum_mul, Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun i hi => hf i (mem_range.mp hi))
    intro i hi
    rw [← div_eq_mul_inv]
    apply (h i (mem_range.mp hi)).trans
    rw [neg_div, sub_eq_add_neg, add_comm]
    exact add_one_le_exp _

private theorem block_eq {x : ℝ} (hx : 0 < x) (k r : ℕ) :
    eTerm x (k+r) / eTerm x k = ∏ i ∈ range r, x / ((k:ℝ)+1+i) := by
  rw [prod_div_distrib, prod_const, card_range]
  have hp := congrArg (Nat.cast (R := ℝ)) (Nat.factorial_mul_ascFactorial k r)
  rw [Nat.ascFactorial_eq_prod_range] at hp
  push_cast at hp
  unfold eTerm
  rw [← hp, pow_add]
  have h := (Nat.cast_pos (α := ℝ)).mpr (Nat.factorial_pos k)
  field_simp

theorem right_decay {x : ℝ} {M k r : ℕ} (hr : 8 ≤ r) (hM : 4*M ≤ r^2)
    (hx : 0 < x) (hxM : x ≤ M+1) (hk : M ≤ k) :
    eTerm x (k+r) ≤ 8/25 * eTerm x k := by
  have hk' : (M:ℝ) ≤ k := by exact_mod_cast hk
  rw [← div_le_iff₀ (eTerm_pos hx _), block_eq hx]
  apply block_decay hr hM _ (fun i _ => by positivity) (Or.inl ?_)
  intro i hi
  have hi' : (i:ℝ)+1 ≤ r := by exact_mod_cast hi
  have hu : (i:ℝ)/(M+r:ℝ) ≤ i/(M+1+i:ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
  apply le_trans (b := ((M:ℝ)+1)/(M+1+i))
  · gcongr
  rw [show ((M:ℝ)+1)/(M+1+i) = 1 - i/(M+1+i:ℝ) by field_simp; ring]
  linarith

theorem left_decay {x : ℝ} {M k r : ℕ} (hr : 8 ≤ r) (hM : 4*M ≤ r^2)
    (hx : 0 < x) (hxM : (M:ℝ) ≤ x) (hk : k+r ≤ M) :
    eTerm x k ≤ 8/25 * eTerm x (k+r) := by
  have hk' : (k:ℝ)+r ≤ M := by exact_mod_cast hk
  have hM' : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rw [← div_le_iff₀ (eTerm_pos hx _), ← inv_div, block_eq hx, ← prod_inv_distrib]
  apply block_decay hr hM _ (fun i _ => by positivity) (Or.inr ?_)
  intro i hi
  have hi' : (i:ℝ)+1 ≤ r := by exact_mod_cast hi
  have hu : ((r:ℝ)-1-i)/(M+r:ℝ) ≤ ((r:ℝ)-1-i)/M :=
    div_le_div_of_nonneg_left (by linarith) hM' (by simp)
  rw [inv_div]
  apply le_trans (b := ((k:ℝ)+1+i)/M)
  · gcongr
  rw [le_sub_comm]
  apply hu.trans
  rw [le_sub_comm, le_sub_iff_add_le, ← add_div, div_le_iff₀ hM']
  linarith

theorem sample_close {M r : ℕ} (hr : 8 ≤ r) (hM : 4*M ≤ r^2)
    {x : ℝ} (hs : x * sin (π/r) = M * (π/r)) :
    x ≤ M+1 := by
  have hr' : (8:ℝ) ≤ r := by exact_mod_cast hr
  have hM' : (4:ℝ)*M ≤ (r:ℝ)^2 := by exact_mod_cast hM
  have hθ : 0 < π/r := by positivity
  have ht : π/r < π := by rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have hu : (M+1:ℝ) * (π/r)^2 ≤ 6 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left
      (show π^2 ≤ 10 by nlinarith [pi_lt_d2, pi_pos]) (show (0:ℝ) ≤ M+1 by positivity)]
  apply (mul_le_mul_iff_left₀ (sin_pos_of_pos_of_lt_pi hθ ht)).mp
  rw [hs]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sin_ge_sub_cube hθ.le) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hu hθ.le]

end
end GesselZhuang.Joint
