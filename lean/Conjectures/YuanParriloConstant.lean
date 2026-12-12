import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset Filter Topology Real
open scoped Nat
noncomputable section
namespace YuanParriloPermanentSphere

def loss (i : ℕ) := log (1 + (2:ℝ)^i) / 2^(i+1)

def yuanConstant := exp (1 - ∑' i, loss i)

private def budget (i : ℕ) :=
  ((i:ℝ)+1) * log 2 / 2^i + (2/3) / ((2:ℝ)^i)^2

lemma loss_nonneg (i : ℕ) : 0 ≤ loss i :=
  div_nonneg (log_nonneg (by simp)) (by positivity)

private lemma budget_nonneg (i : ℕ) : 0 ≤ budget i := by
  have h : 0 ≤ log 2 := log_nonneg (by norm_num)
  unfold budget; positivity

private lemma budget_step (i : ℕ) : loss i + budget (i+1) ≤ budget i := by
  have h := log_le_sub_one_of_pos (show 0 < (1 + (2:ℝ)^i)/2^i by positivity)
  rw [log_div (by positivity) (by positivity), log_pow] at h
  have hu : log (1+(2:ℝ)^i) ≤ i * log 2 + 1/2^i := by
    linarith [show (1+(2:ℝ)^i)/2^i = 1/2^i + 1 by field_simp]
  unfold budget loss
  apply le_trans (add_le_add_left (div_le_div_of_nonneg_right hu (by positivity)) _)
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  apply le_of_eq
  field_simp
  ring

private lemma tail (i n : ℕ) :
    (∑ j ∈ range n, loss (i+j)) + budget (i+n) ≤ budget i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← Nat.add_assoc]
    linarith [budget_step (i+n)]

theorem loss_summable : Summable loss := by
  apply summable_of_sum_range_le loss_nonneg (c := budget 0)
  intro n
  have h := tail 0 n
  simp only [zero_add] at h
  exact (le_add_of_nonneg_right (budget_nonneg n)).trans h

private lemma loss_bound :
    8 * (∑' i, loss i) ≤ 8 * log 2 + log 45 + 1/12 := by
  have hl : (∑' i, loss (i+3)) ≤ budget 3 := by
    apply le_of_tendsto ((summable_nat_add_iff 3).mpr loss_summable).hasSum.tendsto_sum_nat
    exact Eventually.of_forall fun n => by
      simpa only [Nat.add_comm 3] using
        (le_trans (le_add_of_nonneg_right (budget_nonneg (3+n))) (tail 3 n))
  rw [← loss_summable.sum_add_tsum_nat_add 3]
  rw [show (45:ℝ) = 3^2*5 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
  unfold budget at hl
  norm_num [Finset.sum_range_succ,loss] at *
  linarith

theorem yuanConstant_gt : (5:ℝ)/6 < yuanConstant := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 95/96) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hq : (2685 : ℝ)/1000 < exp (95/96) := by linarith
  have hu : (5/6:ℝ)^8 < exp (8*(95/96) - 8*log 2 - log 45) := by
    rw [exp_sub, exp_sub, show (8 : ℝ) = (8:ℕ) by norm_num,
      exp_nat_mul, exp_nat_mul, exp_log (by norm_num : (0:ℝ)<2),
      exp_log (by norm_num : (0:ℝ)<45)]
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2685/1000) hq.le 8
    norm_num at he ⊢
    linarith
  have hc : (5/6:ℝ)^8 < yuanConstant^8 := by
    rw [yuanConstant, ← exp_nat_mul]
    refine hu.trans_le (exp_le_exp.mpr ?_)
    push_cast
    linarith [loss_bound]
  exact lt_of_not_ge fun hn => hc.not_ge (pow_le_pow_left₀ (exp_pos _).le hn 8)

end YuanParriloPermanentSphere
