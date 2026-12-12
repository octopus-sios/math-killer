import Conjectures.YuanParriloConstant

/-! Passing from the finite dyadic recurrence to the exact exponential constant.
A telescoping bound for log-factorials suffices; no convergence theorem
for Gaussian moments is assumed. -/
open Finset Filter Topology Real
open scoped Nat
noncomputable section
namespace YuanParriloPermanentSphere

private lemma log_factorial_upper (m : ℕ) :
    log (m ! : ℝ) ≤ ((m:ℝ)+1) * log (m+1) - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    push_cast
    let x := (m:ℝ)+1
    have hx : 0 < x := by unfold x; positivity
    have h := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
    rw [log_div hx.ne' (by positivity)] at h
    have hh := (le_div_iff₀ (show 0 < x+1 by positivity)).mp
      (show log x - log (x+1) + 1 ≤ x/(x+1) by linarith)
    unfold x at hh
    linarith

private def err (d n : ℕ) (x : ℝ) :=
  ((d:ℝ)+1) * log x + (((d:ℝ)+1)*log n + 1 + ((d:ℝ)+1)^2)

private lemma factorial_upper (d n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    log ((n*k+d)! : ℝ) ≤ (n:ℝ)*k*(log k + log n - 1) + err d n k := by
  refine (log_factorial_upper _).trans ?_
  push_cast
  let t := (n:ℝ)*k
  let u := (d:ℝ)+1
  have ht : 1 ≤ t := by unfold t; exact_mod_cast (show 1 ≤ n*k from Nat.mul_pos hn hk)
  have ht' : 0 < t := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hh := log_le_sub_one_of_pos (show 0 < (t+u)/t by positivity)
  rw [log_div (by positivity) ht'.ne'] at hh
  have he : log (t+u) ≤ log t + u/t := by
    rw [add_div, div_self ht'.ne'] at hh
    linarith
  have he' : (t+u) * log (t+u) ≤ (t+u) * log t + u + u^2 := by
    calc
      _ ≤ (t+u) * (log t + u/t) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = (t+u) * log t + u + u^2/t := by field_simp; ring
      _ ≤ _ := add_le_add_right (div_le_self (sq_nonneg _) ht) _
  change (t + (d:ℝ) + 1) * log (t + d + 1) - (t+d) ≤ _
  rw [add_assoc t]
  have hel : log t = log n + log k := log_mul (by positivity) (by positivity)
  rw [hel] at he'
  unfold u t at he'
  unfold err t
  linarith

private lemma err_limit (d n : ℕ) :
    Tendsto (fun m : ℕ => err d n (2^m) / 2^m) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => (2:ℝ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  let c := ((d:ℝ)+1)*log n + 1 + ((d:ℝ)+1)^2
  have hl := ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h).const_mul ((d:ℝ)+1)).add
    (tendsto_const_nhds (x := c) |>.div_atTop h)
  simpa [Function.comp_def, err, c, add_div, mul_div_assoc] using hl

private lemma dyadic {a : ℕ → ℝ} {n : ℕ} (h₁ : 0 < a 1)
    (hd : ∀ k, ((2:ℝ)^(n*k) * a k)^2 ≤ ((k+1:ℕ) : ℝ)^n * a (2*k)) (m : ℕ) :
    0 < a (2^m) ∧ (2:ℝ)^m *
      (log (a 1) + n * log (2^m) - n * ∑ i ∈ range m, loss i) ≤ log (a (2^m)) := by
  induction m with
  | zero => simp [h₁]
  | succ m ih =>
    let k : ℕ := 2^m
    have hk : 0 < k := by unfold k; positivity
    have hak : 0 < a k := ih.1
    have h := hd k
    have hp : 0 < ((2:ℝ)^(n*k) * a k)^2 := by positivity
    have hp' : 0 < a (2*k) := pos_of_mul_pos_right (hp.trans_le h) (by positivity)
    rw [pow_succ' (2:ℕ)]
    refine ⟨hp', ?_⟩
    have l := Real.log_le_log hp h
    rw [log_pow, log_mul (by positivity) hak.ne', log_pow, log_mul (by positivity) hp'.ne',
      log_pow] at l
    push_cast at l
    have e : (2:ℝ)^m = (k:ℝ) := by simp [k]
    rw [sum_range_succ, loss, pow_succ' (2:ℝ), e, log_mul (by norm_num) (by positivity),
      add_comm (1:ℝ) (k:ℝ)]
    have hi := ih.2
    rw [e] at hi
    have ec : 2 * (k:ℝ) * (log ((k:ℝ)+1) / (2*k)) = log ((k:ℝ)+1) :=
      mul_div_cancel₀ _ (by positivity)
    linarith [congrArg (fun r : ℝ => (n:ℝ)*r) ec]

/-- The constant loss under doubling, for real moments in the Gaussian
normalization. A fixed additive shift of the factorial does not matter. -/
theorem dyadic_bound (d n : ℕ) (hn : 0 < n) (a : ℕ → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (ha : 0 ≤ a 1)
    (hd : ∀ k, ((2:ℝ)^(n*k) * a k)^2 ≤ ((k+1:ℕ) : ℝ)^n * a (2*k))
    (hu : ∀ k : ℕ, ((n:ℝ)^n)^k * a k ≤ ((n*k+d)! : ℝ) * r^k) :
    yuanConstant ^ n * a 1 ≤ r := by
  rcases ha.eq_or_lt with he|ha
  · rw [← he, mul_zero]; exact hr
  have hr' : 0 < r := by
    refine hr.lt_of_ne fun hz => ?_
    have h := hu 1
    rw [← hz, zero_pow one_ne_zero, mul_zero] at h
    exact (not_lt_of_ge h) (by positivity)
  have he (m : ℕ) :
      log (yuanConstant ^ n * a 1) ≤ log r + err d n (2^m) / 2^m := by
    let k : ℕ := 2^m
    have hk : 0 < k := by unfold k; positivity
    have e : (2:ℝ)^m = (k:ℝ) := by simp [k]
    obtain ⟨hp,hl⟩ := dyadic ha hd m
    change 0 < a k at hp
    rw [e] at hl ⊢
    have hl' : (k : ℝ) *
        (log (a 1) + n * log k - n * ∑' i, loss i) ≤ log (a k) := by
      exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
        (mul_le_mul_of_nonneg_left
          (loss_summable.sum_le_tsum (range m) (fun i _ => loss_nonneg i))
          (Nat.cast_nonneg n)) _) (Nat.cast_nonneg k)) hl
    have hlog := Real.log_le_log (by positivity) (hu k)
    rw [log_mul (by positivity) hp.ne', log_pow, log_pow,
      log_mul (by positivity) (by positivity), log_pow] at hlog
    rw [yuanConstant, log_mul (by positivity) ha.ne', log_pow, log_exp, ← sub_le_iff_le_add',
      le_div_iff₀ (by positivity)]
    linarith [factorial_upper d n k hn hk]
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_const_nhds.add (err_limit d n)) (Eventually.of_forall he)
  rw [add_zero] at h
  exact (Real.log_le_log_iff (by unfold yuanConstant; positivity) hr').mp h

end YuanParriloPermanentSphere
