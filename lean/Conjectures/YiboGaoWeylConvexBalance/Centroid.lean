import Conjectures.YiboGaoWeylConvexBalance.Slice

namespace YiboGaoWeylConvexBalance.Caps

/-! Centroid bound for cap distributions. Pick the splitting
level s = D m / n using the intercept of the supporting line for
the nth root of the cap volume. -/

open Real Set intervalIntegral

variable {n : ℕ} {p μ : ℝ} (P : Slice n p μ)

lemma left_area {s D : ℝ} (ds : 0 ≤ s) (d : 1 ≤ D) (l : -D ≤ P.l)
    (b : ∀ t, P.l ≤ t → P.F t ≤ p * ((t+D)/D)^n) :
    ((n : ℝ)+1) * (∫ t in P.l..s, P.F t) ≤
      (s+D) * (p * ((s+D)/D)^n) := by
  have pos : 0 < D := by linarith
  have nn := P.at_zero
  have z : 0 ≤ p / D^n := by positivity
  have h : (∫ t in P.l..s, P.F t) ≤ ∫ t in P.l..s, (p/D^n) * (t+D)^n := by
    have co : Continuous (fun t : ℝ => (p/D^n) * (t+D)^n) := by fun_prop
    apply integral_mono_on (by linarith [P.left] : P.l ≤ s) (P.cont.intervalIntegrable _ _)
      (co.intervalIntegrable _ _)
    intro t ht
    apply (b t ht.1).trans
    rw [div_pow]; apply le_of_eq; ring
  have eq : (∫ t in P.l..s, (t+D)^n) =
      ((s+D)^(n+1) - (P.l+D)^(n+1)) / ((n:ℝ)+1) := by
    rw [integral_comp_add_right (fun x : ℝ => x^n) D,integral_pow]
  rw [integral_const_mul,eq] at h
  have loss : 0 ≤ (p/D^n) * (P.l+D)^(n+1) :=
    mul_nonneg z (pow_nonneg (by linarith) _)
  have t := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ n+1 by positivity)
  rw [← mul_div_assoc (p/D^n), mul_div_cancel₀ _ (by positivity)] at t
  rw [div_pow]
  rw [pow_succ (s+D),mul_sub] at t
  exact t.trans ((sub_le_self _ loss).trans (le_of_eq (by ring)))

lemma right_area {s U : ℝ} (ds : 0 ≤ s) (le : P.F s ≤ U) (low : U ≤ 1) :
    (1-s) * (1-U) ≤ ((n : ℝ)+1) * ∫ t in s..max s 1, (1-P.F t) := by
  rcases lt_or_ge s 1 with h|h
  swap
  · rw [max_eq_left h,integral_same,mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [max_eq_right h.le]
  have pos : 0 < 1-s := by linarith
  have c : Continuous (fun t => (1-U)/(1-s)^n * (1-t)^n) := by fun_prop
  have g : Continuous (fun t => 1 - P.F t) := continuous_const.sub P.cont
  have u : (∫ t in s..1, (1-U)/(1-s)^n * (1-t)^n) ≤ ∫ t in s..1, (1-P.F t) := by
    apply integral_mono_on h.le (c.intervalIntegrable _ _) (g.intervalIntegrable _ _)
    intro t ht
    apply le_trans _ (P.dilation s t ds ht.1 ht.2 h)
    rw [div_pow,div_mul_eq_mul_div,← mul_div_assoc (1-P.F s)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (sub_nonneg.mpr ht.2) _))
      (by positivity)
  have eq : (∫ t in s..1, (1-t)^n) = (1-s)^(n+1) / ((n:ℝ)+1) := by
    rw [integral_comp_sub_left (fun x : ℝ => x^n) 1,integral_pow]
    simp
  rw [integral_const_mul,eq] at u
  apply le_trans _ (mul_le_mul_of_nonneg_left u (by positivity))
  apply le_of_eq
  rw [pow_succ]
  field_simp

include P in
theorem cap_bound (n0 : 0 < n) {m : ℝ} (hm : 1 ≤ m)
    (small : ((n:ℝ)+1) * μ ≤ m) : 1 / (2 * exp m) ≤ p := by
  by_contra! h
  have ne : (0 : ℝ) < n := by exact_mod_cast n0
  have gt := Real.add_one_le_exp m
  have hp := P.at_zero
  have pe : p * (2 * exp m) < 1 := (lt_div_iff₀ (by positivity)).mp h
  have pl : p < 1 := by nlinarith
  obtain ⟨D,d,l,b⟩ := P.support pl
  have pos : 0 < D := by linarith
  have mp : 0 < m := by linarith
  let s := m*D/n
  have ds : 0 ≤ s := by unfold s; positivity
  let U := p * ((s+D)/D)^n
  have u : U < 1/2 := by
    have ratio : (s+D)/D = m/n + 1 := by unfold s; field_simp
    have k : ((s+D)/D)^n ≤ exp m := by
      have z := pow_le_pow_left₀ (show 0 ≤ m/n+1 by positivity)
        (Real.add_one_le_exp (m/n)) n
      rw [← exp_nat_mul,mul_div_cancel₀ m ne.ne'] at z
      rwa [ratio]
    unfold U
    linarith [mul_le_mul_of_nonneg_left k hp]
  have left := left_area P ds d l b
  have right := right_area P ds (show P.F s ≤ U from b _ (by linarith [P.left])) (by linarith)
  have integral := mul_le_mul_of_nonneg_left (P.piece s ds)
    (show (0:ℝ) ≤ n+1 by positivity)
  have h1 : (n : ℝ)*s = m*D := by unfold s; field_simp
  have h2 := mul_lt_mul_of_pos_left u (show 0 < 1+D by linarith)
  have h3 := mul_nonneg (sub_nonneg.mpr d) (show 0 ≤ m-1/2 by linarith)
  change _ ≤ (s+D) * U at left
  linarith

end YiboGaoWeylConvexBalance.Caps
