import Conjectures.BalancedArrays.U24Cost

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! The annular tail is summed geometrically, without improper
integrals. Each majorant is integrated against actual 3-ball volume. -/
open MeasureTheory Metric Set
variable {k : ℝ}

def radiusN (m : ℕ) : ℝ := 46/10*(21/20)^m

lemma radius_step (m : ℕ) : radiusN (m+1) = radiusN m*(21/20) := by
  unfold radiusN; rw [pow_succ];ring

lemma radius_lb (m : ℕ) : 46/10 ≤ radiusN m := by
  unfold radiusN
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 21/20) (n:=m)]

lemma majorant (m : ℕ) :
    exp (-(37/100*(radiusN m)^2)) * (radiusN m)^3 ≤ 4/100*(55/100)^m := by
  induction m with
  | zero =>
    have he : exp (-(37/100*(46/10)^2)) ≤ 4/10000 := exp_small (by norm_num)
      (by norm_num) (by norm_num [tay])
    simp only [radiusN,pow_zero,mul_one]
    linarith only [he]
  | succ m ih =>
    have h := radius_lb m
    have he : exp (-(37/100*(radiusN m)^2*((21/20)^2-1))) ≤ 46/100 := by
      apply le_trans _ (exp_small (t:=8/10) (by norm_num) (by norm_num) (by norm_num [tay]))
      rw [exp_le_exp]; nlinarith
    rw [radius_step,mul_pow,mul_pow,show -(37/100*(radiusN m^2*(21/20)^2)) =
      -(37/100*radiusN m^2)+(-(37/100*radiusN m^2*((21/20)^2-1))) by ring,exp_add,pow_succ _ m]
    have hr : 0 < radiusN m := by linarith
    linarith only [mul_le_mul ih he (exp_pos _).le (by positivity),
      pow_nonneg (by norm_num : (0:ℝ) ≤ 55/100) m]

lemma increment {f : Space → ℝ} (hf : Integrable f) (hk : 0 < k)
    (hl : ∀ v, 46/10/k ≤ ‖v‖ → -(5/2)*exp (-(37/100*(‖v‖*k)^2)) ≤ f v) (m : ℕ) :
    -(4/100)*(55/100)^m*(1-55/100)*volumeUnit k ≤
      (∫ v in ball 0 (radiusN (m+1)/k), f v) - ∫ v in ball 0 (radiusN m/k), f v := by
  have hr := radius_lb m
  have hr0 : 0 < radiusN m := by linarith
  have hr' : radiusN m ≤ radiusN (m+1) := by rw [radius_step]; linarith
  have hsub : ball (0:Space) (radiusN m/k) ⊆ ball 0 (radiusN (m+1)/k) :=
    ball_subset_ball (div_le_div_of_nonneg_right hr' hk.le)
  let E := ball (0:Space) (radiusN (m+1)/k) \ ball 0 (radiusN m/k)
  have he : MeasurableSet E := measurableSet_ball.diff measurableSet_ball
  have hfin : volume E ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top)
  let c := -(5/2)*exp (-(37/100*radiusN m^2))
  have hl' : (∫ _v in E, c) ≤ ∫ v in E, f v := by
    apply setIntegral_mono_on (integrableOn_const hfin) hf.integrableOn he
    intro v hv
    simp only [E,mem_sdiff,mem_ball,dist_zero_right,not_lt] at hv
    apply le_trans _ (hl v ((div_le_div_of_nonneg_right hr hk.le).trans hv.2))
    unfold c
    apply mul_le_mul_of_nonpos_left _ (by norm_num)
    rw [exp_le_exp]
    linarith only [pow_le_pow_left₀ hr0.le ((div_le_iff₀ hk).mp hv.2) 2]
  rw [← setIntegral_sdiff measurableSet_ball hf.integrableOn hsub]
  apply le_trans _ hl'
  rw [setIntegral_const,smul_eq_mul]
  unfold E c
  rw [measureReal_sdiff hsub measurableSet_ball,ball_volume hk (hr0.le.trans hr'),
    ball_volume hk hr0.le,radius_step]
  have hv := volumeUnit_pos hk
  linarith only [mul_le_mul_of_nonneg_right (majorant m) hv.le,
    mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 55/100) m) hv.le]

lemma net_gain (h : Band n u) (hk : 0 < k) (hk' : k^2 = n*slope u)
    {f : Space → ℝ} (hf : Integrable f) (hc : ∀ v, π ≤ ‖v‖ → f v = 0)
    (hin : ∀ v, ‖v‖ < 46/10/k → central n u v ≤ f v)
    (hl : ∀ v, 46/10/k ≤ ‖v‖ → -(5/2)*exp (-(37/100*(‖v‖*k)^2)) ≤ f v) :
    15/100*volumeUnit k < ∫ v, f v := by
  have H (m : ℕ) : (15/100+4/100*(55/100)^m)*volumeUnit k < ∫ v in ball 0 (radiusN m/k), f v := by
    induction m with
    | zero =>
      simp only [radiusN,pow_zero,mul_one,show (15/100+4/100:ℝ)=19/100 by norm_num]
      apply lt_of_lt_of_le (central_gain h hk hk')
      exact setIntegral_mono_on (integrable_central _ _ _) hf.integrableOn measurableSet_ball
        fun v hv => hin v (by simpa [Metric.mem_ball] using hv)
    | succ m ih =>
      rw [pow_succ]
      linarith only [ih,increment hf hk hl m]
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (π*k) (by norm_num : (1:ℝ) < 21/20)
  have hh : π ≤ radiusN m/k := by
    rw [le_div_iff₀ hk,radiusN]
    linarith [show 0 < π*k by positivity]
  have he : (∫ v in ball 0 (radiusN m/k), f v) = ∫ v, f v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    exact hc v (hh.trans (by simpa [Metric.mem_ball] using hv))
  rw [← he]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by
    linarith [show (0:ℝ) ≤ 4/100*(55/100)^m by positivity]) (volumeUnit_pos hk).le) (H m)

end
end BalancedArrays.U24.Shell
