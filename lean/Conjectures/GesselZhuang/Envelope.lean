import Conjectures.GesselZhuang.Barrier

/-!
# Large-sample envelope independent of n

Both sides of the lower-alphabet cutoff give a common relative
error bound. The variable in this bound is y = (m+1)v.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real

def gapCost (r : ℕ) :=
  let d := √(1-nextCos r^2)
  16*exp 4 + (1/d+2/d^2) * radiusLimit r

def gapDegree (r : ℕ) := (r+1)*(2*r+2)

def envelope (r : ℕ) (L : Bool) (y : ℝ) :=
  gapCost r * y^(gapDegree r + poleRank r L) * fade r y

private theorem cost_bounds (r : ℕ) :
    let d := √(1-nextCos r^2)
    1 ≤ gapCost r ∧ 16 * exp 4 ≤ gapCost r ∧
      (1/d+2/d^2)*radiusLimit r ≤ gapCost r := by
  intro d
  have hh : 16*exp 4 ≤ gapCost r := by
    apply le_add_of_nonneg_right
    unfold radiusLimit
    positivity
  exact ⟨le_trans (by linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 4)]) hh,
    hh, le_add_of_nonneg_left (by positivity)⟩

private theorem common_bound {m r s : ℕ} (hm : 1 ≤ m) (hr : 3 ≤ r) (hs : 0 < s)
    (hsr : s < r) (L : Bool) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hy : 2 ≤ (m+1:ℝ)*v) :
    let n := (m+1:ℝ)
    let y := n*v
    n^((r-s)/2+1) * |H m L s (v^r)| ≤
      gapCost r * y^gapDegree r * n^poleRank r L * (rho r v ^ order r L m * fade r y) := by
  intro n y
  let d := √(1-nextCos r^2)
  have hy' : 1 ≤ y := le_trans (by norm_num) hy
  have hn : 1 ≤ n := by unfold n; simp
  have hn' : 0 < n := by linarith
  have hy0 : 0 < y := by linarith
  obtain ⟨hW,hpow⟩ := power_window hm hr s L hv hv1
  obtain ⟨hC,hC1,hC2⟩ := cost_bounds r
  have hc : 0 ≤ gapCost r := zero_le_one.trans hC
  have hw : 0 ≤ rho r v ^ order r L m * fade r y := zero_le_one.trans hW
  by_cases hx : v^r ≤ (1/n)^s
  · apply (small_scaled hm L hs hsr hv.le hy' hx).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hW)
    have hdeg : r ≤ gapDegree r := by unfold gapDegree; nlinarith
    gcongr
  have hl : 1/n ≤ v := by rw [div_le_iff₀ hn', mul_comm]; exact hy'
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc hl (f := fun z : ℝ => z^s)
    (continuous_id.pow s).continuousOn
    (show v^r ∈ Set.Icc ((1/n)^s) (v^s) from
      ⟨(not_le.mp hx).le, pow_le_pow_of_le_one hv.le hv1 hsr.le⟩)
  have hq0 := (show 0 < 1/n by positivity).trans_le hq.1
  have hdeg : (s+1)*((r-s)/2+1+s/2) ≤ gapDegree r :=
    Nat.mul_le_mul (by omega) (by omega)
  apply (large_scaled m L hr hs hsr hq0 hq.2 hv1 he hq.1).trans
  apply (mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ y^((s+1)*((r-s)/2+1+s/2)) * (1/d+2/d^2) by positivity)).trans
  rw [← mul_assoc, mul_assoc (y^_), mul_comm (y^_)]
  apply mul_le_mul_of_nonneg_right _ hw
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn))
  exact mul_le_mul hC2 (pow_le_pow_right₀ hy' hdeg) (by positivity) hc

theorem lower_relative {m r s : ℕ} (hm : 1 ≤ m) (hr : 3 ≤ r) (hs : 0 < s)
    (hsr : s < r) (L : Bool) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hy : 2 ≤ (m+1:ℝ)*v) :
    (m+1:ℝ)^((r-s)/2) * |H m L s (v^r)| ≤
      envelope r L ((m+1:ℝ)*v) * ‖spike m L r (principal r v)‖ := by
  let n := (m+1:ℝ)
  let y := n*v
  have hn : 0 < n := by unfold n; positivity
  have hy0 : 0 < y := by unfold y; positivity
  have hc := zero_le_one.trans (cost_bounds r).1
  have hρ : 0 ≤ rho r v := norm_nonneg _
  have hf : 0 < fade r y := exp_pos _
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [← mul_assoc, ← pow_succ' n]
  apply (common_bound hm hr hs hsr L hv hv1 hy).trans
  have hh := mul_le_mul_of_nonneg_left (pair_scale hr m L hv hv1 hy)
    (show 0 ≤ gapCost r * y^gapDegree r by positivity)
  apply (mul_le_mul_of_nonneg_right hh
    (show 0 ≤ rho r v ^ order r L m * fade r y by positivity)).trans
  rw [spike_norm, show ‖principal r v‖ = v from norm_ray hv.le _, envelope, pow_add]
  apply le_of_eq
  unfold distPole rho y n
  ring

theorem fade_le_envelope (r : ℕ) (L : Bool) {y : ℝ} (hy : 1 ≤ y) :
    fade r y ≤ envelope r L y :=
  le_mul_of_one_le_left (exp_pos _).le
    (one_le_mul_of_one_le_of_one_le (cost_bounds r).1 (one_le_pow₀ hy))

theorem leading_relative {m r : ℕ} (hm : 1 ≤ m) (hr : 3 ≤ r)
    (L : Bool) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hy : 2 ≤ (m+1:ℝ)*v) :
    |r * H m L r (v^r) - 2 * (spike m L r (principal r v)).re| ≤
      r * (envelope r L ((m+1:ℝ)*v) * ‖spike m L r (principal r v)‖) := by
  have hρ : 0 ≤ rho r v := norm_nonneg _
  have hd := (radius_window hr hv hv1).1
  have hp := pref_pos r L hv hd
  have hu : exp (-rate r * v)^order r L m ≤ envelope r L ((m+1:ℝ)*v) := by
    apply le_trans _ (fade_le_envelope r L (by linarith))
    rw [← Real.exp_nat_mul, fade, exp_le_exp]
    have hn : (m:ℝ) ≤ order r L m := by unfold order; split <;> simp
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith only [mul_le_mul_of_nonneg_right (show (m+1:ℝ)/2 ≤ order r L m by linarith)
      (mul_nonneg (rate_pos hr).le hv.le)]
  apply (leading_filter_bound m L hr hv hv1).trans
  rw [mul_pow, ← mul_assoc (pref _ _ _ _), spike_norm, show ‖principal r v‖ = v from norm_ray hv.le _]
  change ((r:ℝ)-2) * (pref r L v (distPole r v) * rho r v ^ order r L m * _) ≤
    (r:ℝ) * (_ * (pref r L v (distPole r v) * rho r v ^ order r L m))
  rw [mul_comm (envelope _ _ _)]
  exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hu (by positivity))
    (by positivity) (by positivity)

end
end GesselZhuang.Joint
