import Conjectures.BalancedArrays.U24Rotate

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! Integrate the central pair after angular averaging. -/

open MeasureTheory Metric Set
variable {k a b : ℝ} {i : ℕ}

def volumeUnit (k : ℝ) := π*4/3/k^3

def central (n : ℕ) (u : ℝ) (v : Space) :=
  let C := cp (v 0) (v 1) (v 2)
  let Q := sine2 (v 0) (v 1) (v 2)
  let H := sp (v 0) (v 1) (v 2)
  score (tilt u) (sigma u) n (lift u C Q H) (lift u C Q (-H)) / 2

lemma continuous_central (n : ℕ) (u : ℝ) : Continuous (central n u) := by
  unfold central score project toll lift point modeQ cp sine2 len2 sp
  dsimp only
  fun_prop

lemma integrable_central (n : ℕ) (u r : ℝ) : IntegrableOn (central n u) (ball 0 r) :=
  ((continuous_central n u).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:Space) r)).mono_set ball_subset_closedBall

theorem volumeUnit_pos (hk : 0 < k) : 0 < volumeUnit k := by unfold volumeUnit; positivity

theorem ball_volume (hk : 0 < k) (ha : 0 ≤ a) :
    volume.real (ball (0:Space) (a/k)) = a^3 * volumeUnit k := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  unfold volumeUnit
  ring

lemma lower_affine (i : ℕ) :
    ∃ c : ℝ, ∀ t : ℝ, lower i (9/35*(1-t)) = lower i (9/35)+c*t := by
  refine ⟨lower i 0-lower i (9/35),fun t => ?_⟩
  unfold lower
  dsimp only
  split <;> ring

lemma radial_lower (h : Band n u) (hk : 0 < k) (hk' : k^2 = n*slope u) (hi : i < 920) :
    lower i (9/35) * (right i^3-left i^3) * volumeUnit k ≤
      (∫ v in ball 0 (right i/k), central n u v) - ∫ v in ball 0 (left i/k), central n u v := by
  let E := ball (0:Space) (right i/k) \ ball 0 (left i/k)
  obtain ⟨ha,hab,hb⟩ := radii hi
  have hsub : ball (0:Space) (left i/k) ⊆ ball 0 (right i/k) :=
    ball_subset_ball (div_le_div_of_nonneg_right hab hk.le)
  have he : MeasurableSet E := measurableSet_ball.diff measurableSet_ball
  have hf : volume E ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top)
  have hr : ∀ v w : Space, ‖v‖ = ‖w‖ → (v ∈ E ↔ w ∈ E) := by
    intro v w heq
    simp [E,Metric.mem_ball,heq]
  obtain ⟨hv,h₀⟩ := variation_int he hf hr
  obtain ⟨c,hc⟩ := lower_affine i
  have hvol : volume.real E = (right i^3-left i^3)*volumeUnit k := by
    unfold E
    rw [measureReal_sdiff hsub measurableSet_ball,
      ball_volume hk (ha.trans hab),ball_volume hk ha,sub_mul]
  have h₁ := integrableOn_const (C:=lower i (9/35)) hf
  have h₂ := hv.const_mul c
  have h₃ : IntegrableOn (fun v => lower i (9/35)+c*variation v) E := h₁.add h₂
  have h₄ := integrable_central n u (right i/k)
  have h₅ : IntegrableOn (central n u) E := h₄.mono_set sdiff_subset
  have H : (∫ v in E, lower i (9/35)+c*variation v) ≤ ∫ v in E, central n u v := by
    apply setIntegral_mono_on_ae h₃ h₅ he
    have hae : ∀ᵐ v : Space ∂volume, v ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae] with v h0 hv
    simp only [E,mem_sdiff,mem_ball,dist_zero_right,not_lt] at hv
    have hl := (le_div_iff₀ hk).mp hv.1.le
    have hu := (div_le_iff₀ hk).mp hv.2
    have hh := ball_score h (norm_nonneg v) (length_sq v)
      (r:=‖v‖*k) (by rw [mul_pow,hk'];ring) hi hu hl
    rw [angular v h0,hc] at hh
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rw [mul_comm];exact hh)
  rw [integral_add h₁ h₂,integral_const_mul,h₀,setIntegral_const,smul_eq_mul,hvol] at H
  rw [← setIntegral_sdiff measurableSet_ball h₄ hsub]
  change _ ≤ ∫ v in E, central n u v
  linarith only [H]

theorem central_gain (h : Band n u) (hk : 0 < k) (hk' : k^2 = n*slope u) :
    19/100 * volumeUnit k < ∫ v in ball 0 (46/10/k), central n u v := by
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right gain (volumeUnit_pos hk))
  have hs (m : ℕ) (hm : m ≤ 920) :
      (∑ i ∈ Finset.range m, lower i (9/35)*(right i^3-left i^3))*volumeUnit k ≤
        ∫ v in ball 0 (left m/k), central n u v := by
    induction m with
    | zero => simp [left]
    | succ m ih =>
      rw [Finset.sum_range_succ,add_mul,show left (m+1) = right m by simp [left,right]]
      linarith only [ih (by omega),radial_lower (i:=m) h hk hk' hm]
  simpa only [show left 920 = 46/10 by norm_num [left]] using hs 920 le_rfl

end
end BalancedArrays.U24.Shell
