import Conjectures.BalancedArrays.U24Radial

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! A positive integrated margin on the sector. The weight may
give half mass to the points of the cube with zero mode. -/

open MeasureTheory
variable {k : ℝ} {w : Space → ℝ}

structure Cut (w : Space → ℝ) : Prop where
  range : ∀ v, 0 ≤ w v ∧ w v ≤ 1
  support : ∀ v, w v ≠ 0 → InSector v
  core : ∀ v, ‖v‖^2 < 146/100 → w v = 1
  finite : Integrable w
  size : (∫ v, w v) ≤ π^3/2

lemma InSector.short {v : Space} (hv : InSector v) : ‖v‖ < π := by
  obtain ⟨ha,hb,hc,_⟩ := hv
  have he {t : ℝ} (h : |t| ≤ π/2) : t^2 ≤ (π/2)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) h 2
  have h : ‖v‖^2 < π^2 := by
    rw [length_sq,len2]
    linarith only [he ha,he hb,he hc,sq_pos_of_pos pi_pos]
  nlinarith [pi_pos]

lemma continuous_other (n : ℕ) (u : ℝ) : Continuous (other n u) := by
  unfold other score project toll lift point modeQ cp sine2 len2 sp
  dsimp only
  fun_prop

theorem Cut.int {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hw : Cut w)
    {f : Space → F} (hf : Continuous f) : Integrable (fun v => w v • f v) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Space) π).exists_bound_of_continuousOn hf.continuousOn
  apply Integrable.mono' (hw.finite.norm.mul_const M)
    (hw.finite.aestronglyMeasurable.smul hf.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro v
  change ‖w v • f v‖ ≤ ‖w v‖ * M
  rw [norm_smul]
  by_cases hv : w v = 0
  · simp [hv]
  exact mul_le_mul_of_nonneg_left (hM v (by
    simpa [Metric.mem_closedBall] using (hw.support v hv).short.le)) (norm_nonneg _)

theorem positive (h : Band n u) (hw : Cut w) :
    0 < ∫ v, w v*(central n u v+other n u v) := by
  let k := √(n*slope u)
  have hn := h.height
  have hn' : 0 < n := by omega
  have hp := slope_pos h.pos
  have hk : 0 < k := by unfold k; positivity
  have hk' : k^2 = n*slope u := sq_sqrt (by positivity)
  have h₀ : 29/2 ≤ k^2 := by rw [hk']; exact h.bounds.1
  have hc : ∀ v, w v ≠ 0 → InSector v := hw.support
  let b := 36/1000/k^3
  let f (v : Space) := w v*(central n u v+other n u v)+w v*b
  have h₁ : Integrable (fun v => w v*(central n u v+other n u v)) :=
    hw.int ((continuous_central n u).add (continuous_other n u))
  have h₂ := hw.finite.mul_const b
  have hf : Integrable f := h₁.add h₂
  have hz (v : Space) (hv : π ≤ ‖v‖) : f v = 0 := by
    have hu : w v = 0 := by by_contra he; exact (hc v he).short.not_ge hv
    simp [f,hu]
  have hi (v : Space) (hv : ‖v‖ < 46/10/k) : central n u v ≤ f v := by
    have hx : ‖v‖^2 < 146/100 := by
      have hh := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hk.le) ((lt_div_iff₀ hk).mp hv).le 2
      linarith only [hh,mul_le_mul_of_nonneg_left h₀ (sq_nonneg ‖v‖)]
    have he := hw.core v hx
    have hh := other_cost h hk hk' (hc v (by rw [he]; norm_num))
    rw [neg_div] at hh
    unfold f b
    rw [he]
    ring_nf at hh ⊢
    linarith only [hh,show 0 ≤ (k⁻¹)^3 by positivity]
  have hl (v : Space) (_hv : 46/10/k ≤ ‖v‖) :
      -(5/2)*exp (-(37/100*(‖v‖*k)^2)) ≤ f v := by
    by_cases he : w v = 0
    · unfold f; rw [he,zero_mul,zero_mul,zero_add]; exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (exp_pos _).le
    have ha := other_cost h hk hk' (hc v he)
    have hb := central_cost h hk hk' (hc v he)
    rw [neg_div] at ha hb
    have he' : -(5/2)*exp (-(37/100*(‖v‖*k)^2)) ≤ central n u v+other n u v+b := by
      unfold b
      ring_nf at ha hb ⊢
      linarith only [ha,hb]
    have hr := hw.range v
    unfold f
    rw [← mul_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left he' hr.1)
    linarith only [mul_le_mul_of_nonneg_right hr.2 (exp_pos (-(37/100*(‖v‖*k)^2))).le]
  have H := net_gain h hk hk' hf hz hi hl
  unfold f at H
  rw [integral_add h₁ h₂,integral_mul_const] at H
  have he : π^3/2*b ≤ 15/100*volumeUnit k := by
    unfold b volumeUnit
    field_simp
    nlinarith [pi_lt_d2,pi_pos,pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 3]
  linarith only [H,he,mul_le_mul_of_nonneg_right hw.size (show 0 ≤ b by unfold b; positivity)]

end
end BalancedArrays.U24.Shell
