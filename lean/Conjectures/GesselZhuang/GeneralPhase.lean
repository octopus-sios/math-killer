import Conjectures.GesselZhuang.Large

/-!
# Unreduced phase at an arbitrary alphabet size

Separate nφ from the correction, which is small when v is small.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

open Set

def offset (r : ℕ) (L : Bool) := π/r - poleRank r L * (π/r)

def mainAngle (r : ℕ) := angle (cos (π/r)) (sin (π/r))

def phaseError (r : ℕ) (L : Bool) (v : ℝ) :=
  let δ := arm (cos (π/r)) (sin (π/r)) v
  if (!decide (r%2 = 0)) && L then δ else 2*δ-mainAngle r v

def fullPhase (m : ℕ) (L : Bool) (r : ℕ) (v : ℝ) :=
  (m+1:ℝ)*mainAngle r v + phaseError r L v + offset r L

theorem principal_sin {r : ℕ} (hr : 3 ≤ r) : 0 < sin (π/r) := by
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [show (3:ℝ) ≤ r by exact_mod_cast hr, pi_pos]

theorem offset_lt {r : ℕ} (hr : 3 ≤ r) (L : Bool) : offset r L < 2*π := by
  have hh : π/r < π := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [show (3:ℝ) ≤ r by exact_mod_cast hr, pi_pos]
  unfold offset
  linarith [show 0 ≤ (poleRank r L:ℝ)*(π/r) by positivity, pi_pos]

private theorem arm_zero_deriv (c s : ℝ) : HasDerivAt (arm c s) s 0 := by
  have hu := (((hasDerivAt_id' (0:ℝ)).const_mul s).div
    ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id' (0:ℝ)).const_mul c))
    (by norm_num)).arctan
  change HasDerivAt (fun v => arctan (s*v/(1-c*v))) s (0:ℝ)
  simpa using hu

theorem main_zero_deriv (r : ℕ) : HasDerivAt (mainAngle r) (2*sin (π/r)) 0 := by
  rw [two_mul]
  exact (arm_zero_deriv _ _).add (arm_zero_deriv _ _)

theorem angle_slope_limit (r : ℕ) :
    Tendsto (fun v => mainAngle r v / v) (𝓝[>] (0:ℝ)) (𝓝 (2*sin (π/r))) := by
  have hh := (hasDerivAt_iff_tendsto_slope.mp (main_zero_deriv r)).mono_left
    (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ by intro x hx; exact (ne_of_gt hx)))
  have hz : mainAngle r 0 = 0 := by simp [mainAngle, angle, arm]
  apply hh.congr'
  exact Eventually.of_forall (fun v => by rw [slope_def_field, hz, sub_zero, sub_zero])

theorem phaseError_limit (r : ℕ) (L : Bool) :
    Tendsto (phaseError r L) (𝓝 (0:ℝ)) (𝓝 0) := by
  have h : ContinuousAt (phaseError r L) 0 := by
    unfold phaseError
    dsimp only
    split
    · exact (arm_zero_deriv _ _).continuousAt
    exact (continuousAt_const.mul (arm_zero_deriv _ _).continuousAt).sub
      (main_zero_deriv r).continuousAt
  have hz : phaseError r L 0 = 0 := by simp [phaseError, mainAngle, angle, arm]
  simpa only [hz] using h.tendsto

def node (r : ℕ) (L : Bool) (j : ℕ) := (j*π-offset r L)/(2*sin (π/r))

theorem node_pos {r j : ℕ} (hr : 3 ≤ r) (hj : 2 ≤ j) (L : Bool) : 0 < node r L j := by
  apply div_pos _ (mul_pos (by norm_num) (principal_sin hr))
  rw [sub_pos]
  exact (offset_lt hr L).trans_le (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hj) pi_pos.le)

theorem node_eq {r : ℕ} (hr : 3 ≤ r) (L : Bool) (j : ℕ) :
    2*node r L j * sin (π/r) + (π/r) - poleRank r L*(π/r) = j*π := by
  have ht := principal_sin hr
  unfold node offset
  field_simp
  ring

/-- At fixed phase index the limiting scaled radius is forced. -/
theorem node_limit {r j : ℕ} (hr : 3 ≤ r) (L : Bool)
    {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝[>] 0))
    (hs : ∀ᶠ m : ℕ in atTop, fullPhase m L r (v m) = j*π ∨
      (m+1:ℝ)*v m = node r L j) :
    Tendsto (fun m : ℕ => (m+1:ℝ)*v m) atTop (𝓝 (node r L j)) := by
  have ha := (angle_slope_limit r).comp hv
  have hc := (phaseError_limit r L).comp (hv.mono_right nhdsWithin_le_nhds)
  have ht : 0 < 2*sin (π/r) := mul_pos (by norm_num) (principal_sin hr)
  have he := ((hc.const_sub (j*π-offset r L)).div ha ht.ne')
  rw [sub_zero] at he
  refine tendsto_def.mpr ?_
  intro S hS
  have hh : node r L j ∈ S := mem_of_mem_nhds hS
  filter_upwards [hs, he.eventually hS, hv.eventually self_mem_nhdsWithin,
    ha.eventually (Ioi_mem_nhds ht)] with m h hm hv' ha'
  change (m+1:ℝ)*v m ∈ S
  rcases h with h | h
  · have eq : ((j:ℝ)*π-offset r L-phaseError r L (v m))/(mainAngle r (v m)/v m) =
        (m+1:ℝ)*v m := by
      have hy : 0 < v m := hv'
      rw [div_eq_iff (ne_of_gt (show 0 < mainAngle r (v m)/v m from ha')),
        mul_assoc, mul_div_cancel₀ _ hy.ne']
      unfold fullPhase at h
      linarith
    rw [← eq]
    exact hm
  rw [h]
  exact hh

end
end GesselZhuang.Joint
