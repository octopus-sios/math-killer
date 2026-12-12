import Conjectures.GesselZhuang.CenteredSign
import Conjectures.GesselZhuang.GeneralPhase

/-!
# Uniform bounded-sample sign theorem

The grid depends on the size. It is not assumed to be unique or to
lie away from zero. On each bounded window only finitely many
phase indices are possible.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

private theorem fixed_sign {r j : ℕ} (hr : 3 ≤ r) (hj : 2 ≤ j) (L : Bool) (Y : ℝ)
    {C : ℝ} (hC : 0 ≤ C) (a : ℕ → ℕ → ℝ)
    (ha : ∀ᶠ m : ℕ in atTop, ∀ s ∈ Ico 1 r, |a m s| ≤ C * (m+1:ℝ)^((r-s)/2)) :
    ∀ᶠ m : ℕ in atTop, ∀ v : ℝ, 0 < v → (m+1:ℝ)*v ≤ Y →
      fullPhase m L r v = j*π →
      0 < (-1:ℝ)^j * (combination m r L (a m) v - combination m r L (a m) 0) := by
  classical
  let y := node r L j
  have hy : 0 < y := node_pos hr hj L
  let bad (m : ℕ) (v : ℝ) := 0 < v ∧ (m+1:ℝ)*v ≤ Y ∧ fullPhase m L r v = j*π ∧
    (-1:ℝ)^j * (combination m r L (a m) v - combination m r L (a m) 0) ≤ 0
  let v (m : ℕ) := if h : ∃ t, bad m t then h.choose else y/(m+1:ℝ)
  have pick (m : ℕ) : 0 < v m ∧ (m+1:ℝ)*v m ≤ max Y y ∧
      (fullPhase m L r (v m) = j*π ∨ (m+1:ℝ)*v m = y) := by
    unfold v
    split
    · rename_i h
      have hh := h.choose_spec
      exact ⟨hh.1, hh.2.1.trans (le_max_left ..), Or.inl hh.2.2.1⟩
    rw [mul_div_cancel₀ _ (by positivity)]
    exact ⟨by positivity, le_max_right .., Or.inr rfl⟩
  have hv : Tendsto v atTop (𝓝[>] 0) := by
    rw [nhdsWithin, tendsto_inf, tendsto_principal]
    refine ⟨?_, Eventually.of_forall (fun m => (pick m).1)⟩
    exact squeeze_zero (fun m => (pick m).1.le)
      (fun m => (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (pick m).2.1))
      (size_top.const_div_atTop (max Y y))
  have ht := node_limit (j := j) hr L hv (Eventually.of_forall fun m => (pick m).2.2)
  obtain ⟨ε,hε,he⟩ := combination_margin hr L hj hy ht (node_eq hr L j) hC a ha
  filter_upwards [he] with m hm
  intro u hu hb hs
  by_contra! h
  have hex : ∃ t, bad m t := ⟨u,hu,hb,hs,h⟩
  have hh : bad m (v m) := by unfold v; rw [dite_eq_left hex]; exact hex.choose_spec
  rw [mul_left_comm] at hm
  have hp : 0 < scale m (poleRank r L) := by unfold scale; positivity
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le hh.2.2.2)) (hε.trans hm)

private theorem bounded_indices (r : ℕ) (L : Bool) (Y : ℝ) :
    ∃ J : ℕ, ∀ᶠ m : ℕ in atTop, ∀ v : ℝ, 0 < v → (m+1:ℝ)*v ≤ Y →
      ∀ j : ℕ, fullPhase m L r v = j*π → j < J := by
  let B := Y*3 + 1 + offset r L
  obtain ⟨J,hJ⟩ := exists_nat_gt (B/π)
  have ha := (angle_slope_limit r).eventually (Iio_mem_nhds
    (by linarith [sin_le_one (π/r)] : 2*sin (π/r) < 3))
  have ha' : ∀ᶠ v in 𝓝 (0:ℝ), 0 < v → mainAngle r v / v < 3 :=
    mem_inf_principal.mp ha
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp ha'
  have hc := (phaseError_limit r L).eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨η,hη,he⟩ := Metric.eventually_nhds_iff.mp hc
  refine ⟨J, ?_⟩
  filter_upwards [(size_top.const_div_atTop Y).eventually
    (Iio_mem_nhds (lt_min hδ hη))] with m hm
  intro v hv hb j hs
  have hl : v < min δ η := lt_of_le_of_lt
    ((le_div_iff₀ (by positivity : 0 < (m+1:ℝ))).mpr (by rw [mul_comm]; exact hb)) hm
  have ha' : mainAngle r v / v < 3 :=
    hd (by rw [Real.dist_eq, sub_zero, abs_of_pos hv]; exact (lt_min_iff.mp hl).1) hv
  have hc' : phaseError r L v < 1 :=
    he (by rw [Real.dist_eq, sub_zero, abs_of_pos hv]; exact (lt_min_iff.mp hl).2)
  have h : (j:ℝ)*π ≤ B := by
    unfold B
    rw [← hs, fullPhase]
    linarith [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hv).mp ha').le
      (by positivity : 0 ≤ (m+1:ℝ))]
  exact_mod_cast ((le_div_iff₀ pi_pos).mpr h).trans_lt hJ

theorem bounded_sign {r : ℕ} (hr : 3 ≤ r) (L : Bool) (Y : ℝ)
    {C : ℝ} (hC : 0 ≤ C) (a : ℕ → ℕ → ℝ)
    (ha : ∀ᶠ m : ℕ in atTop, ∀ s ∈ Ico 1 r, |a m s| ≤ C * (m+1:ℝ)^((r-s)/2)) :
    ∀ᶠ m : ℕ in atTop, ∀ v : ℝ, 0 < v → (m+1:ℝ)*v ≤ Y →
      ∀ j : ℕ, 2 ≤ j → fullPhase m L r v = j*π →
      0 < (-1:ℝ)^j * (combination m r L (a m) v - combination m r L (a m) 0) := by
  obtain ⟨J,hJ⟩ := bounded_indices r L Y
  have hh : ∀ᶠ m : ℕ in atTop, ∀ j ∈ Ico 2 J, ∀ v : ℝ, 0 < v → (m+1:ℝ)*v ≤ Y →
      fullPhase m L r v = j*π →
      0 < (-1:ℝ)^j * (combination m r L (a m) v - combination m r L (a m) 0) :=
    (eventually_all_finset _).mpr fun j hj => fixed_sign hr (mem_Ico.mp hj).1 L Y hC a ha
  filter_upwards [hJ, hh] with m hm he
  intro v hv hb j hj hs
  exact he j (mem_Ico.mpr ⟨hj,hm v hv hb j hs⟩) v hv hb hs

end
end GesselZhuang.Joint
