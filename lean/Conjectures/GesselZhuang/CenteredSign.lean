import Conjectures.GesselZhuang.ZeroLimit
import Conjectures.GesselZhuang.Sign

/-!
# Signs at bounded scaled samples
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

theorem centered_limit {v : ℕ → ℝ} {y : ℝ} (hy : 0 < y)
    (ht : Tendsto (fun m : ℕ => (m+1:ℝ)*v m) atTop (𝓝 y)) {r : ℕ} (hr : 3 ≤ r) (L : Bool) :
    Tendsto (fun m => scale m (poleRank r L) * (H m L r (v m ^ r) - H m L r 0))
      atTop (𝓝 (waveFactor r L y * resonance r (poleRank r L) (2*y))) := by
  have hh := (H_limit hy ht (by omega : 0 < r) L).sub (H_zero_limit hr L hy)
  simp only [mul_add, add_sub_cancel_right, ← mul_sub] at hh
  exact hh

theorem combination_limit {v : ℕ → ℝ} {y : ℝ} (hy : 0 < y)
    (ht : Tendsto (fun m : ℕ => (m+1:ℝ)*v m) atTop (𝓝 y)) {r : ℕ} (hr : 3 ≤ r)
    (L : Bool) {C : ℝ} (hC : 0 ≤ C) (a : ℕ → ℕ → ℝ)
    (ha : ∀ᶠ m : ℕ in atTop, ∀ s ∈ Ico 1 r, |a m s| ≤ C * (m+1:ℝ)^((r-s)/2)) :
    Tendsto (fun m => scale m (poleRank r L) *
      (combination m r L (a m) (v m) - combination m r L (a m) 0))
      atTop (𝓝 (waveFactor r L y * resonance r (poleRank r L) (2*y))) := by
  let D := fun m : ℕ => combination m r L (a m) (v m) - combination m r L (a m) 0
  let T := fun m : ℕ => H m L r (v m ^ r) - H m L r 0
  let p := poleRank r L
  have he : Tendsto (fun m => scale m p * (D m - T m)) atTop (𝓝 0) := by
    have hu := ((ht.pow r).mul
      (size_top.const_div_atTop (r*C*(8*exp 4))))
    rw [mul_zero] at hu
    apply squeeze_zero_norm' _ hu
    have hd := (ht.pow r).eventually (Iio_mem_nhds (lt_add_one (y^r)))
    filter_upwards [hd, ha, eventually_ge_atTop 1, ht.eventually (Ioi_mem_nhds hy),
      size_top.eventually (eventually_ge_atTop (y^r+1))] with m hm ha' hm' hv hn
    have hv' : 0 < v m := pos_of_mul_pos_right hv (by positivity)
    have h := centered_remainder hr hm' L hC (a m) ha' hv'.le (le_trans (le_of_lt hm) hn)
    change (m+1:ℝ)^2 * |D m - T m| ≤ r*C*(8*exp 4*(m+1:ℝ)^p*((m+1:ℝ)*v m)^r) at h
    rw [Real.norm_eq_abs, abs_mul, scale, abs_of_pos (by positivity : 0 < (m+1:ℝ)/(m+1:ℝ)^p)]
    field_simp
    linarith only [h]
  have hh := (centered_limit hy ht hr L).add he
  rw [add_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall (fun m => by change scale m p*T m + _ = scale m p*D m; ring)

theorem signed_limit {r j : ℕ} (hr : 3 ≤ r) (L : Bool) (hj : 2 ≤ j) {y : ℝ} (hy : 0 < y)
    (hs : 2*y * sin (π/r) + (π/r) - poleRank r L*(π/r) = j*π) :
    0 < (-1:ℝ)^j * (waveFactor r L y * resonance r (poleRank r L) (2*y)) := by
  rw [mul_left_comm]
  exact mul_pos (waveFactor_pos hy _ _)
    (resonance_sign hr (by unfold poleRank; split <;> simp) hj (by positivity) hs)

/-- Uniform positive margin in units of n^(p-1) along any bounded scaled
sample sequence with the indicated limit; no coefficient limits required. -/
theorem combination_margin {r j : ℕ} (hr : 3 ≤ r) (L : Bool) (hj : 2 ≤ j)
    {v : ℕ → ℝ} {y : ℝ} (hy : 0 < y)
    (ht : Tendsto (fun m : ℕ => (m+1:ℝ)*v m) atTop (𝓝 y))
    (hs : 2*y * sin (π/r) + (π/r) - poleRank r L*(π/r) = j*π)
    {C : ℝ} (hC : 0 ≤ C) (a : ℕ → ℕ → ℝ)
    (ha : ∀ᶠ m : ℕ in atTop, ∀ s ∈ Ico 1 r, |a m s| ≤ C * (m+1:ℝ)^((r-s)/2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ε < (-1:ℝ)^j * (scale m (poleRank r L) *
      (combination m r L (a m) (v m) - combination m r L (a m) 0)) := by
  obtain ⟨ε,hε,he⟩ := exists_between (signed_limit hr L hj hy hs)
  exact ⟨ε,hε,((combination_limit hy ht hr L hC a ha).const_mul ((-1:ℝ)^j)).eventually
    (Ioi_mem_nhds he)⟩

end
end GesselZhuang.Joint
