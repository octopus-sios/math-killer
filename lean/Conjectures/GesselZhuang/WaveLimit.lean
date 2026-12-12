import Conjectures.GesselZhuang.Large
import Conjectures.GesselZhuang.Resonance
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Limit of the leading kernel at bounded scaled radii

Scale by n/n^p where p=b+1. The same normalization handles both
columns, including the inverse peak column (p=0).
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

def scale (m p : ℕ) : ℝ := (m+1:ℝ)/(m+1:ℝ)^p

def unitFactor (r : ℕ) (L : Bool) : ℝ :=
  if (!decide (r%2 = 0)) && L then 1 else 2

def waveFactor (r : ℕ) (L : Bool) (y : ℝ) :=
  y/y^(poleRank r L) * unitFactor r L

theorem waveFactor_pos {y : ℝ} (hy : 0 < y) (r : ℕ) (L : Bool) :
    0 < waveFactor r L y := by unfold waveFactor unitFactor; split <;> positivity

theorem size_top : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (fun m : ℕ => (le_add_of_nonneg_right zero_le_one : (m:ℝ) ≤ m+1))
    tendsto_natCast_atTop_atTop

theorem small_radius {v : ℕ → ℝ} {y : ℝ}
    (hy : Tendsto (fun m : ℕ => (m+1:ℝ)*v m) atTop (𝓝 y)) :
    Tendsto v atTop (𝓝 0) := by
  have hh := hy.mul (size_top.const_div_atTop 1)
  rw [mul_zero] at hh
  exact hh.congr' (Eventually.of_forall (fun m => by change ((m+1:ℝ)*v m)*(1/(m+1:ℝ)) = v m; field_simp))

private theorem cayley_limit {v : ℕ → ℝ} {y : ℝ}
    (hy : Tendsto (fun m : ℕ => (m+1:ℝ)*v m) atTop (𝓝 y)) (u : ℂ) :
    Tendsto (fun m => cayley (v m*u)^m) atTop (𝓝 (Complex.exp (↑(2*y)*u))) := by
  have hv := small_radius hy
  have hu : Tendsto (fun m : ℕ => (m:ℂ)*((v m:ℂ)*u)) atTop (𝓝 ((y:ℂ)*u)) := by
    have hh := ((hy.sub hv).ofReal.mul_const u)
    rw [sub_zero] at hh
    exact hh.congr' (Eventually.of_forall (fun m => by dsimp; push_cast; ring))
  have hp := Complex.tendsto_one_add_pow_exp_of_tendsto hu
  have hn := Complex.tendsto_one_add_pow_exp_of_tendsto (g := fun m => -((v m:ℂ)*u))
    (t := -((y:ℂ)*u)) (by simpa only [mul_neg] using hu.neg)
  have he := hp.div hn (Complex.exp_ne_zero _)
  rw [← Complex.exp_sub, show (y:ℂ)*u - -(y*u) = ↑(2*y)*u by push_cast; ring] at he
  apply he.congr'
  exact Eventually.of_forall (fun m => by simp [cayley, sub_eq_add_neg, div_pow])

private def remFactor (r : ℕ) (L : Bool) (w : ℂ) : ℂ :=
  if (!decide (r%2 = 0)) && L then cayley w / (1-w) else 2/(1-w)^2

private theorem scale_spike (m r : ℕ) (L : Bool) {z : ℝ} (hz : 0 < z)
    {u : ℂ} (hu : u ≠ 0) :
    (scale m (poleRank r L) : ℂ) * spike m L r (z*u) =
      (↑(((m+1:ℝ)*z)/((m+1:ℝ)*z)^poleRank r L) : ℂ) *
        (u/u^poleRank r L) * cayley (z*u)^m * remFactor r L (z*u) := by
  have hn : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
  have h : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  unfold scale spike remFactor term poleRank
  cases L
  · simp
    ring
  by_cases he : r%2 = 0
  · simp [he, show (r+1)/2 = r/2 by omega, mul_pow]
    ring
  simp [he, show (r+1)/2 = r/2+1 by omega, pow_succ, mul_pow]
  field_simp

private theorem scaled_ray_limit {v : ℕ → ℝ} {y : ℝ} (hy : 0 < y)
    (ht : Tendsto (fun m : ℕ => (m+1:ℝ)*v m) atTop (𝓝 y)) (r : ℕ) (L : Bool)
    {u : ℂ} (hu : u ≠ 0) :
    Tendsto (fun m => scale m (poleRank r L) * (spike m L r (v m*u)).re)
      atTop (𝓝 (waveFactor r L y * (wave (poleRank r L) (2*y) u).re)) := by
  let p := poleRank r L
  have hw : Tendsto (fun m : ℕ => (v m:ℂ)*u) atTop (𝓝 ((0:ℝ)*u)) :=
    (small_radius ht).ofReal.mul_const u
  rw [Complex.ofReal_zero, zero_mul] at hw
  have ha : ContinuousAt (remFactor r L) 0 := by
    unfold remFactor cayley
    split <;> fun_prop (disch := norm_num)
  have hrem : Tendsto (fun m : ℕ => remFactor r L ((v m:ℂ)*u))
      atTop (𝓝 (remFactor r L 0)) := ha.tendsto.comp hw
  have hh := ((((ht.div (ht.pow p) (pow_ne_zero _ hy.ne')).ofReal.mul_const (u/u^p)).mul
    (cayley_limit ht u)).mul hrem)
  have he : remFactor r L 0 = (unitFactor r L : ℂ) := by
    unfold unitFactor remFactor
    split <;> simp [cayley]
  rw [he, show ((↑(y/y^p) : ℂ)*(u/u^p)*Complex.exp (↑(2*y)*u))*↑(unitFactor r L) =
    ↑(waveFactor r L y) * wave p (2*y) u by
      unfold waveFactor wave p; push_cast; ring] at hh
  have ht' := (Complex.continuous_re.tendsto _).comp hh
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [ht.eventually (Ioi_mem_nhds hy)] with m hm
  have hz : 0 < v m := pos_of_mul_pos_right hm (by positivity)
  have h := congrArg Complex.re (scale_spike m r L hz hu)
  simpa only [p, Function.comp_apply, Pi.div_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using h.symm

theorem H_limit {v : ℕ → ℝ} {y : ℝ} (hy : 0 < y)
    (ht : Tendsto (fun m : ℕ => (m+1:ℝ)*v m) atTop (𝓝 y)) {r : ℕ} (hr : 0 < r) (L : Bool) :
    Tendsto (fun m => scale m (poleRank r L) * H m L r (v m ^ r)) atTop
      (𝓝 (waveFactor r L y * (resonance r (poleRank r L) (2*y) + lowMode (poleRank r L) (2*y)))) := by
  have he := (tendsto_finsetSum (range r) (fun i _ =>
    scaled_ray_limit hy ht r L (odd_ne r i))).div_const (r:ℝ)
  rw [← mul_sum, mul_div_assoc, ← sub_add_cancel
    ((∑ i ∈ range r, (wave (poleRank r L) (2*y) (oddRay r i)).re) / r)
      (lowMode (poleRank r L) (2*y))] at he
  apply he.congr'
  filter_upwards [ht.eventually (Ioi_mem_nhds hy)] with m hm
  have hz : 0 < v m := pos_of_mul_pos_right hm (by positivity)
  rw [← mul_sum]
  unfold oddRay
  simp_rw [← show ∀ v x, ray v x = (v:ℂ)*turn x from fun _ _ => rfl]
  rw [← H_orbit m L hr hz]
  field_simp

end
end GesselZhuang.Joint
