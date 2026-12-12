import Conjectures.GesselZhuang.Envelope

/-!
# The full large-sample remainder for any fixed index

No limit of the coefficients is needed. The threshold is uniform
over the entire coefficient box from triangular inversion.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

theorem envelope_limit {r : ℕ} (hr : 3 ≤ r) (L : Bool) :
    Tendsto (envelope r L) atTop (𝓝 0) := by
  let k := gapDegree r + poleRank r L
  let c := rate r / 2
  have hc : 0 < c := half_pos (rate_pos hr)
  have ht : Tendsto (fun y => c*y) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have hu := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp ht).const_mul
    (gapCost r / c^k)
  rw [mul_zero] at hu
  refine hu.congr' (Eventually.of_forall ?_)
  intro y
  change gapCost r / c^k * ((c*y)^k * exp (-(c*y))) =
    gapCost r * y^k * exp (-(c*y))
  rw [mul_pow]
  field_simp

def combination (m r : ℕ) (L : Bool) (a : ℕ → ℝ) (v : ℝ) :=
  H m L r (v^r) + ∑ s ∈ Ico 1 r, a s * H m L s (v^r)

/-- For n=m+1, the result is in units of a single unaveraged
principal term. The factor r on the kernel side cancels the 1/r
in the real-part filter at the leading index. -/
theorem combination_bound {r m : ℕ} (hr : 3 ≤ r) (L : Bool)
    {C : ℝ} (hC : 0 ≤ C) (a : ℕ → ℝ)
    (ha : ∀ s ∈ Ico 1 r, |a s| ≤ C * (m+1:ℝ)^((r-s)/2))
    {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hy : 2 ≤ (m+1:ℝ)*v) :
    |r * combination m r L a v - 2 * (spike m L r (principal r v)).re| ≤
      r * (1+r*C) * envelope r L ((m+1:ℝ)*v) * ‖spike m L r (principal r v)‖ := by
  have hm : 1 ≤ m := by
    by_contra! h
    have hz : m = 0 := by omega
    rw [hz, Nat.cast_zero] at hy
    linarith
  let E := envelope r L ((m+1:ℝ)*v)
  let A := ‖spike m L r (principal r v)‖
  have hE : 0 ≤ E := le_trans (exp_pos _).le
    (fade_le_envelope r L (by linarith))
  have hA : 0 ≤ A := norm_nonneg _
  let f (s : ℕ) := a s * H m L s (v^r)
  have hh : |∑ s ∈ Ico 1 r, f s| ≤ (r:ℝ) * (C * (E*A)) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have hu : ∑ s ∈ Ico 1 r, |f s| ≤ ∑ _s ∈ Ico 1 r, C * (E*A) := by
      apply sum_le_sum
      intro s hs
      obtain ⟨hl,hu⟩ := mem_Ico.mp hs
      unfold f
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_right (ha s hs) (abs_nonneg _)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (lower_relative hm hr hl hu L hv hv1 hy) hC
    apply hu.trans
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
  have hmain := leading_relative hm hr L hv hv1 hy
  let t := r * H m L r (v^r) - 2 * (spike m L r (principal r v)).re
  have he : r * combination m r L a v - 2 * (spike m L r (principal r v)).re =
      t + r * ∑ s ∈ Ico 1 r, f s := by
    unfold combination t f
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
  apply (add_le_add hmain (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))).trans
  change (r:ℝ)*(E*A) + r*(r*(C*(E*A))) ≤ r*(1+r*C)*E*A
  exact le_of_eq (by ring)

/-- Uniform o(1) bound as nv grows, including v = 1. This estimate
does not assert dominance when nv stays bounded. -/
theorem large_remainder {r : ℕ} (hr : 3 ≤ r) (L : Bool)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ Y : ℝ, ∀ (m : ℕ) (a : ℕ → ℝ) (v : ℝ), 0 < v → v ≤ 1 → Y ≤ (m+1:ℝ)*v →
      (∀ s ∈ Ico 1 r, |a s| ≤ C * (m+1:ℝ)^((r-s)/2)) →
      |r * combination m r L a v - 2 * (spike m L r (principal r v)).re| ≤
        ε * ‖spike m L r (principal r v)‖ := by
  have ht := (envelope_limit hr L).const_mul (r*(1+r*C))
  rw [mul_zero] at ht
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds hε))
  refine ⟨max 2 Y, ?_⟩
  intro m a v hv hv1 hy ha
  have hh := max_le_iff.mp hy
  apply (combination_bound hr L hC a ha hv hv1 hh.1).trans
  exact mul_le_mul_of_nonneg_right (le_of_lt (hY _ hh.2)) (norm_nonneg _)

/-- On bounded scaled radii, centering each kernel cancels the
constant terms separately. The lower-alphabet error has a full
factor 1/n to spare compared with n^(rank-1). -/
theorem centered_remainder {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) (L : Bool)
    {C : ℝ} (hC : 0 ≤ C) (a : ℕ → ℝ)
    (ha : ∀ s ∈ Ico 1 r, |a s| ≤ C * (m+1:ℝ)^((r-s)/2))
    {v : ℝ} (hv : 0 ≤ v) (hy : ((m+1:ℝ)*v)^r ≤ m+1) :
    (m+1:ℝ)^2 * |combination m r L a v - combination m r L a 0 -
      (H m L r (v^r) - H m L r 0)| ≤
      r * C * (8 * exp 4 * (m+1:ℝ)^poleRank r L * ((m+1:ℝ)*v)^r) := by
  let n := (m+1:ℝ)
  let B := 8 * exp 4 * n^poleRank r L * (n*v)^r
  have hn : 1 ≤ n := by unfold n; simp
  have hn' : 0 < n := by linarith
  have hB : 0 ≤ B := by unfold B; positivity
  let f (s : ℕ) := a s * (H m L s (v^r) - H m L s 0)
  have he : combination m r L a v - combination m r L a 0 -
      (H m L r (v^r) - H m L r 0) = ∑ s ∈ Ico 1 r, f s := by
    simp only [combination, f, zero_pow (show r ≠ 0 by omega), mul_sub, sum_sub_distrib]
    ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans
  rw [Finset.mul_sum]
  apply le_trans (b := ∑ _s ∈ Ico 1 r, C*B)
  · apply sum_le_sum
    intro s hs
    obtain ⟨hl,hu⟩ := mem_Ico.mp hs
    have hx : v^r ≤ (1/n)^s := by
      rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
      apply (mul_le_mul_iff_right₀ hn').mp
      have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn hu) (pow_nonneg hv r)
      rw [pow_succ'] at hh
      rw [mul_pow] at hy
      change n^r * v^r ≤ n at hy
      linarith only [hh, hy]
    unfold f
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (ha s hs) (abs_nonneg _)) (sq_nonneg _)).trans
    have ht := mul_le_mul_of_nonneg_left (centered_scaled hm L hl hu hv hx) hC
    rw [pow_succ (m+1:ℝ) ((r-s)/2)] at ht
    unfold B n
    linarith only [ht]
  · rw [sum_const, nsmul_eq_mul, Nat.card_Ico, mul_assoc (r:ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)

end
end GesselZhuang.Joint
