import Conjectures.GesselZhuang.Separation

/-!
# Error terms in the general real-part filter

These bounds isolate the exponential gain. For a lower alphabet
the prefactor can grow as its radius decreases: this estimate alone
does not control the centered kernel near zero.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset
open scoped ComplexConjugate

private theorem other_spike (m : ℕ) (L : Bool) {r s : ℕ} (hr : 3 ≤ r) (hs : s ≤ r)
    {q v d : ℝ} (hq : 0 < q) (hqv : q ≤ v) (hv : v ≤ 1)
    (hd : 0 < d) (hd' : d^2 ≤ 1-2*nextCos r*q+q^2)
    {i : ℕ} (hi : i < s) (h : s < r ∨ (0 < i ∧ i+1 < s)) :
    |(spike m L s (ray q ((1+2*i:ℝ)*(π/s)))).re| ≤
      pref s L q d * (rho r v * exp (-rate r * v))^order s L m := by
  let w := ray q ((1+2*i:ℝ)*(π/s))
  have hw : ‖w‖ = q := norm_ray hq.le _
  have ht : w.re ≤ nextCos r * q := by
    rw [show w = ray q ((1+2*i:ℝ)*(π/s)) from rfl, ray_re]
    exact mul_le_mul_of_nonneg_right (secondary_cos hr hs hi h) hq.le
  have hh : d ≤ ‖1-w‖ := by
    rw [← sq_le_sq₀ hd.le (norm_nonneg _), denom_sq, hw]
    linarith
  apply (Complex.abs_re_le_norm _).trans
  rw [spike_norm, hw]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (cayley_gap hr hq hqv hv hw ht) _)
    (by positivity) (pref_pos s L hq hd).le
  unfold pref
  split_ifs <;> gcongr

theorem lower_filter_bound (m : ℕ) (L : Bool) {s r : ℕ} (hr : 3 ≤ r) (hs : 0 < s)
    (hsr : s < r) {q v : ℝ} (hq : 0 < q) (hqv : q ≤ v) (hv : v ≤ 1) :
    |H m L s (q^s)| ≤ pref s L q (√(1-nextCos r^2)) *
      (rho r v * exp (-rate r * v))^order s L m := by
  have hh := angular_gap hr
  have hc : 0 < 1-nextCos r^2 := by nlinarith [hh.1, hh.2.1.trans hh.2.2]
  have hd := Real.sqrt_pos.mpr hc
  have hs' : (0:ℝ) < s := by positivity
  apply (mul_le_mul_iff_right₀ hs').mp
  rw [← abs_of_pos hs', ← abs_mul, abs_of_pos hs', H_orbit m L hs hq]
  apply (abs_sum_le_sum_abs _ _).trans
  conv_rhs =>
    lhs; rw [← card_range s]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine sum_le_sum ?_
  intro i hi
  refine other_spike m L hr hsr.le hq hqv hv hd ?_ (mem_range.mp hi) (Or.inl hsr)
  rw [Real.sq_sqrt hc.le]
  linarith [sq_nonneg (q-nextCos r)]

private theorem last_ray {r : ℕ} (hr : 3 ≤ r) (v : ℝ) :
    ray v ((1+2*((r-1:ℕ):ℝ))*(π/r)) = conj (principal r v) := by
  have hr' : (r:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one,
    show (1+2*(r-1:ℝ))*(π/r) = π+π + -(π/r) by field_simp; ring]
  simp [ray, principal, turn_add, turn_neg]

/-- At index r, remove exactly the pair at angles ±π/r. The factor
r - 2 here counts the remaining roots without any multiplicity loss. -/
theorem leading_filter_bound (m : ℕ) (L : Bool) {r : ℕ} (hr : 3 ≤ r)
    {v : ℝ} (hv0 : 0 < v) (hv : v ≤ 1) :
    |r * H m L r (v^r) - 2 * (spike m L r (principal r v)).re| ≤
      (r-2:ℝ) * (pref r L v (distPole r v) *
        (rho r v * exp (-rate r * v))^order r L m) := by
  let f (i : ℕ) := (spike m L r (ray v ((1+2*i:ℝ)*(π/r)))).re
  have h0 : f 0 = (spike m L r (principal r v)).re := by simp [f, principal]
  have h1 : f (r-1) = (spike m L r (principal r v)).re := by
    unfold f
    rw [last_ray hr, spike_conj]
  have he : r * H m L r (v^r) - 2 * (spike m L r (principal r v)).re =
      ∑ i ∈ range (r-2), f (i+1) := by
    rw [H_orbit m L (by omega) hv0]
    change (∑ i ∈ range r, f i) - _ = _
    rw [show range r = range (r-1+1) by congr 1; omega, sum_range_succ, h1,
      show range (r-1) = range (r-2+1) by congr 1; omega, sum_range_succ', h0]
    ring
  obtain ⟨hC,hCc,hc⟩ := angular_gap hr
  have hd : 0 < distPole r v := by
    have hh := pole_sq hv0.le r
    have hp : 0 < distPole r v ^ 2 := by
      linarith [mul_lt_mul_of_pos_right hc hv0, sq_nonneg (1-v)]
    have : 0 ≤ distPole r v := norm_nonneg _
    exact this.lt_of_ne (fun h => by rw [← h] at hp; norm_num at hp)
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh : (r:ℝ)-2 = ((range (r-2)).card:ℝ) := by
    rw [card_range, Nat.cast_sub (by omega : 2 ≤ r)]
    norm_num
  rw [hh, ← nsmul_eq_mul, ← Finset.sum_const]
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  refine other_spike m L hr le_rfl hv0 le_rfl hv hd ?_ (i := i+1) (by omega)
    (Or.inr ⟨by omega, by omega⟩)
  rw [pole_sq hv0.le]
  linarith [mul_le_mul_of_nonneg_right hCc.le hv0.le]

end
end GesselZhuang.Joint
