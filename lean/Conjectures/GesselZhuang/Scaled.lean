import Conjectures.GesselZhuang.Centered
import Conjectures.GesselZhuang.OrbitBounds

/-!
# Scaled lower-filter errors for arbitrary fixed indices

Use rank = b+1, so that no negative natural exponent occurs in
the inverse peak case. Put n=m+1, y=nv and e=⌊(r-s)/2⌋. After
multiplying the lower kernel by n^e, its constant costs O(n^b)
and its centered part costs O(y^r n^b/n) for v^r ≤ n^(-s).
Above that cutoff powers of n are absorbed by powers of y.
-/

namespace GesselZhuang.Joint
noncomputable section
open Real Polynomial

def poleRank (s : ℕ) (L : Bool) : ℕ := if L then (s+1)/2 else 0

theorem pref_rank (s : ℕ) (L : Bool) {q : ℝ} (hq : 0 < q) (d : ℝ) :
    pref s L q d * q^poleRank s L =
      q * (if (!decide (s%2 = 0)) && L then 1/d else 2/d^2) := by
  cases L
  · simp [pref, poleRank]
    ring
  by_cases he : s%2 = 0
  · simp [pref, poleRank, he, show (s+1)/2 = s/2 by omega]
    have hn := (pow_pos hq (s/2)).ne'
    rw [mul_right_comm, inv_mul_cancel₀ hn]
    ring
  · simp [pref, poleRank, he, show (s+1)/2 = s/2 + 1 by omega, pow_succ]
    have hn := (pow_pos hq (s/2)).ne'
    field_simp

private theorem scale_pref (s : ℕ) (L : Bool) {n : ℝ} (hn : 0 < n) :
    n * pref s L (1/n) (1/2) ≤ 8*n^poleRank s L := by
  have he := pref_rank s L (show 0 < 1/n by positivity) (1/2)
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_eq_iff (by positivity)] at he
  rw [he, ← mul_assoc, ← mul_assoc, mul_one_div_cancel hn.ne', one_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  split <;> norm_num

theorem peak_zero (m s : ℕ) : H m false s 0 = 0 := by
  simp only [H, K, finite_expansion, eval_finsetSum, eval_mul, eval_C,
    neg_zero, add_zero, one_pow, div_one]
  apply Finset.sum_eq_zero
  intro p _
  rw [(Labels.factor _ _).2]
  simp

private theorem small_scale {m : ℕ} (hm : 1 ≤ m) (L : Bool) {s : ℕ} (hs : 0 < s)
    {x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ (1/(m+1:ℝ))^s) :
    (m+1:ℝ) * |H m L s x| ≤ 8 * exp 4 * (m+1:ℝ)^poleRank s L ∧
    (m+1:ℝ) * |H m L s x - H m L s 0| ≤
      x*(m+1:ℝ)^s * (8 * exp 4 * (m+1:ℝ)^poleRank s L) := by
  let n : ℝ := m+1
  have hn : 0 < n := by unfold n; positivity
  have ht : 0 < 1/n := by positivity
  have ht' : 1/n ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by unfold n; linarith [show (1:ℝ) ≤ m by exact_mod_cast hm])
  have he := mul_one_div_cancel hn.ne'
  have hu : n * (pref s L (1/n) (1/2) * exp 4) ≤ 8 * exp 4 * n^poleRank s L := by
    rw [← mul_assoc, mul_right_comm (8:ℝ)]
    exact mul_le_mul_of_nonneg_right (scale_pref s L hn) (exp_pos _).le
  constructor
  · exact (mul_le_mul_of_nonneg_left (small_filter_bound m L hs ht ht' he.le hx hxt) hn.le).trans hu
  · refine (mul_le_mul_of_nonneg_left
      (centered_filter_bound m L hs ht ht' he.le hx hxt) hn.le).trans ?_
    rw [mul_left_comm n, div_pow, one_pow, one_div, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem constant_scaled {m : ℕ} (hm : 1 ≤ m) (L : Bool) {s r : ℕ}
    (hs : 0 < s) (hr : s ≤ r) :
    (m+1:ℝ)^((r-s)/2) * ((m+1:ℝ) * |H m L s 0|) ≤
      8 * exp 4 * (m+1:ℝ)^poleRank r L := by
  cases L
  · rw [peak_zero, abs_zero, mul_zero, mul_zero]
    positivity
  have hu := (small_scale hm true hs le_rfl (by positivity)).1
  apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ (m+1:ℝ)^((r-s)/2) by positivity)).trans
  rw [mul_left_comm, ← pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_right₀ (by simp) (by simp only [poleRank, ite_true]; omega)

theorem centered_scaled {m : ℕ} (hm : 1 ≤ m) (L : Bool) {s r : ℕ}
    (hs : 0 < s) (hr : s < r) {v : ℝ} (hv : 0 ≤ v)
    (hsmall : v^r ≤ (1/(m+1:ℝ))^s) :
    (m+1:ℝ)^((r-s)/2+1) * ((m+1:ℝ) * |H m L s (v^r) - H m L s 0|) ≤
      8 * exp 4 * (m+1:ℝ)^poleRank r L * ((m+1:ℝ)*v)^r := by
  have hu := (small_scale hm L hs (pow_nonneg hv _) hsmall).2
  have hidx : (r-s)/2+1+s+poleRank s L ≤ poleRank r L + r := by
    unfold poleRank
    split <;> omega
  apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ (m+1:ℝ)^((r-s)/2+1) by positivity)).trans
  have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ m+1 by simp) hidx
  rw [pow_add, pow_add, pow_add (m+1:ℝ) (poleRank r L) r] at hh
  rw [mul_pow ((m:ℝ)+1) v]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 8*exp 4*v^r by positivity)]

theorem above_cutoff {n q v : ℝ} (hn : 1 ≤ n)
    (hv : 0 < v) (hv1 : v ≤ 1) {s r : ℕ} (hr : s < r)
    (he : q^s = v^r) (hbig : 1/n ≤ q) :
    n ≤ (n*v)^(s+1) := by
  have hn' : 0 < n := by linarith
  have hh : 1 ≤ (n*q)^s := one_le_pow₀ (by
    rw [mul_comm]; exact (div_le_iff₀ hn').mp hbig)
  rw [mul_pow, he] at hh
  have hu : v^r ≤ v^(s+1) := pow_le_pow_of_le_one hv.le hv1 hr
  rw [mul_pow, pow_succ n, mul_right_comm]
  exact le_mul_of_one_le_left hn'.le
    (hh.trans (mul_le_mul_of_nonneg_left hu (by positivity)))

theorem large_scaled (m : ℕ) (L : Bool) {s r : ℕ} (hr : 3 ≤ r) (hs : 0 < s)
    (hsr : s < r) {q v : ℝ} (hq : 0 < q) (hqv : q ≤ v) (hv : v ≤ 1)
    (he : q^s = v^r) (hbig : 1/(m+1:ℝ) ≤ q) :
    let d := √(1-nextCos r^2)
    (m+1:ℝ)^((r-s)/2+1) * |H m L s (v^r)| ≤
      ((m+1:ℝ)*v)^((s+1)*((r-s)/2+1+s/2)) * (1/d+2/d^2) *
        (rho r v * exp (-rate r * v))^order s L m := by
  intro d
  let n := (m+1:ℝ)
  have hn : 1 ≤ n := by unfold n; simp
  have hn' : 0 < n := by linarith
  have hh := angular_gap hr
  have hd : 0 < d := Real.sqrt_pos.mpr (by nlinarith [hh.1, hh.2.1.trans hh.2.2])
  have hp : pref s L q d ≤ n^(s/2) * (1/d+2/d^2) := by
    unfold pref
    apply mul_le_mul _ _ (by split <;> positivity) (by positivity)
    · rw [one_div, ← inv_pow]
      have hq' : q⁻¹ ≤ n := by
        rw [← one_div, div_le_iff₀ hq, mul_comm]
        exact (div_le_iff₀ hn').mp hbig
      cases L
      · simpa using one_le_pow₀ hn (n := s/2)
      · exact pow_le_pow_left₀ (by positivity) hq' _
    · split
      · exact le_add_of_nonneg_right (by positivity)
      · apply le_add_of_nonneg_of_le (by positivity)
        gcongr
        linarith
  have hu := above_cutoff hn (hq.trans_le hqv) hv hsr he hbig
  rw [← he]
  apply (mul_le_mul_of_nonneg_left (lower_filter_bound m L hr hs hsr hq hqv hv)
    (show 0 ≤ n^((r-s)/2+1) by positivity)).trans
  have hρ : 0 ≤ rho r v := norm_nonneg _
  rw [← mul_assoc, pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_left hp (show 0 ≤ n^((r-s)/2+1) by positivity)).trans
  rw [← mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn'.le hu _) (by positivity)

end
end GesselZhuang.Joint
