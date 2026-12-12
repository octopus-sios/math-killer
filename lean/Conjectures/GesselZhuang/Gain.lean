import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Conjectures.GesselZhuang.Phase
import Conjectures.GesselZhuang.Dominance

/-! Scale comparison at every higher phase sample for the first mixed rows. -/
namespace GesselZhuang.Joint
open Real Set
noncomputable section

/-- The exponential gap from the angular cosine. -/
theorem log_ratio {x : ℝ} (h : 0 ≤ x) (h1 : x < 1) :
    2*x ≤ log ((1+x)/(1-x)) := by
  let f (t : ℝ) := log (1+t) - log (1-t) - 2*t
  have hd (t : ℝ) (ht : t ∈ Icc 0 x) :
      HasDerivAt f (1/(1+t) - (-1)/(1-t) - 2*1) t := by
    have hu : 0 < 1+t := by linarith [ht.1]
    have hv : 0 < 1-t := by linarith [ht.2]
    exact ((((hasDerivAt_id' t).const_add 1).log hu.ne').sub
      (((hasDerivAt_id' t).const_sub 1).log hv.ne')).sub ((hasDerivAt_id' t).const_mul 2)
  have hm : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hw : t ∈ Icc 0 x := interior_subset ht
      have hu : 0 < 1+t := by linarith [hw.1]
      have hv : 0 < 1-t := by linarith [hw.2]
      rw [(hd t hw).deriv]
      field_simp
      nlinarith [sq_nonneg t]
  have hh := hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  simp [f] at hh
  rw [Real.log_div (by linarith) (by linarith)]
  linarith

theorem rho_growth {ρ v c : ℝ} (hp : 0 < ρ) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hc1 : c < 1) (he : ρ^2 = (1+2*c*v+v^2)/(1-2*c*v+v^2)) :
    2*c*v/(1+v^2) ≤ log ρ := by
  have hD : 0 < 1-2*c*v+v^2 := by
    nlinarith [sq_nonneg (v-c), mul_pos (sub_pos.mpr hc1) (show 0 < 1+c by linarith)]
  have hs : 0 < 1+v^2 := by positivity
  have h := log_ratio (x := 2*c*v/(1+v^2)) (by positivity)
    (by rw [div_lt_iff₀ hs]; linarith)
  have hq : (1+2*c*v/(1+v^2))/(1-2*c*v/(1+v^2)) = ρ^2 := by
    have hn : 1+2*c*v/(1+v^2) = (1+2*c*v+v^2)/(1+v^2) := by field_simp; ring
    have hd : 1-2*c*v/(1+v^2) = (1-2*c*v+v^2)/(1+v^2) := by field_simp; ring
    rw [hn, hd, he]
    field_simp
  rw [hq, sq ρ, log_mul hp.ne' hp.ne'] at h
  linarith

/-- Scalar bound after scaling the error relative to the pair by ρ^m,
or by ρ^(m+1) for the left column at r=3. -/
def errBound (r : ℕ) (L : Bool) (v y : ℝ) :=
  if r = 3 then (if L then leftErr v y else peakErr v y) else fourthErr v y

theorem sample_dominance {m r : ℕ} (hm : 4 ≤ m) (hr : r = 3 ∨ r = 4) (L : Bool)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hs : 2*π ≤ phase m L r v)
    {ρ : ℝ} (hp : 0 < ρ)
    (he : ρ^2 = (1+2*cos (π/r)*v+v^2)/(1-2*cos (π/r)*v+v^2)) :
    errBound r L v ((m+1:ℝ)*v) < ρ^(if L && decide (r = 3) then m+1 else m) := by
  have hn : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hn' := mul_le_mul_of_nonneg_right hn hv.1
  have hx : 5*v ≤ (m+1:ℝ)*v := by linarith
  have hl := sample_bound hm hr L hv hs
  have hD : 0 < 1+v^2 := by positivity
  have exp_le (i : ℕ) (a c : ℝ) (hg : 2*c*v/(1+v^2) ≤ log ρ)
      (ha : a*(m+1:ℝ)*v ≤ i*(2*c*v)) :
      exp (a/(1+v^2)*((m+1:ℝ)*v)) ≤ ρ^i := by
    have hu := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) i)
    rw [← Real.exp_log hp, ← Real.exp_nat_mul, Real.exp_le_exp]
    apply le_trans _ hu
    field_simp
    linarith
  rcases hr with rfl | rfl
  · norm_num [Real.cos_pi_div_three] at he
    have hg : 2*(1/2)*v/(1+v^2) ≤ log ρ :=
      rho_growth (c := 1/2) hp hv.1 (by norm_num) (by norm_num) (by norm_num; exact he)
    cases L
    · exact lt_of_lt_of_le (peak_dominance hv.1 hv.2 hx hl)
        (exp_le m 0.8 (1/2) hg (by linarith))
    · exact lt_of_lt_of_le (left_dominance hv.1 hv.2 hx hl)
        (exp_le (m+1) 1 (1/2) hg (by push_cast; linarith))
  · have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have hc : 0.707 ≤ √2/2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
    have he' : ρ^2 = (1+2*(√2/2)*v+v^2)/(1-2*(√2/2)*v+v^2) := by
      simpa only [Nat.cast_ofNat, Real.cos_pi_div_four] using he
    have hg := rho_growth (c := √2/2) hp hv.1 (by positivity) (by nlinarith) he'
    have ha := mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hv.1)
    have hh := lt_of_lt_of_le (fourth_dominance hv.1 hv.2 hx (by simpa using hl))
      (exp_le m 1.1312 (√2/2) hg (by linarith))
    simpa [errBound] using hh

end
end GesselZhuang.Joint
