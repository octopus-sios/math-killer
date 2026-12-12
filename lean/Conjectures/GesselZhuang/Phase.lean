import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Angle estimates for the first mixed rows, including the closed endpoint.
We differentiate only the two half phases, so there is no arctan pole at v=1.
-/
namespace GesselZhuang.Joint
open Real Set
noncomputable section

def arm (c s v : ℝ) := arctan (s*v/(1-c*v))
def angle (c s v : ℝ) := arm c s v + arm (-c) s v

private theorem denom {c v : ℝ} (hc : c < 1) (hv : v ∈ Icc (0:ℝ) 1) :
    0 < 1-c*v := by
  rcases hv.1.eq_or_lt with h | h
  · simp [← h]
  · linarith [mul_lt_mul_of_pos_right hc h, hv.2]

private theorem arm_der {c s v : ℝ} (hc : c < 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hu : c^2+s^2 = 1) :
    HasDerivAt (arm c s) (s/(1-2*c*v+v^2)) v := by
  have hp := denom hc hv
  have he : 1-2*c*v+v^2 = (1-c*v)^2+(s*v)^2 := by
    nlinarith [congrArg (fun x : ℝ => x*v^2) hu]
  rw [he]
  have h := (((hasDerivAt_id' v).const_mul s).div
    (((hasDerivAt_id' v).const_mul c).const_sub 1) hp.ne').arctan
  convert h using 1
  · rfl
  · simp only [Pi.div_apply]
    have hpos : 0 < (1-c*v)^2+(s*v)^2 := by positivity
    field_simp
    ring

private theorem arm_pos {c s v : ℝ} (hc : c < 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hu : c^2+s^2 = 1) : 0 < 1-2*c*v+v^2 := by
  have hp := denom hc hv
  nlinarith [sq_pos_of_pos hp, sq_nonneg (s*v), congrArg (fun x : ℝ => x*v^2) hu]

private theorem linear_bound (f f' : ℝ → ℝ) (C : ℝ)
    (h0 : f 0 = 0)
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (f' t) t)
    (h' : ∀ t ∈ Icc (0:ℝ) 1, f' t ≤ C)
    (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : f v ≤ C*v := by
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun x => C*x - f x) (C*1-f' t) t :=
    fun t ht => ((hasDerivAt_id' t).const_mul C).sub (h t ht)
  have hm : MonotoneOn (fun x => C*x - f x) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      linarith [h' t (interior_subset ht)]
  have he := hm (left_mem_Icc.mpr zero_le_one) hv hv.1
  linarith

theorem arm_bound {c s L : ℝ} (hc : c < 1) (hu : c^2+s^2=1)
    (hL : 0 ≤ L) (hs : 1 ≤ L*s) (hs' : 0 < s) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    arm c s v ≤ L*v := by
  apply linear_bound _ (fun x => s/(1-2*c*x+x^2)) L (by simp [arm])
    (fun t ht => arm_der hc ht hu) _ v hv
  intro t ht
  apply (div_le_iff₀ (arm_pos hc ht hu)).mpr
  have hsq : s^2 ≤ 1-2*c*t+t^2 := by nlinarith [sq_nonneg (c-t)]
  nlinarith [mul_le_mul_of_nonneg_left hsq hL, mul_le_mul_of_nonneg_right hs hs'.le]

theorem angle_bound {c s L : ℝ} (hc : c < 1) (hc' : -c < 1) (hu : c^2+s^2 = 1)
    (h : ∀ v ∈ Icc (0:ℝ) 1, 2*s*(1+v^2) ≤ L*(1+(2-4*c^2)*v^2+v^4))
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : angle c s v ≤ L*v := by
  have hu' : (-c)^2+s^2 = 1 := by simpa using hu
  apply linear_bound _ (fun x => s/(1-2*c*x+x^2)+s/(1-2*(-c)*x+x^2)) L
    (by simp [arm]) (fun t ht => (arm_der hc ht hu).add (arm_der hc' ht hu')) _ v hv
  intro t ht
  rw [div_add_div _ _ (arm_pos hc ht hu).ne' (arm_pos hc' ht hu').ne']
  apply (div_le_iff₀ (mul_pos (arm_pos hc ht hu) (arm_pos hc' ht hu'))).mpr
  linarith [h t ht]

def phase (m : ℕ) (L : Bool) (r : ℕ) (v : ℝ) :=
  let θ := π/r
  let φ := angle (cos θ) (sin θ) v
  let δ := arm (cos θ) (sin θ) v
  if L then
    if r = 3 then (m+1:ℝ)*φ + δ - θ else m*φ + 2*δ - θ
  else m*φ + 2*δ + θ

private theorem angles_three {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    angle (cos (π/3)) (sin (π/3)) v ≤ 1.74*v ∧
    arm (cos (π/3)) (sin (π/3)) v ≤ 1.16*v := by
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hlo := Real.sqrt_nonneg (3:ℝ)
  have hu : (1/2:ℝ)^2+(√3/2)^2=1 := by nlinarith
  constructor
  · refine angle_bound (by norm_num) (by norm_num) hu ?_ hv
    intro x _
    have hl : √3 ≤ 1.74 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg x), sq_nonneg (x^2)]
  · exact arm_bound (by norm_num) hu (by norm_num) (by nlinarith) (by positivity) hv

private theorem angles_four {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    angle (cos (π/4)) (sin (π/4)) v ≤ 1.74*v ∧
    arm (cos (π/4)) (sin (π/4)) v ≤ 1.415*v := by
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hlo := Real.sqrt_nonneg (2:ℝ)
  have hu : (√2/2)^2+(√2/2)^2=1 := by nlinarith
  constructor
  · refine angle_bound (by nlinarith) (by nlinarith) hu ?_ hv
    intro x _
    have hl : √2 ≤ 1.415 := by nlinarith
    rw [show 2-4*(√2/2)^2=0 by nlinarith]
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg x), sq_nonneg (x^2-0.41)]
  · exact arm_bound (by nlinarith) hu (by norm_num) (by nlinarith) (by positivity) hv

/-- At each sample the scaled radius clears precisely the cutoff needed
for the scalar estimates of the Dominance module. -/
theorem sample_bound {m r : ℕ} (hm : 4 ≤ m) (hr : r = 3 ∨ r = 4) (L : Bool)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hs : 2*π ≤ phase m L r v) :
    (if L && decide (r = 3) then 3.7 else 2.8) ≤ (m+1:ℝ)*v := by
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hmv := mul_le_mul_of_nonneg_right hm' hv.1
  rcases hr with rfl | rfl
  · obtain ⟨ha,hb⟩ := angles_three hv
    have hc := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) m)
    cases L <;> norm_num [phase] at hs ha hb hc ⊢ <;> linarith [Real.pi_gt_d2, hv.1]
  · obtain ⟨ha,hb⟩ := angles_four hv
    have hc := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) m)
    cases L <;> norm_num [phase] at hs ha hb hc ⊢ <;> linarith [Real.pi_gt_d2, hv.1]

theorem half_angles {θ : ℝ} (h : 0 < θ) (hu : θ < π) :
    arm (cos θ) (sin θ) 1 = π/2 - θ/2 ∧ angle (cos θ) (sin θ) 1 = π/2 := by
  have ha := Real.cos_pos_of_mem_Ioo (show θ/2 ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [Real.pi_pos], by linarith⟩)
  have hb := Real.sin_pos_of_pos_of_lt_pi (show 0 < θ/2 by linarith) (by linarith [Real.pi_pos])
  have hs : sin θ = 2*sin (θ/2)*cos (θ/2) := by
    simpa only [show 2*(θ/2)=θ by ring] using Real.sin_two_mul (θ/2)
  have hc : cos θ = 2*cos (θ/2)^2-1 := by
    simpa only [show 2*(θ/2)=θ by ring] using Real.cos_two_mul (θ/2)
  have hd : 1 - cos θ = 2 * sin (θ/2)^2 := by linarith [Real.sin_sq_add_cos_sq (θ/2)]
  have he : arm (cos θ) (sin θ) 1 = π/2 - θ/2 := by
    refine Real.arctan_eq_of_tan_eq ?_ ⟨by linarith, by linarith⟩
    rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, mul_one, mul_one, hd, hs]
    field_simp
  have hf : arm (-cos θ) (sin θ) 1 = θ/2 := by
    refine Real.arctan_eq_of_tan_eq ?_ ⟨by linarith, by linarith⟩
    rw [Real.tan_eq_sin_div_cos, mul_one, mul_one, hs, hc, show 1 - -(2*cos (θ/2)^2-1) =
      2*cos (θ/2)^2 by ring]
    field_simp
  exact ⟨he, by unfold angle; linarith⟩

theorem phase_end (m : ℕ) (L : Bool) {r : ℕ} (hr : r = 3 ∨ r = 4) :
    phase m L r 1 = (m+1+(!L).toNat : ℝ)*π/2 := by
  have hh : π / (r:ℝ) < π := by rcases hr with rfl | rfl <;> norm_num <;> linarith [pi_pos]
  have hrpos : (0:ℝ) < r := by rcases hr with rfl | rfl <;> norm_num
  obtain ⟨he,hf⟩ := half_angles (by positivity) hh
  unfold phase
  simp only [he,hf]
  rcases hr with rfl | rfl <;> cases L <;> norm_num <;> ring

end
end GesselZhuang.Joint
