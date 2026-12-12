import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Conjectures.BalancedArrays.U24Rim

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! The two outer zones of the principal lift. -/

variable {a b c t : ℝ}

lemma at_limit : exp (-(146/100/2)) ≤ 482/1000 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have he := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 146/100/2) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith

lemma c_secant (hx : 0 ≤ x) (hx' : x ≤ 146/100) :
    exp (-(x/2)) ≤ 1-354/1000*x := by
  let d := x/(146/100)
  have hh : 0 ≤ d := by unfold d;positivity
  have he : 0 ≤ 1-d := by unfold d; linarith
  have H := convexOn_exp.2 (Set.mem_univ (-(146/100/2):ℝ)) (Set.mem_univ 0)
    hh he (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero] at H
  rw [show -(x/2) = d * (-(146/100/2)) by unfold d;ring]
  apply H.trans
  unfold d
  linarith only [mul_le_mul_of_nonneg_left at_limit hx,hx]

lemma sine_floor (ha : |a| ≤ π/2) :
    min (146/100) (a^2) * mono (146/100) ≤ sin a^2 := by
  rw [min_def]
  split
  next h =>
    let v := √(146/100)
    have hv : v^2 = 146/100 := sq_sqrt (by norm_num)
    have hs : v ≤ |a| := by nlinarith [sq_abs a,abs_nonneg a]
    have hn : 0 ≤ v := by unfold v; positivity
    have hh := strictMonoOn_sin.monotoneOn ⟨by linarith [pi_pos],hs.trans ha⟩ ⟨by linarith [abs_nonneg a,pi_pos],ha⟩ hs
    have H := pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hn (by linarith [pi_pos])) hh 2
    have he := sine_lower hv.le (by norm_num)
    rw [hv] at he
    apply he.trans
    rcases le_total 0 a with ha|ha
    · rwa [abs_of_nonneg ha] at H
    rwa [abs_of_nonpos ha,sin_neg,neg_sq] at H
  next h => exact sine_lower (by linarith) (by norm_num)

lemma sine_far (ha : |a| ≤ π/2) (hb : |b| ≤ π/2) (hc : |c| ≤ π/2)
    (h : 146/100 ≤ len2 a b c) : 83/100 ≤ sine2 a b c := by
  have hm : 146/100 ≤ min (146/100) (a^2)+min (146/100) (b^2)+min (146/100) (c^2) := by
    unfold len2 at h
    simp only [min_def]; split_ifs <;> nlinarith
  unfold sine2 len2
  have h₁ := sine_floor ha
  have h₂ := sine_floor hb
  have h₃ := sine_floor hc
  unfold mono at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,hm]

lemma common (hu : 0 < u) {f g d : ℝ}
    (h₁ : f ≤ 2*(1-C-H)) (h₂ : d ≤ Q-P)
    (h₃ : g ≤ 1-modeQ Q*(C-H)) (h₄ : d ≤ Q*(1-Q/3)) :
    f + (8*u+48*u^3)*d + 24*u^2*g ≤ cost u C Q P H := by
  unfold cost
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hu.le,mul_le_mul_of_nonneg_left h₃ (sq_nonneg u),
    mul_le_mul_of_nonneg_left h₄ (pow_nonneg hu.le 3)]

lemma monotone_q (hx : x ≤ Q) (hq : Q ≤ 3/2) : x*(1-x/3) ≤ Q*(1-Q/3) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1-(x+Q)/3 by linarith)]

namespace Rim
variable (w : Rim C Q P H)
include w

lemma outer (hu : 0 < u) (hc : C ≤ 482/1000) (hq : 83/100 ≤ Q) :
    55/100*jac u ≤ cost u C Q P H ∧
    (H ≤ 0 → u ≤ 1/5 → 68/100*jac u ≤ cost u C Q P H) := by
  have hd : 6/10 ≤ Q*(1-Q/3) := le_trans (by norm_num) (monotone_q hq w.q1)
  have hh := w.outside hc
  have he : 1-modeQ Q*(C-H) ≥ 57/100*7/6 := by
    have hm : modeQ Q ≤ 1-2*(83/100)/3 := by unfold modeQ; linarith
    have H' := mul_le_mul_of_nonneg_left (show C-H ≤ 725/1000 by linarith [neg_le_abs H]) w.eq.1
    linarith only [H',hm]
  have h := common hu (C:=C) (H:=H) (P:=P) le_rfl (by linarith [w.p] : 6/10 ≤ Q-P) he hd
  constructor
  · unfold jac
    linarith only [h,hh,le_abs_self H,hu,sq_nonneg u,pow_nonneg hu.le 3]
  intro hn hu'
  unfold jac
  linarith only [h,hc,hn,hu',pow_le_pow_left₀ hu.le hu' 2,pow_le_pow_left₀ hu.le hu' 3]

lemma middle (hu : 0 < u) (hx : 0 ≤ x) (hx' : x ≤ 146/100)
    (hc : C ≤ exp (-(x/2))) (hq : x*mono x ≤ Q) :
    3/8*x*jac u ≤ cost u C Q P H := by
  have he := w.annular hx hx' (hc.trans (c_secant hx hx'))
  have hm : mono (146/100) ≤ mono x := by unfold mono; nlinarith
  have hh : x*mono x ≤ 84/100 := by
    have ht : x*mono x ≤ 146/100*mono (146/100) := by
      unfold mono
      linarith only [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤
        1-(146/100+x)/3+((146/100)^2+146/100*x+x^2)/36 by nlinarith)]
    exact ht.trans (by norm_num [mono])
  have hd : 3/8*x ≤ Q*(1-Q/3) := by
    apply le_trans _ (monotone_q hq w.q1)
    have ht := mul_le_mul hm (show 72/100 ≤ 1-x*mono x/3 by linarith)
      (by norm_num) (show 0 ≤ mono x by unfold mono; positivity)
    rw [show mono (146/100) = 51529/90000 by norm_num [mono]] at ht
    linarith only [mul_le_mul_of_nonneg_left ht hx,hx]
  have hf : 3/8*x*7/6 ≤ 1-modeQ Q*(C-H) := by
    have h₁ := mul_le_mul_of_nonneg_left (show C-H ≤ 1-3/16*x by linarith [neg_le_abs H]) w.eq.1
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hm hx |>.trans hq)
      (show 1-3/16*(146/100) ≤ 1-3/16*x by linarith) (by norm_num) w.q0
    have he' : mono (146/100) = 51529/90000 := by norm_num [mono]
    rw [he'] at h₂
    unfold modeQ at *
    linarith only [h₁,h₂,hx]
  have h := common hu (C:=C) (H:=H) (by linarith [le_abs_self H] : 3/8*x ≤ 2*(1-C-H))
    (by linarith [w.p] : 3/8*x ≤ Q-P) hf hd
  unfold jac
  linarith only [h]

end Rim

end
end BalancedArrays.U24.Shell
