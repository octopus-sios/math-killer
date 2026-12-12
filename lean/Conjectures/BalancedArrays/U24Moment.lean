import Conjectures.BalancedArrays.U24Positive

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! The two adjacent moments in a disk about the peak-scaled middle
moment. Pair the four lifts before integrating. -/

open MeasureTheory

def symbol (u : ℝ) (v : Space) (i j : ℝ) : ℂ :=
  lift u (i*cp (v 0) (v 1) (v 2)) (sine2 (v 0) (v 1) (v 2)) (j*sp (v 0) (v 1) (v 2))

def row (u : ℝ) (m : ℕ) (v : Space) : ℂ :=
  symbol u v 1 1^m + symbol u v 1 (-1)^m + (symbol u v (-1) 1^m + symbol u v (-1) (-1)^m)

def mean (w : Space → ℝ) (u : ℝ) (m : ℕ) := ∫ v, w v • row u m v

variable {v : Space} {w : Space → ℝ} {j : ℕ}

lemma continuous_row (u : ℝ) (m : ℕ) : Continuous (row u m) := by
  unfold row symbol lift point modeQ cp sine2 len2 sp
  fun_prop

lemma unit_central (h : Band n u) (hv : InSector v) :
    ‖symbol u v 1 1‖ ≤ 1 ∧ ‖symbol u v 1 (-1)‖ ≤ 1 ∧
    ‖symbol u v (-1) 1‖ ≤ 1 ∧ ‖symbol u v (-1) (-1)‖ ≤ 1 := by
  obtain ⟨ha,hb,hc,hq⟩ := hv
  have he := (cp_bounds ha hb hc).2.2.2
  have hn := h.height
  have hn' : 0 < n := by omega
  have hp := slope_pos h.pos
  have hk : 0 < √(n*slope u) := by positivity
  have hk' := sq_sqrt (show 0 ≤ n*slope u by positivity)
  have W := rim ha hb hc hq
  simp only [symbol,one_mul,neg_mul]
  refine ⟨?_,?_,(secondary h hk hk' W).1,(secondary h hk hk' W.neg).1⟩
  all_goals
    rcases le_total (len2 (v 0) (v 1) (v 2)) (146/100) with hr|hr
    · have hh := (sine_bounds (show len2 (v 0) (v 1) (v 2) ≤ 3/2 by linarith)).2.2.1
      have hh' : 0 ≤ len2 (v 0) (v 1) (v 2) := by unfold len2; positivity
      first
      | exact (decay h hk' (by positivity) W.sphere (W.middle h.pos hh' hr he hh)).1
      | exact (decay h hk' (by positivity) W.neg.sphere (W.neg.middle h.pos hh' hr he hh)).1
    have hl := he.trans ((exp_le_exp.mpr (by linarith)).trans at_limit)
    have hh := sine_far ha hb hc hr
    first
    | exact (decay h hk' (by norm_num) W.sphere (W.outer h.pos hl hh).1).1
    | exact (decay h hk' (by norm_num) W.neg.sphere (W.neg.outer h.pos hl hh).1).1

lemma one_step {z : ℂ} (hj : n-1 ≤ j) (hz : ‖z‖ ≤ 1) (hu : 0 < u) :
    ‖z^(j+1)-z^j‖ ≤ sigma u*toll (sigma u) n z := by
  rw [pow_succ,← mul_sub_one,norm_mul,norm_pow,toll,← mul_assoc,mul_div_cancel₀ _ (sigma_pos hu).ne',mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hz hj) (by positivity)

lemma row_step (h : Band n u) (hv : InSector v) (hj : n-1 ≤ j) :
    ‖row u (j+1) v - row u j v‖ ≤
      sigma u * (project (tilt u) (row u n v) - 2*(central n u v+other n u v)) := by
  obtain ⟨ha,hb,hc,hd⟩ := unit_central h hv
  let a := symbol u v 1 1
  let b := symbol u v 1 (-1)
  let c := symbol u v (-1) 1
  let d := symbol u v (-1) (-1)
  have H (z t : ℂ) (hz : ‖z‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
      ‖(z^(j+1)+t^(j+1))-(z^j+t^j)‖ ≤ sigma u*(project (tilt u) (z^n+t^n) -
        score (tilt u) (sigma u) n z t) := by
    rw [add_sub_add_comm]
    apply le_trans (norm_add_le _ _)
    unfold score
    linarith only [one_step hj hz h.pos,one_step hj ht h.pos]
  unfold row
  rw [add_sub_add_comm,project_sum]
  apply le_trans (norm_add_le _ _)
  apply le_trans (add_le_add (H a b ha hb) (H c d hc hd))
  simp only [a,b,c,d,central,other,symbol,neg_mul,one_mul]
  exact le_of_eq (by ring)

lemma projected (h : Band n u) (hw : Cut w) (hj : n-1 ≤ j) :
    ‖mean w u (j+1)-mean w u j‖ < sigma u * ‖mean w u n‖ := by
  let e (v : Space) := w v*(central n u v+other n u v)
  let z (m : ℕ) (v : Space) := w v • row u m v
  let y (v : Space) := Complex.exp ((tilt u:ℂ)*Complex.I)*z n v
  have he : Integrable e := hw.int ((continuous_central n u).add (continuous_other n u))
  have hz (m : ℕ) : Integrable (z m) := hw.int (continuous_row u m)
  have hy : Integrable y := (hz n).const_mul _
  have hx : Integrable (fun v => z (j+1) v-z j v) := (hz (j+1)).sub (hz j)
  have H : (∫ v, ‖z (j+1) v-z j v‖) ≤ ∫ v, sigma u*((y v).re-2*e v) := by
    apply integral_mono hx.norm (by exact (hy.re.sub (he.const_mul (2:ℝ))).const_mul (sigma u))
    intro v
    have hr : (y v).re = w v*project (tilt u) (row u n v) := by
      unfold y z project
      rw [mul_smul_comm,Complex.real_smul,Complex.re_ofReal_mul]
    change ‖z (j+1) v-z j v‖ ≤ sigma u*((y v).re-2*e v)
    rw [hr]
    unfold z e
    by_cases hv : w v = 0
    · simp [hv]
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw.range v).1]
    linarith only [mul_le_mul_of_nonneg_left (row_step h (hw.support v hv) hj) (hw.range v).1]
  have hyr : Integrable (fun v => (y v).re) := hy.re
  rw [integral_const_mul,integral_sub hyr (he.const_mul _),integral_const_mul,
    show (∫ v, (y v).re) = (∫ v, y v).re from integral_re hy] at H
  have he' : 0 < ∫ v, e v := positive h hw
  have hy' : (∫ v, y v).re ≤ ‖mean w u n‖ := by
    unfold y
    rw [integral_const_mul]
    exact (le_abs_self _).trans (project_le (tilt u) (mean w u n))
  have hn : ‖mean w u (j+1)-mean w u j‖ ≤ ∫ v, ‖z (j+1) v-z j v‖ := by
    have hh := norm_integral_le_integral_norm (μ:=volume) (fun v => z (j+1) v-z j v)
    rw [integral_sub (hz _) (hz _)] at hh
    exact hh
  exact lt_of_le_of_lt (hn.trans H) (mul_lt_mul_of_pos_left (by linarith) (sigma_pos h.pos))


theorem adjacent (h : Band n u) (hw : Cut w) :
    let Z := mean w u
    let s := peak u
    Disks s (s^(n-1)*Z (n-1)) (s^n*Z n) (s^(n+1)*Z (n+1)) := by
  dsimp only
  have hp := norm_pos h.pos
  have he (j : ℕ) (hj : n-1 ≤ j) :
      ‖peak u‖*‖mean w u (j+1)-mean w u j‖ < (peak u).im*‖mean w u n‖ := by
    have H := projected h hw hj
    rw [sigma,div_mul_eq_mul_div,lt_div_iff₀ hp] at H
    rwa [mul_comm]
  have hn := h.height
  have hn' : 1 ≤ n := by omega
  have hs : 0 < ‖peak u^n‖ := by rw [norm_pow]; positivity
  constructor
  · rw [← mul_assoc,← pow_succ',← mul_sub,norm_mul,norm_mul,pow_succ (peak u),norm_mul]
    linarith only [mul_lt_mul_of_pos_left (he n (by omega)) hs]
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hn',← mul_sub,norm_mul,norm_mul]
  have H := he (n-1) le_rfl
  rw [Nat.sub_add_cancel hn'] at H
  linarith only [mul_lt_mul_of_pos_left H hs]

end
end BalancedArrays.U24.Shell
