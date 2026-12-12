import Conjectures.BalancedArrays.U24Integral
import Conjectures.BalancedArrays.U24TailBounds

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! The principal and secondary scores on the entire sector. -/

variable {a b c k : ℝ}

lemma plus_far (h : Band n u) (hk : 0 < k) (hk' : k^2 = n*slope u) (w : Rim C Q P H)
    (hc : C ≤ 482/1000) (hq : 83/100 ≤ Q) :
    -(31/1000)/k^3 ≤ score (tilt u) (sigma u) n (lift u C Q H) (lift u C Q (-H)) / 2 := by
  have ha := w.outer h.pos hc hq
  have hb := w.neg.outer h.pos hc hq
  have h₁ := decay h hk' (by norm_num : (0:ℝ) ≤ 55/100) w.sphere ha.1
  have h₂ := decay h hk' (by norm_num : (0:ℝ) ≤ 55/100) w.neg.sphere hb.1
  have he := coarse (α:=tilt u) h.height h₁.1 h₂.1 (w.plus_distance h.pos) (w.neg.plus_distance h.pos)
  have ht : 29/2 ≤ k^2 := by rw [hk']; exact h.bounds.1
  have H0 : 0 ≤ k^3 := by positivity
  have hz : k^3 * exp (-(79/80*(55/100)*k^2)) ≤ 211/10000 :=
    scaled_exp hk (by norm_num) ht (by norm_num) (by norm_num) (by norm_num) (by norm_num [tay])
  have hw : k^3*(‖lift u C Q H‖^(n-1)+‖lift u C Q (-H)‖^(n-1)) ≤ 245/10000 := by
    rcases le_total u (1/5) with hu|hu
    · have h₃ : k^3 * exp (-(79/80*(68/100)*k^2)) ≤ 34/10000 :=
        scaled_exp hk (by norm_num) ht (by norm_num) (by norm_num) (by norm_num) (by norm_num [tay])
      rcases le_total H 0 with hs|hs
      · have hh := decay h hk' (by norm_num : (0:ℝ) ≤ 68/100) w.sphere (ha.2 hs hu)
        linarith only [mul_le_mul_of_nonneg_left hh.2 H0,mul_le_mul_of_nonneg_left h₂.2 H0,hz,h₃]
      have hh := decay h hk' (by norm_num : (0:ℝ) ≤ 68/100) w.neg.sphere (hb.2 (by linarith) hu)
      linarith only [mul_le_mul_of_nonneg_left hh.2 H0,mul_le_mul_of_nonneg_left h₁.2 H0,hz,h₃]
    have hl : 27 ≤ k^2 := by rw [hk']; exact large_scale h hu
    have h₃ : k^3 * exp (-(79/80*(55/100)*k^2)) ≤ 34/10000 :=
      scaled_exp hk (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num [tay])
    linarith only [mul_le_mul_of_nonneg_left h₁.2 H0,mul_le_mul_of_nonneg_left h₂.2 H0,h₃]
  rw [div_le_iff₀ (by positivity)]
  linarith only [hw,mul_le_mul_of_nonneg_left he H0]

lemma plus_mid (h : Band n u) (hk' : k^2 = n*slope u) (w : Rim C Q P H)
    (hx : 0 ≤ x) (hx' : x ≤ 146/100) (hc : C ≤ exp (-(x/2))) (hq : x*mono x ≤ Q) :
    -(5/2)*exp (-(37/100*(x*k^2))) ≤
      score (tilt u) (sigma u) n (lift u C Q H) (lift u C Q (-H)) / 2 := by
  have h₁ := decay h hk' (by positivity) w.sphere (w.middle h.pos hx hx' hc hq)
  have h₂ := decay h hk' (by positivity) w.neg.sphere (w.neg.middle h.pos hx hx' hc hq)
  have he := coarse (α:=tilt u) h.height h₁.1 h₂.1 (w.plus_distance h.pos) (w.neg.plus_distance h.pos)
  have hh : exp (-(79/80*(3/8*x)*k^2)) ≤ exp (-(37/100*(x*k^2))) := by
    rw [exp_le_exp]; linarith only [mul_nonneg hx (sq_nonneg k)]
  linarith only [he,h₁.2,h₂.2,hh]

def other (n : ℕ) (u : ℝ) (v : Space) :=
  let C := cp (v 0) (v 1) (v 2)
  let Q := sine2 (v 0) (v 1) (v 2)
  let H := sp (v 0) (v 1) (v 2)
  score (tilt u) (sigma u) n (lift u (-C) Q H) (lift u (-C) Q (-H)) / 2

def InSector (v : Space) := |v 0| ≤ π/2 ∧ |v 1| ≤ π/2 ∧ |v 2| ≤ π/2 ∧
  sine2 (v 0) (v 1) (v 2) ≤ 3/2

variable {v : Space}

lemma other_cost (h : Band n u) (hk : 0 < k) (hk' : k^2 = n*slope u) (hv : InSector v) :
    -(5/1000)/k^3 ≤ other n u v := by
  obtain ⟨ha,hb,hc,hq⟩ := hv
  have w := rim ha hb hc hq
  have h₁ := secondary h hk hk' w
  have h₂ := secondary h hk hk' w.neg
  have he := coarse (α:=tilt u) h.height h₁.1 h₂.1 (w.minus_distance h.pos) (w.neg.minus_distance h.pos)
  rw [div_le_iff₀ (by positivity)]
  unfold other
  dsimp only
  linarith only [h₁.2,h₂.2,mul_le_mul_of_nonneg_left he (show 0 ≤ k^3 by positivity)]

lemma central_cost (h : Band n u) (hk : 0 < k) (hk' : k^2 = n*slope u) (hv : InSector v) :
    -(31/1000)/k^3-5/2*exp (-(37/100*(‖v‖*k)^2)) ≤ central n u v := by
  obtain ⟨ha,hb,hc,hq⟩ := hv
  have w := rim ha hb hc hq
  have he := (cp_bounds ha hb hc).2.2.2
  rw [mul_pow,length_sq]
  rcases le_total (len2 (v 0) (v 1) (v 2)) (146/100) with hr|hr
  · have hh := (sine_bounds (show len2 (v 0) (v 1) (v 2) ≤ 3/2 by linarith)).2.2.1
    apply le_trans _ (plus_mid h hk' w (by unfold len2; positivity) hr he hh)
    rw [neg_div]
    linarith only [show 0 ≤ 31/1000/k^3 by positivity]
  have hl := he.trans ((exp_le_exp.mpr (by linarith)).trans at_limit)
  apply le_trans _ (plus_far h hk hk' w hl (sine_far ha hb hc hr))
  exact sub_le_self _ (by positivity)

end
end BalancedArrays.U24.Shell
