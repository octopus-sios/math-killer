import Conjectures.BalancedArrays.U24Angles
import Conjectures.BalancedArrays.U24Center
import Mathlib.Analysis.Real.Pi.Bounds

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! The pointwise estimate on each radial cell. -/

variable {a b c : ℝ} {i : ℕ}

lemma price {z w : ℂ} {σ : ℝ} (h : 0 < σ)
    (ht : ‖z-1‖/σ+‖w‖/σ ≤ fall b) :
    ‖z+w-1‖/σ ≤ fall b ∧ ‖z-w-1‖/σ ≤ fall b := by
  rw [← add_div] at ht
  rw [add_sub_right_comm,sub_right_comm]
  exact ⟨le_trans (div_le_div_of_nonneg_right (norm_add_le _ _) h.le) ht,
    le_trans (div_le_div_of_nonneg_right (norm_sub_le _ _) h.le) ht⟩

namespace Window
variable (w : Window x C Q P s H)
include w

lemma centered (h : Band n u) (hr : r^2 = n*slope u*x^2)
    (ha : 0 ≤ a) (har : a ≤ r) (hrb : r ≤ b) (hb : b ≤ 19/10)
    (hz : ‖lift u C Q 0‖^n ≤ mass a b) :
    955/1000 ≤ ‖lift u C Q 0‖ ∧
    near b ≤ ‖lift u C Q 0‖^n ∧
    |tilt u+n*(lift u C Q 0).arg| ≤ width a b := by
  have hn := h.height
  have hn' : (81:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hr0 := ha.trans har
  have hy : r^2 ≤ 361/100 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_right h.bounds.1 (sq_nonneg x)
  rw [← hr] at h₁
  have hx : x^2 ≤ 1/4 := by linarith
  have hf : 1-r^2/n ≤ (lift u C Q 0).re := by
    rw [hr,mul_assoc,mul_div_cancel_left₀ _ hn0.ne']
    exact w.front h.pos
  have ha' := pow_le_pow_left₀ ha har 2
  have hb' := pow_le_pow_left₀ hr0 hrb 2
  have h₀ : 955/1000 ≤ (lift u C Q 0).re := by
    linarith only [hf,(div_le_iff₀ hn0).mpr (show r^2 ≤ 45/1000*n by linarith)]
  refine ⟨h₀.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)),?_,?_⟩
  · apply le_trans _ (norm_center hn (sq_nonneg _) hy hf)
    rw [near, exp_le_exp]; linarith
  obtain ⟨hk,hk'⟩ := skew_mem h.pos
  have hh := w.angle h.pos hx
  dsimp only at hh
  have hn₁ : 0 ≤ (n:ℝ)*slope u := mul_nonneg hn0.le (slope_pos h.pos).le
  have he : n*slope u*x^4 ≤ (r^2)^2*(2/29) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg r),congrArg (· * x^2) hr]
  have hl : ‖lift u C Q 0‖ ≤ 1 := by
    by_contra! h'
    have hm : mass a b ≤ 1 := by
      rw [mass,exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg (by nlinarith) (sq_nonneg a))
    exact (not_lt.mpr (hz.trans hm)) (one_lt_pow₀ h' (by omega))
  apply center_arg ha' hb' hy hk hk' h₀ hl
  · have := mul_nonneg (slope_pos h.pos).le hh.1
    rw [← lift_im h.pos] at this
    linarith
  · rw [lift_im h.pos]
    linarith only [mul_le_mul_of_nonneg_left hh.2.1 hn₁,he,congrArg (skew u * ·) hr,sq_nonneg (r^2)]
  rw [lift_im h.pos]
  linarith only [mul_le_mul_of_nonneg_left hh.2.2 hn₁,
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hk'),congrArg (skew u * ·) hr,
    mul_nonneg (sub_nonneg.mpr hk') (sq_nonneg (r^2))]

theorem local_score (h : Band n u) (hr : r^2 = n*slope u*x^2)
    (hi : i < 920) (har : left i ≤ r) (hrb : r ≤ right i) :
    2*lower i (s^2) ≤ score (tilt u) (sigma u) n
      (lift u C Q (s*H)) (lift u C Q (-(s*H))) := by
  obtain ⟨ha,hab,hb⟩ := radii hi
  obtain ⟨h₁,h₂⟩ := paired_norm h.pos w.sphere
  obtain ⟨h₃,h₄⟩ := split_lift u C Q (s*H)
  rw [h₃] at h₁
  rw [h₄] at h₂
  rw [h₃,h₄]
  have hr0 := ha.trans har
  obtain ⟨hp,hm,hz,ht⟩ := shell_decay h.height ha har hrb hb w.s0 w.s1
    h₁.le h₂.le (w.base h hr) (w.wing_bound h hr hr0)
  obtain ⟨hw,hd⟩ := w.radius h hr hr0 hrb
  obtain ⟨hd₁,hd₂⟩ := price (sigma_pos h.pos) hd
  unfold lower
  dsimp only
  split
  next e =>
    have hb' : right i ≤ 19/10 := by
      have hh : (i:ℝ) ≤ 379 := by exact_mod_cast (show i ≤ 379 by omega)
      unfold right; linarith
    obtain ⟨hc,hn,hp'⟩ := w.centered h hr ha har hrb hb' hz
    exact fine h.height ha hab hb' (sq_nonneg _) (by nlinarith [w.s0,w.s1]) hc hw hn hz hp' hd₁ hd₂ ht
  have hf : 0 ≤ fall (right i) := by
    have := ha.trans hab
    unfold fall; positivity
  apply le_trans _ (coarse h.height hp hm hd₁ hd₂)
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+fall (right i) by positivity)]

end Window

theorem ball_score (h : Band n u) (hx : 0 ≤ x) (hx' : x^2 = len2 a b c)
    (hr : r^2 = n*slope u*x^2) (hi : i < 920) (har : left i ≤ r) (hrb : r ≤ right i) :
    2*lower i (factor x a b c ^ 2) ≤ score (tilt u) (sigma u) n
      (lift u (cp a b c) (sine2 a b c) (sp a b c)) (lift u (cp a b c) (sine2 a b c) (-(sp a b c))) := by
  obtain ⟨ha,_,hb⟩ := radii hi
  have h₁ := mul_le_mul_of_nonneg_right h.bounds.1 (sq_nonneg x)
  have hh : x^2 ≤ 3/2 := by nlinarith [ha.trans har]
  have hs : len2 a b c ≤ 3/2 := hx' ▸ hh
  unfold len2 at hs
  have w := window (a:=a) (b:=b) (c:=c)
    (by nlinarith [pi_gt_three,sq_abs a]) (by nlinarith [pi_gt_three,sq_abs b])
    (by nlinarith [pi_gt_three,sq_abs c]) hx hx' hh
  have he := w.local_score h hr hi har hrb
  rw [(spin (a:=a) (b:=b) (c:=c)
    (by nlinarith [pi_gt_three,sq_abs a]) (by nlinarith [pi_gt_three,sq_abs b])
    (by nlinarith [pi_gt_three,sq_abs c]) hx hx' hh).2.2.2] at he
  exact he

end
end BalancedArrays.U24.Shell
