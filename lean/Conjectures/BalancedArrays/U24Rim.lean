import Conjectures.BalancedArrays.U24Center
import Conjectures.BalancedArrays.U24Angles

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! The sector Q ≤ 3/2, including both lifts and the part
outside the small ball. -/

variable {a b c : ℝ}

structure Rim (C Q P H : ℝ) : Prop where
  q0 : 0 ≤ Q
  q1 : Q ≤ 3/2
  c0 : 0 ≤ C
  c1 : C ≤ 1
  c2 : 1-Q ≤ C
  sphere : C^2+H^2 = 1-Q+P
  p : P ≤ Q^2/3
  ch : C^2 ≤ (1-Q/3)^3
  sh : H^2 ≤ (Q/3)^3

theorem rim (ha : |a| ≤ π/2) (hb : |b| ≤ π/2) (hc : |c| ≤ π/2)
    (hq : sine2 a b c ≤ 3/2) :
    Rim (cp a b c) (sine2 a b c) (pairs2 a b c) (sp a b c) := by
  obtain ⟨hl,hu,_⟩ := cp_bounds ha hb hc
  have he {t : ℝ} (ht : |t| ≤ π/2) : 1-sin t^2 ≤ cos t := by
    nlinarith [sin_sq_add_cos_sq t,cos_le_one t,cos_nonneg_of_mem_Icc (abs_le.mp ht)]
  have hh := mul_le_mul (cos_le_one a) (cos_le_one b) (cos_nonneg_of_mem_Icc (abs_le.mp hb))
    (by norm_num)
  refine ⟨?_,hq,hl,hu,?_,?_,?_,?_,?_⟩ <;> simp only [cp,sine2,len2,pairs2,sp]
  · positivity
  · linarith only [he ha,he hb,he hc,
      mul_nonneg (sub_nonneg.mpr (cos_le_one a)) (sub_nonneg.mpr (cos_le_one b)),
      mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (cos_le_one c))]
  · simp only [mul_pow,cos_sq'];ring
  · linarith only [sq_nonneg (sin a^2-sin b^2),sq_nonneg (sin b^2-sin c^2),sq_nonneg (sin c^2-sin a^2)]
  · have hh' := product3 (sq_nonneg (cos a)) (sq_nonneg (cos b)) (sq_nonneg (cos c))
    simp only [mul_pow,cos_sq'] at hh' ⊢
    linarith only [hh']
  linarith only [product3 (sq_nonneg (sin a)) (sq_nonneg (sin b)) (sq_nonneg (sin c))]

namespace Rim
variable (w : Rim C Q P H)
include w

lemma neg : Rim C Q P (-H) := by
  exact ⟨w.q0,w.q1,w.c0,w.c1,w.c2,by rw [neg_sq,w.sphere],w.p,w.ch,by rw [neg_sq];exact w.sh⟩

lemma eq : 0 ≤ modeQ Q ∧ modeQ Q ≤ 1 := by
  unfold modeQ
  exact ⟨by linarith [w.q1],by linarith [w.q0]⟩

lemma hs : |H| ≤ Q/4 ∧ |H| ≤ 3/8 := by
  have h : |H| ≤ Q/4 := by
    have := w.q0
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq_abs H,w.sh,mul_le_mul_of_nonneg_right w.q1 (sq_nonneg Q),sq_nonneg Q]
  exact ⟨h,by linarith [w.q1]⟩

lemma distance (hu : 0 < u) (c h : ℝ) {k : ℝ} (hk : 1 ≤ k)
    (hd : 2*((1-c)^2+h^2) ≤ k^2) :
    ‖lift u c Q h - 1‖/sigma u ≤ k := by
  rw [shift_eq hu,div_le_iff₀ (by positivity)]
  have hr : ‖4*ray u*((c:ℂ)-Complex.I*h-1)‖ ≤ 4*u*k := by
    have hk' : 0 < k := by linarith
    apply le_of_sq_le_sq _ (by positivity)
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [ray]
    linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg u)]
  have he : ‖6*ray u^2*((modeQ Q:ℂ)-1)‖ ≤ 12*u^2*k := by
    have hk' : 0 < k := by linarith
    apply le_of_sq_le_sq _ (by positivity)
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [ray,pow_two]
    have hh : (modeQ Q - 1)^2 ≤ k^2 := by nlinarith [w.eq.1,w.eq.2]
    linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg hu.le 4)]
  rw [point,peak,show (1+4*ray u*((c:ℂ)-Complex.I*h)+6*ray u^2*modeQ Q)-
      (1+4*ray u+6*ray u^2) =
      4*ray u*((c:ℂ)-Complex.I*h-1)+6*ray u^2*((modeQ Q:ℂ)-1) by ring]
  apply le_trans (norm_add_le _ _)
  linarith only [hr,he]

lemma plus_distance (hu : 0 < u) : ‖lift u C Q H - 1‖/sigma u ≤ 3/2 := by
  apply w.distance hu C H (by norm_num)
  linarith only [pow_le_pow_left₀ (by linarith [w.c1] : 0 ≤ 1-C)
    (show 1-C ≤ 1 by linarith [w.c0]) 2,w.sh,
    pow_le_pow_left₀ (by linarith [w.q0] : 0 ≤ Q/3) (show Q/3 ≤ 1/2 by linarith [w.q1]) 3]

lemma minus_distance (hu : 0 < u) : ‖lift u (-C) Q H - 1‖/sigma u ≤ 3 := by
  apply w.distance hu (-C) H (by norm_num)
  linarith only [pow_le_pow_left₀ (by linarith [w.c0] : 0 ≤ 1- -C)
    (show 1- -C ≤ 2 by linarith [w.c1]) 2,pow_le_pow_left₀ (abs_nonneg H) w.hs.2 2,sq_abs H]

lemma upper_sh (h : Q ≤ 114/100) : |H| ≤ 617/1000*(Q/3) := by
  have h₀ := w.q0
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [sq_abs H,w.sh,mul_le_mul_of_nonneg_right h (sq_nonneg Q),sq_nonneg Q]

lemma upper_ch (h : Q ≤ 114/100) : C ≤ 1-134/100*(Q/3) := by
  apply le_of_sq_le_sq _ (by linarith)
  have he := mul_nonneg (sub_nonneg.mpr h) w.q0
  linarith only [w.ch,w.q0,he,mul_nonneg (sq_nonneg (Q-114/100)) w.q0]

lemma big (h : 114/100 ≤ Q) : C+|H| ≤ 725/1000 := by
  have h₀ := w.q1
  have he := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₀)
  have hh : |H| ≤ 235/1000+ (Q/3-38/100) := by
    apply le_of_sq_le_sq _ (by linarith)
    linarith only [sq_abs H,w.sh,h,h₀,he,mul_nonneg he (sub_nonneg.mpr h)]
  have hc : C ≤ 49/100 - 113/100*(Q/3-38/100) := by
    apply le_of_sq_le_sq _ (by linarith)
    linarith only [w.ch,h,h₀,he,mul_nonneg he (sub_nonneg.mpr h₀)]
  linarith

lemma outside (hc : C ≤ 482/1000) : C+|H| ≤ 725/1000 := by
  rcases le_total Q (114/100) with h|h
  · linarith [w.upper_sh h]
  exact w.big h

lemma annular (hx : 0 ≤ x) (hx' : x ≤ 146/100) (hc : C ≤ 1-354/1000*x) :
    C+|H| ≤ 1-3/16*x := by
  rcases le_total Q (114/100) with h|h
  · rcases le_total Q (78/100*x) with h'|h' <;> linarith [w.upper_sh h,w.upper_ch h]
  linarith [w.big h]

end Rim

end
end BalancedArrays.U24.Shell
