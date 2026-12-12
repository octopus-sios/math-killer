import Conjectures.BalancedArrays.U24Sample

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! The angular bounds for the inner part of the central cube. -/

variable {a b c : ℝ}

def len2 (a b c : ℝ) := a^2+b^2+c^2
def sine2 (a b c : ℝ) := len2 (sin a) (sin b) (sin c)
def pairs2 (a b c : ℝ) := sin a^2*sin b^2 + sin a^2*sin c^2 + sin b^2*sin c^2
def cp (a b c : ℝ) := cos a*cos b*cos c
def sp (a b c : ℝ) := sin a*sin b*sin c
def factor (x a b c : ℝ) := √27*|a*b*c|/x^3
def stretch (x a b c : ℝ) := sp a b c / factor x a b c

lemma product3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27*a*b*c ≤ (a+b+c)^3 := by
  have H := mul_nonneg (sq_nonneg (a+b-2*c)) (show 0 ≤ 4*(a+b)+c by positivity)
  linarith only [H,mul_nonneg hc (sq_nonneg (a-b))]

theorem cos_upper {t : ℝ} (ht : |t| ≤ π/2) : cos t ≤ exp (-(t^2/2)) := by
  let f (z : ℝ) := cos z * exp (z^2/2)
  have ant : AntitoneOn f (Set.Icc 0 (π/2)) := by
    have d (z : ℝ) : HasDerivAt f (-sin z * exp (z^2/2)+cos z * (exp (z^2/2)*z)) z := by
      have h : HasDerivAt (fun y : ℝ => y^2/2) z z := by
        convert ((hasDerivAt_id' z).pow 2).div_const 2 using 1
        norm_num
      exact (hasDerivAt_cos z).mul h.exp
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun z => (d z).continuousAt).continuousOn
      (fun z _ => (d z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [interior_Icc] at hz
    have h := (le_div_iff₀ (cos_pos_of_mem_Ioo
      (show z ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [hz.1,pi_pos],hz.2⟩))).mp
      (show z ≤ sin z/cos z by rw [← tan_eq_sin_div_cos]; exact le_tan hz.1.le hz.2)
    rw [(d z).deriv]
    linarith only [mul_le_mul_of_nonneg_right h (exp_pos (z^2/2)).le]
  have h := ant (Set.left_mem_Icc.mpr pi_div_two_pos.le) ⟨abs_nonneg t,ht⟩ (abs_nonneg t)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  simpa [f,sq_abs] using h

lemma cp_bounds (ha : |a| ≤ π/2) (hb : |b| ≤ π/2) (hc : |c| ≤ π/2) :
    0 ≤ cp a b c ∧ cp a b c ≤ 1 ∧ 2*(1-cp a b c) ≤ len2 a b c ∧
    cp a b c ≤ exp (-(len2 a b c/2)) := by
  have ha' := cos_nonneg_of_mem_Icc (abs_le.mp ha)
  have hb' := cos_nonneg_of_mem_Icc (abs_le.mp hb)
  have hc' := cos_nonneg_of_mem_Icc (abs_le.mp hc)
  have hh := mul_le_mul (cos_le_one a) (cos_le_one b) hb' (by norm_num)
  unfold cp len2
  refine ⟨by positivity, (mul_le_mul hh (cos_le_one c) hc' (by norm_num)).trans (by norm_num),?_,?_⟩
  · linarith only [one_sub_sq_div_two_le_cos (x:=a),one_sub_sq_div_two_le_cos (x:=b),
      one_sub_sq_div_two_le_cos (x:=c),
      mul_nonneg (sub_nonneg.mpr (cos_le_one a)) (sub_nonneg.mpr (cos_le_one b)),
      mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (cos_le_one c))]
  apply le_trans (mul_le_mul (mul_le_mul (cos_upper ha) (cos_upper hb) hb' (exp_pos _).le)
    (cos_upper hc) hc' (by positivity))
  rw [← exp_add,← exp_add]
  exact le_of_eq (by congr 1;ring)

lemma exp_cubic {q : ℝ} (h : 0 ≤ q) (h' : q ≤ 3/2) :
    q*(1-q/4+q^2/32) ≤ 2*(1-exp (-(q/2))) := by
  have H := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ q/2) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  have hh : 0 ≤ 1-q/2+q^2/8-q^3/64 := by
    linarith [sq_nonneg q,pow_le_pow_left₀ h h' 3]
  have he : exp (-(q/2)) ≤ 1-q/2+q^2/8-q^3/64 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left H hh,
      mul_le_mul_of_nonneg_right h' (pow_nonneg h 3),mul_le_mul_of_nonneg_right h' (pow_nonneg h 5),
      pow_nonneg h 3,pow_nonneg h 5]
  linarith

lemma sine_control {t : ℝ} :
    t^2-t^4/3 ≤ sin t^2 := by
  have h := abs_sub_sin_le t
  have h0 : |t+sin t| ≤ 2*|t| := by linarith [abs_add_le t (sin t),abs_sin_le_abs (x:=t)]
  have he := mul_le_mul h h0 (abs_nonneg _) (by positivity)
  rw [← abs_mul, show |t|^3 / 6 * (2*|t|) = t^4/3 by
    rw [show |t|^3 / 6 * (2*|t|) = (|t|^2)^2/3 by ring,sq_abs];ring] at he
  linarith [le_abs_self ((t-sin t)*(t+sin t))]

lemma sine_lower {q t : ℝ} (h : t^2 ≤ q) (hh : q ≤ 3/2) :
    t^2*mono q ≤ sin t^2 := by
  have he : |t| *(1-q/6) ≤ |sin t| := by
    linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg t),
      show |t|^3=|t| *t^2 by rw [pow_succ',sq_abs],
      abs_sub_abs_le_abs_sub t (sin t),abs_sub_sin_le t]
  have hm := pow_le_pow_left₀ (mul_nonneg (abs_nonneg t) (show 0 ≤ 1-q/6 by linarith)) he 2
  rwa [mul_pow,sq_abs,sq_abs] at hm

lemma sine_bounds (h : len2 a b c ≤ 3/2) :
    0 ≤ sine2 a b c ∧ sine2 a b c ≤ len2 a b c ∧
    len2 a b c*mono (len2 a b c) ≤ sine2 a b c ∧
    pairs2 a b c ≤ sine2 a b c^2/3 ∧
    len2 a b c*(1-4/9*len2 a b c) ≤ sine2 a b c-pairs2 a b c := by
  let q := len2 a b c
  have ha := sine_lower (show a^2 ≤ q by unfold q len2; nlinarith) h
  have hb := sine_lower (show b^2 ≤ q by unfold q len2; nlinarith) h
  have hc := sine_lower (show c^2 ≤ q by unfold q len2; nlinarith) h
  unfold q len2 at ha hb hc
  unfold pairs2 sine2 len2
  refine ⟨by positivity,by linarith [sin_sq_le_sq (x:=a),sin_sq_le_sq (x:=b),sin_sq_le_sq (x:=c)],
    by linarith only [ha,hb,hc],?_,?_⟩
  · linarith only [sq_nonneg (sin a^2-sin b^2),sq_nonneg (sin a^2-sin c^2),sq_nonneg (sin b^2-sin c^2)]
  have he (t v : ℝ) := mul_le_mul (sin_sq_le_sq (x:=t)) (sin_sq_le_sq (x:=v))
    (sq_nonneg _) (sq_nonneg _)
  linarith only [he a b,he a c,he b c,sine_control (t:=a),sine_control (t:=b),sine_control (t:=c),
    sq_nonneg (a^2-b^2),sq_nonneg (a^2-c^2),sq_nonneg (b^2-c^2)]

lemma sine_half {t : ℝ} (ht : |t| ≤ π/2) : |sin t| ≤ |t| *cos (t/2) := by
  have hc : 0 ≤ cos (t/2) := cos_nonneg_of_mem_Icc (by
    obtain ⟨l,r⟩ := abs_le.mp ht; constructor <;> linarith [pi_pos])
  have H := abs_sin_le_abs (x:=t/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at H
  rw [show sin t = 2*sin (t/2)*cos (t/2) by rw [← sin_two_mul]; ring_nf,
    abs_mul,abs_of_nonneg hc,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_right (by linarith) hc

lemma spin (ha : |a| ≤ π/2) (hb : |b| ≤ π/2) (hc : |c| ≤ π/2)
    (hx : 0 ≤ x) (hx' : x^2 = len2 a b c) (hh : x^2 ≤ 3/2) :
    0 ≤ factor x a b c ∧ factor x a b c ≤ 1 ∧
    |stretch x a b c| ≤ 385/2000*x^3*(1-x^2/10) ∧
    factor x a b c * stretch x a b c = sp a b c := by
  have hf : 0 ≤ factor x a b c := by unfold factor; positivity
  have hfac : factor x a b c ≤ 1 := by
    unfold factor
    rcases hx.eq_or_lt with h|h
    · simp [← h]
    rw [div_le_one (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by norm_num),sq_abs,← pow_mul,show 3*2=2*3 by rfl,pow_mul,hx']
    unfold len2
    linarith only [product3 (sq_nonneg a) (sq_nonneg b) (sq_nonneg c)]
  have d {v : ℝ} (hv : |v| ≤ π/2) : |v/2| ≤ π/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [pi_pos]
  have hs : |sp a b c| ≤ |a*b*c| * (1-x^2/10) := by
    have he := (cp_bounds (d ha) (d hb) (d hc)).2.2.2
    rw [show len2 (a/2) (b/2) (c/2)/2=x^2/8 by rw [hx'];unfold len2;ring] at he
    have hn : exp (-(x^2/8)) ≤ 1-x^2/10 := by
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (x^2/8))
        (show 0 ≤ 1-x^2/10 by linarith),mul_le_mul_of_nonneg_right hh (sq_nonneg x),sq_nonneg x]
    unfold sp
    rw [abs_mul,abs_mul]
    apply le_trans (mul_le_mul (mul_le_mul (sine_half ha) (sine_half hb) (abs_nonneg _)
      ((abs_nonneg _).trans (sine_half ha))) (sine_half hc) (abs_nonneg _)
        (mul_nonneg ((abs_nonneg _).trans (sine_half ha)) ((abs_nonneg _).trans (sine_half hb))))
    have he' := mul_le_mul_of_nonneg_left (he.trans hn) (abs_nonneg (a*b*c))
    rw [abs_mul,abs_mul] at he' ⊢
    unfold cp at he'
    linarith only [he']
  refine ⟨hf,hfac,?_,?_⟩
  · unfold stretch
    rw [abs_div,abs_of_nonneg hf]
    rcases hf.eq_or_lt with e|e
    · rw [← e,div_zero]
      exact mul_nonneg (by positivity) (by linarith)
    rw [div_le_iff₀ e]
    have hx0 : 0 < x := hx.lt_of_ne (by intro h; simp [factor,← h] at e)
    have H := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 27)
    have hh' : 1 ≤ 385/2000 * √27 := by nlinarith [sqrt_nonneg (27:ℝ)]
    apply hs.trans
    unfold factor
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh'
      (mul_nonneg (pow_nonneg hx 3) (mul_nonneg (abs_nonneg (a*b*c)) (show 0 ≤ 1-x^2/10 by linarith)))]
  · unfold stretch
    rcases hf.eq_or_lt with e|e
    · have h : a*b*c = 0 := by
        by_contra h
        have hx0 : 0 < x := hx.lt_of_ne (by
          intro h0
          unfold len2 at hx'
          have : a=0 := by nlinarith
          simp [this] at h)
        have h1 : 0 < factor x a b c := by unfold factor; positivity
        linarith
      rw [h,abs_zero,zero_mul] at hs
      simp [abs_nonpos_iff.mp hs]
    rw [mul_div_cancel₀ _ e.ne']

theorem window (ha : |a| ≤ π/2) (hb : |b| ≤ π/2) (hc : |c| ≤ π/2)
    (hx : 0 ≤ x) (hx' : x^2 = len2 a b c) (hh : x^2 ≤ 3/2) :
    Window x (cp a b c) (sine2 a b c) (pairs2 a b c) (factor x a b c) (stretch x a b c) := by
  obtain ⟨ca,cb,cc,cd⟩ := cp_bounds ha hb hc
  obtain ⟨qa,qb,qc,qd,qe⟩ := sine_bounds (hx' ▸ hh : len2 a b c ≤ 3/2)
  obtain ⟨sa,sb,sc,sd⟩ := spin ha hb hc hx hx' hh
  rw [← hx'] at cc cd qb qc qe
  refine ⟨hx,hh,ca,cb,cc,by linarith only [cd,exp_cubic (sq_nonneg x) hh],qa,qb,qc,qd,qe,sa,sb,sc,?_⟩
  rw [sd]
  simp only [cp,sp,sine2,pairs2,len2,mul_pow,cos_sq']
  ring

end
end BalancedArrays.U24.Shell
