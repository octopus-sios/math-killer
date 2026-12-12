import Conjectures.BalancedArrays.U24Scale
import Conjectures.BalancedArrays.U24Decay

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! Normalized symbols, and damping before exponentiation. The numerator
of the squared-modulus defect is affine in the sine product if its
square has already been eliminated via the cosine product. -/

def modeQ (Q : ℝ) := 1-2*Q/3
def lift (u C Q H : ℝ) := point u (modeQ Q) C H / peak u
def sigma (u : ℝ) := (peak u).im / ‖peak u‖

theorem peak_norm (u : ℝ) : ‖peak u‖^2 = den u := by rw [peak_sq]; unfold den; ring

theorem norm_pos (hu : 0 < u) : 0 < ‖peak u‖ := by
  nlinarith [norm_nonneg (peak u),peak_norm u,den_pos hu]

theorem sigma_pos (hu : 0 < u) : 0 < sigma u := by
  rw [sigma,peak_im]; exact div_pos (by positivity) (norm_pos hu)

def cost (u C Q P H : ℝ) :=
  2*(1-C-H)+8*u*(Q-P)+24*u^2*(1-modeQ Q*(C-H))+48*u^3*Q*(1-Q/3)

def dBase (u C Q P : ℝ) := 2*u*cost u C Q P 0/den u
def dShift (u Q H : ℝ) := 2*u*((24*u^2*modeQ Q-2)*H)/den u

theorem exact_norm (hu : 0 < u) (h : C^2+H^2 = 1-Q+P) :
    ‖lift u C Q H‖^2 = 1-2*(2*u*cost u C Q P H/den u) := by
  rw [lift,norm_div,div_pow,peak_norm,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  have hD := den_pos hu
  field_simp
  simp [point,ray,pow_two]
  unfold den cost modeQ
  linear_combination 32*u^2*h

theorem paired_norm (hu : 0 < u) (h : C^2+(s*H)^2 = 1-Q+P) :
    ‖lift u C Q (s*H)‖^2 = 1-2*(dBase u C Q P + s*dShift u Q H) ∧
    ‖lift u C Q (-(s*H))‖^2 = 1-2*(dBase u C Q P - s*dShift u Q H) := by
  rw [exact_norm hu h,exact_norm hu (show C^2+(-(s*H))^2 = 1-Q+P by rw [neg_sq,h])]
  unfold cost dBase dShift cost
  constructor <;> ring

/-- Conditions inside the main ball. The sine product has been
factored as s*H; s² will be integrated by rotations. -/
structure Window (x C Q P s H : ℝ) : Prop where
  x0 : 0 ≤ x
  short : x^2 ≤ 3/2
  c0 : 0 ≤ C
  c1 : C ≤ 1
  cmin : 2*(1-C) ≤ x^2
  cmax : x^2*(1-x^2/4+(x^2)^2/32) ≤ 2*(1-C)
  q0 : 0 ≤ Q
  q1 : Q ≤ x^2
  qmin : x^2*mono (x^2) ≤ Q
  p1 : P ≤ Q^2/3
  p2 : x^2*(1-4/9*x^2) ≤ Q-P
  s0 : 0 ≤ s
  s1 : s ≤ 1
  h1 : |H| ≤ 385/2000*x^3*(1-x^2/10)
  sphere : C^2+(s*H)^2 = 1-Q+P

namespace Window
variable (w : Window x C Q P s H)
include w

theorem qm : x^2*(1-x^2/3) ≤ Q := by
  have h := w.qmin
  unfold mono at h
  linarith only [h,sq_nonneg (x^2),pow_nonneg w.x0 6]

theorem cm : x^2*(1-x^2/4) ≤ 2*(1-C) := by
  linarith only [w.cmax,pow_nonneg w.x0 6]

theorem hh : |H| ≤ 385/2000*x^3 := by
  linarith only [w.h1,pow_nonneg w.x0 5]

theorem eq : 0 ≤ modeQ Q ∧ modeQ Q ≤ 1 ∧ 1-2*x^2/3 ≤ modeQ Q := by
  unfold modeQ
  exact ⟨by linarith [w.q1,w.short],by linarith [w.q0],by linarith [w.q1]⟩

theorem base (h : Band n u) (hr : r^2 = n*slope u*x^2) :
    slow (r^2)*r^2 ≤ n*dBase u C Q P := by
  have hq : x^2*(1-2/3*x^2) ≤ Q*(1-Q/3) := by
    linarith only [w.qm,pow_le_pow_left₀ w.q0 w.q1 2]
  have he : x^2*(1-7/12*x^2) ≤ 6/7*(1-modeQ Q*C) := by
    have H := mul_le_mul w.cm w.eq.2.2 (by linarith [w.short]) (by linarith [w.c1])
    have hn : 1-modeQ Q*C = (1-C)*modeQ Q+2*Q/3 := by unfold modeQ; ring
    linarith only [hn,H,w.qm,pow_nonneg w.x0 6]
  have hu := h.pos
  have H : jac u*x^2-mix u*x^4 ≤ cost u C Q P 0 := by
    unfold cost jac mix
    linarith only [w.cm,mul_le_mul_of_nonneg_left w.p2 hu.le,
      mul_le_mul_of_nonneg_left he (sq_nonneg u),mul_le_mul_of_nonneg_left hq (pow_nonneg hu.le 3)]
  have hd : slope u*(x^2 - n*slope u/40*x^4) ≤ dBase u C Q P := by
    have hh := mul_le_mul_of_nonneg_right h.bounds.2 (sq_nonneg (x^2))
    unfold slope at hh
    unfold dBase
    rw [slope,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (den_pos hu)]
    apply le_trans _ (mul_le_mul_of_nonneg_left H (by positivity))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity)
  unfold slow
  rw [hr]
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)]

theorem side (h : Band n u) (hr : r^2 = n*slope u*x^2) (hr0 : 0 ≤ r)
    {t : ℝ} (ht : |t| ≤ |H|) : n*slope u*x^2*fast r ≤ n*(2*u*cost u C Q P t/den u) := by
  have h₀ := w.x0
  have hm := minor_le h₀ hr0 (by rw [hr]; exact mul_le_mul_of_nonneg_right h.bounds.1 (sq_nonneg _))
  have h₁ : x^2*fast r ≤ 2*(1-C-t) := by
    linarith only [mul_le_mul_of_nonneg_left (hm.trans (single_bound h₀)) (sq_nonneg x),
      (le_abs_self t).trans (ht.trans w.h1),w.cmax]
  have h₂ : x^2*fast r ≤ Q*(1-Q/3) := by
    have H := mul_nonneg (sub_nonneg.mpr w.qmin)
      (show 0 ≤ 1-(Q+x^2*mono (x^2))/3 by linarith [w.qmin,w.q1,w.short])
    linarith only [H,mul_le_mul_of_nonneg_left (hm.trans (double_bound h₀ w.short)) (sq_nonneg x)]
  have h₃ : x^2*fast r ≤ 6/7*(1-modeQ Q*(C-t)) := by
    have hh : 0 ≤ 1-x^2/4-385/1000*x := by nlinarith [w.short]
    have H := mul_le_mul (show x^2*(1-x^2/4-385/1000*x)/2 ≤ 1-C+t by
      linarith only [w.cm,(abs_le.mp (ht.trans w.hh)).1]) w.eq.2.2
      (by linarith [w.short]) (by nlinarith only [hh,sq_nonneg x,mul_nonneg (sq_nonneg x) hh,
        w.cm,(abs_le.mp (ht.trans w.hh)).1])
    have hn : 1-modeQ Q*(C-t) = (1-C+t)*modeQ Q+2*Q/3 := by unfold modeQ; ring
    linarith only [hn,H,w.qmin,mul_le_mul_of_nonneg_left (hm.trans (cross_bound h₀)) (sq_nonneg x)]
  have hu := h.pos
  have H : jac u*x^2*fast r ≤ cost u C Q P t := by
    unfold cost jac
    linarith only [h₁,mul_le_mul_of_nonneg_left (show x^2*fast r ≤ Q-P by linarith [w.p1]) hu.le,
      mul_le_mul_of_nonneg_left h₃ (sq_nonneg u),mul_le_mul_of_nonneg_left h₂ (pow_nonneg hu.le 3)]
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  rw [slope,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (den_pos hu)]
  linarith only [mul_le_mul_of_nonneg_left H hu.le]

theorem wing_bound (h : Band n u) (hr : r^2 = n*slope u*x^2) (hr0 : 0 ≤ r) :
    fast r*r^2 ≤ n*(dBase u C Q P-|dShift u Q H|) := by
  rw [mul_comm,hr]
  rcases le_total 0 (dShift u Q H) with e|e
  · rw [abs_of_nonneg e]
    apply le_trans (w.side h hr hr0 (t:= -H) (by rw [abs_neg]))
    unfold dBase dShift cost
    exact le_of_eq (by ring)
  rw [abs_of_nonpos e,sub_neg_eq_add]
  apply le_trans (w.side h hr hr0 (t:=H) le_rfl)
  unfold dBase dShift cost
  exact le_of_eq (by ring)

end Window

end
end BalancedArrays.U24.Shell
