import Conjectures.ManickamMiklosSinghi.SteinComparison

/-! Even moments of the negative part, by the same finite-difference
identity as in the diffuse regime. No normal approximation is needed. -/
namespace ManickamMiklosSinghi.Stein
open Finset Bernoulli
noncomputable section

theorem compare_weak {n} (p b : ℝ) (hp : 0 < p) (hq : p < 1)
    (F G : ℝ → ℝ) (test : ∀ x a : ℝ, 0 < a → a ≤ b →
      a*((1-p)*G x+p*G (x+a)) ≤ F (x+a)-F x)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ b) (t : ℝ) :
    0 ≤ gap p w t F G := by
  by_cases hn : ∃ i, 0 < w i
  · have hV : 0 < p*(1-p)*W w 2 := by
      obtain ⟨i,hi⟩ := hn
      exact mul_pos (mul_pos hp (sub_pos.mpr hq))
        (sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_pos hi⟩)
    by_contra! hneg
    let d := -(gap p w t F G)/(p*(1-p)*W w 2)
    have hd : 0 < d := div_pos (neg_pos.mpr hneg) hV
    have h := (compare p b hp hq F (fun y => G y - d) (by
      intro x a ha hb
      linarith only [test x a ha hb,mul_pos ha hd]) w hw t).2 hn
    have he (z : ℝ) : term (p*(1-p)*W w 2) z t F (fun y => G y-d) =
        term (p*(1-p)*W w 2) z t F G + d*(p*(1-p)*W w 2) := by
      unfold term; ring
    simp only [gap,he,E_add,E_const] at h
    change 0 < gap p w t F G + d*(p*(1-p)*W w 2) at h
    rw [show d*(p*(1-p)*W w 2) = -gap p w t F G from div_mul_cancel₀ _ hV.ne',
      add_neg_cancel] at h
    exact lt_irrefl _ h
  · push Not at hn
    have hw' : ∀ i,w i = 0 := fun i => le_antisymm (hn i) (hw i).1
    simp [gap,term,Z,W,hw',E_const]

private theorem trapezoid (k : ℕ) {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    x^(2*k+1)-y^(2*k+1) ≤
      (x-y)*((2*(k:ℝ)+1)/2)*(x^(2*k)+y^(2*k)) := by
  have hx := hy.trans hxy
  induction k with
  | zero => norm_num; linarith
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (mul_nonneg hx hy)
    have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ (2*(k:ℝ)+1)/2 by positivity))
      (mul_nonneg (sub_nonneg.mpr hxy)
        (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy (2*k+1))))
    rw [show 2*(k+1) = 2*k+2 by omega]
    push_cast
    simp only [pow_add] at h1 h2 ⊢
    linarith only [h1,h2]

def minus (x : ℝ) := max (-x) 0

def lowerMoment {n} (p : ℝ) (w : Fin n → ℝ) (k : ℕ) :=
  E p (fun v => minus (Z w p v)^(2*k))

theorem lowerMoment_succ {n} (w : Fin n → ℝ) (hw : ∀ i,0 ≤ w i)
    {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/2) (k : ℕ) :
    lowerMoment p w (k+1) ≤
      (p*(1-p)*W w 2*(2*(k:ℝ)+1))*lowerMoment p w k := by
  let F x := minus x ^ (2*k+1)
  let G x := -(2*(k:ℝ)+1) * minus x ^ (2*k)
  have test (x a : ℝ) (ha : 0 < a) (_ : a ≤ ∑ i,w i) :
      a*((1-p)*G x+p*G (x+a)) ≤ F (x+a)-F x := by
    have h0 : 0 ≤ minus (x+a) := le_max_right _ _
    have h1 : minus (x+a) ≤ minus x :=
      max_le_max (by linarith) le_rfl
    have h2 : minus x - minus (x+a) ≤ a := by
      have hh : -(x+a) ≤ minus (x+a) := le_max_left _ _
      rw [sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)
    have h := (trapezoid k h0 h1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (2*(k:ℝ)+1)/2))
      (add_nonneg (pow_nonneg (h0.trans h1) _) (pow_nonneg h0 _)))
    have hh := mul_nonneg (mul_nonneg (mul_nonneg ha.le
      (show 0 ≤ 2*(k:ℝ)+1 by positivity)) (sub_nonneg.mpr hu))
      (sub_nonneg.mpr (pow_le_pow_left₀ h0 h1 (2*k)))
    unfold F G
    linarith only [h,hh]
  have h := compare_weak p _ hp (by linarith) F G test w
    (fun i => ⟨hw _,single_le_sum (f:=w) (fun j _ => hw j) (mem_univ i)⟩) 0
  have he (z : ℝ) : term (p*(1-p)*W w 2) z 0 F G =
      (p*(1-p)*W w 2*(2*(k:ℝ)+1))*minus z^(2*k) - minus z^(2*(k+1)) := by
    unfold term F G
    rw [zero_add]
    rcases le_total z 0 with hz|hz
    · simp only [minus,max_eq_left (neg_nonneg.mpr hz),show 2*(k+1) = 2*k+2 by omega,pow_add]
      ring
    · rw [show minus z = 0 from max_eq_right (neg_nonpos.mpr hz)]
      rw [zero_pow (by omega : 2*k+1 ≠ 0),zero_pow (by omega : 2*(k+1) ≠ 0)]
      ring
  simp only [gap,he,E_sub,E_mul] at h
  exact sub_nonneg.mp h

def oddProduct : ℕ → ℝ
  | 0 => 1
  | k+1 => (2*k+1)*oddProduct k

/-- All even moments of the negative part are bounded by the even
moments of a centered normal of the same variance. -/
theorem lowerMoment_le {n} (w : Fin n → ℝ) (hw : ∀ i,0 ≤ w i)
    {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/2) (k : ℕ) :
    lowerMoment p w k ≤ oddProduct k * (p*(1-p)*W w 2)^k := by
  induction k with
  | zero => simp [lowerMoment,E_const,oddProduct]
  | succ k ih =>
    apply (lowerMoment_succ w hw hp hu k).trans
    have hV : 0 ≤ p*(1-p)*W w 2 := mul_nonneg (mul_nonneg hp.le (by linarith))
      (sum_nonneg fun _ _ => sq_nonneg _)
    apply (mul_le_mul_of_nonneg_left ih (mul_nonneg hV (by positivity))).trans_eq
    rw [oddProduct,pow_succ]
    ring

theorem lower_small {n} (w : Fin n → ℝ) (hw : ∀ i,0 ≤ w i)
    {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/3) (hv : p*(1-p)*W w 2 ≤ 4/121) :
    E p (fun a => ind (Z w p a ≤ -(1-p))) < 1/500 := by
  have h (a : Cube n) : (2/3:ℝ)^12 * ind (Z w p a ≤ -(1-p)) ≤ minus (Z w p a) ^ (2*6) := by
    by_cases h : Z w p a ≤ -(1-p)
    · rw [ind,ite_eq_left h,mul_one]
      exact pow_le_pow_left₀ (by norm_num)
        (le_trans (show 2/3 ≤ -Z w p a by linarith) (le_max_left _ _)) 12
    · rw [ind,ite_eq_right h,mul_zero]
      exact pow_nonneg (le_max_right _ _) _
  have hV : 0 ≤ p*(1-p)*W w 2 := mul_nonneg (mul_nonneg hp.le (by linarith))
    (sum_nonneg fun _ _ => sq_nonneg _)
  have he := (E_mono hp.le (by linarith) h).trans (lowerMoment_le w hw hp (by linarith) 6)
  rw [E_mul,show oddProduct 6 = 10395 by norm_num [oddProduct]] at he
  linarith only [he,pow_le_pow_left₀ hV hv 6]

end
end ManickamMiklosSinghi.Stein
