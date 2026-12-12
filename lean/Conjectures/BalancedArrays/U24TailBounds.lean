import Conjectures.BalancedArrays.U24Minus

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! Explicit exponential tails, compared with inverse scaled volume. -/

variable {a b d k t : ℝ} {z : ℂ}

def tay (y : ℝ) := 1+y+y^2/2+y^3/6+y^4/24+y^5/120

lemma exp_small (ht : 0 ≤ t) (ha : 0 ≤ a)
    (h : 1 ≤ a*(tay (t/16))^16) : exp (-t) ≤ a := by
  have he := sum_le_exp_of_nonneg (by positivity : 0 ≤ t/16) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hh : tay (t/16) ≤ exp (t/16) := by unfold tay; linarith
  have hl := pow_le_pow_left₀ (by unfold tay; positivity) hh 16
  rw [← Real.exp_nat_mul,show (↑(16:ℕ):ℝ)*(t/16)=t by push_cast;ring] at hl
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left hl ha)

lemma scaled_exp (_hk : 0 < k) (ha : 0 < a) (ha' : a ≤ k^2)
    (hd : 0 < d) (hd' : 3 ≤ a*(2*d)) (hb : 0 ≤ b)
    (h : a^3 ≤ b^2 * (tay (d*a/16))^32) :
    k^3*exp (-(d*k^2)) ≤ b := by
  have hh : k^2 ≤ a*exp (2*d*(k^2-a)/3) := by
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (2*d*(k^2-a)/3)) ha.le,
      mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr ha')]
  have he := pow_le_pow_left₀ (sq_nonneg k) hh 3
  rw [mul_pow,← exp_nat_mul] at he
  have hx : (k^2)^3 * exp (2*d*a) ≤ a^3 * exp (2*d*k^2) := by
    have H := mul_le_mul_of_nonneg_right he (exp_pos (2*d*a)).le
    rw [mul_assoc (a^3),← exp_add,show (↑(3:ℕ):ℝ)*(2*d*(k^2-a)/3)+2*d*a=2*d*k^2 by push_cast;ring] at H
    exact H
  have ht := sum_le_exp_of_nonneg (by positivity : 0 ≤ d*a/16) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at ht
  have ht' : tay (d*a/16) ≤ exp (d*a/16) := by unfold tay;linarith
  have hl := pow_le_pow_left₀ (by unfold tay; positivity) ht' 32
  rw [← exp_nat_mul,show (↑(32:ℕ):ℝ)*(d*a/16)=2*d*a by push_cast; ring] at hl
  have h₀ := h.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
  apply le_of_sq_le_sq _ hb
  rw [mul_pow,← exp_nat_mul,show (↑(2:ℕ):ℝ)*(-(d*k^2))= -(2*d*k^2) by push_cast;ring,
    exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_right _ (exp_pos (2*d*a))
  rw [← pow_mul,show 3*2=2*3 by rfl,pow_mul]
  linarith only [hx,mul_le_mul_of_nonneg_right h₀ (exp_pos (2*d*k^2)).le]

lemma decay (h : Band n u) (hk' : k^2 = n*slope u) (hd : 0 ≤ d)
    (hs : C^2+H^2 = 1-Q+P) (hc : d*jac u ≤ cost u C Q P H) :
    ‖lift u C Q H‖ ≤ 1 ∧ ‖lift u C Q H‖^(n-1) ≤ exp (-(79/80*d*k^2)) := by
  have hu := h.pos
  have hn := h.height
  have hp := slope_pos hu
  have he : ‖lift u C Q H‖^2 ≤ 1-2*(slope u*d) := by
    rw [exact_norm hu hs]
    have hl : slope u*d ≤ 2*u*cost u C Q P H/den u := by
      rw [slope,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (den_pos hu)]
      linarith only [mul_le_mul_of_nonneg_left hc hu.le]
    linarith
  refine ⟨le_of_sq_le_sq (by linarith only [he,mul_nonneg hp.le hd]) (by norm_num),?_⟩
  apply le_trans (norm_step he)
  rw [exp_le_exp,hk',Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  have hi : (79:ℝ)/80*n ≤ (n:ℝ)-1 := by
    have : (81:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  linarith only [mul_le_mul_of_nonneg_right hi (mul_nonneg hp.le hd)]

lemma high_pow (hn : 81 ≤ n) :
    (n*(2/3:ℝ))^3*(7264/10000)^(n-1) ≤ (12/10000)^2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hh : (81:ℝ) ≤ n := by exact_mod_cast hn
    have ht : ((n:ℝ)+1)*(2/3) ≤ (82/81)*(n*(2/3)) := by linarith
    have he : (((n:ℝ)+1)*(2/3))^3*(7264/10000) ≤ (n*(2/3))^3 := by
      linarith only [pow_le_pow_left₀ (by positivity) ht 3,pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3]
    rw [Nat.cast_succ, Nat.succ_sub_one,show (7264/10000:ℝ)^n = 7264/10000*(7264/10000)^(n-1)
      by rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
    rw [← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right he (by positivity)) ih

lemma secondary (h : Band n u) (hk : 0 < k) (hk' : k^2 = n*slope u) (w : Rim C Q P H) :
    ‖lift u (-C) Q H‖ ≤ 1 ∧ k^3*‖lift u (-C) Q H‖^(n-1) ≤ 12/10000 := by
  have hu := h.pos
  have h₀ : (-C)^2+H^2 = 1-Q+P := by rw [neg_sq,w.sphere]
  have h₁ : 29/2 ≤ k^2 := by rw [hk'];exact h.bounds.1
  rcases le_total u (1/5) with ha|ha
  · have H := decay h hk' (by norm_num : (0:ℝ) ≤ 8/10) h₀ (w.other hu (ends_low hu ha))
    refine ⟨H.1,(mul_le_mul_of_nonneg_left H.2 (by positivity : 0 ≤ k^3)).trans ?_⟩
    exact scaled_exp hk (by norm_num) h₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num [tay])
  rcases le_total u 1 with hb|hb
  · have H := decay h hk' (by norm_num : (0:ℝ) ≤ 1/2) h₀ (w.other hu (ends_mid ha hb))
    have ht : 27 ≤ k^2 := by rw [hk'];exact large_scale h ha
    refine ⟨H.1,(mul_le_mul_of_nonneg_left H.2 (by positivity : 0 ≤ k^3)).trans ?_⟩
    exact scaled_exp hk (by norm_num) ht (by norm_num) (by norm_num) (by norm_num) (by norm_num [tay])
  have hd := w.other hu (ends_high hb h.hi)
  have he : 6/10*(228/1000) ≤ 2*u*cost u (-C) Q P H/den u := by
    apply le_trans (mul_le_mul_of_nonneg_right (high_scale hb) (by norm_num : (0:ℝ) ≤ 228/1000))
    rw [slope,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (den_pos hu)]
    linarith only [mul_le_mul_of_nonneg_left hd hu.le]
  have hl : ‖lift u (-C) Q H‖^2 ≤ 7264/10000 := by rw [exact_norm hu h₀];linarith
  refine ⟨le_of_sq_le_sq (by linarith) (by norm_num),?_⟩
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm (n-1) 2,pow_mul _ 2 (n-1),show 3*2=2*3 by rfl,pow_mul]
  apply le_trans _ (high_pow h.height)
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg k)
    (hk'.le.trans (mul_le_mul_of_nonneg_left (slope_lt hu).le (Nat.cast_nonneg _))) 3)
    (pow_le_pow_left₀ (sq_nonneg _) hl _) (by positivity) (by positivity)

end
end BalancedArrays.U24.Shell
