import Conjectures.BalancedArrays.U24Outer

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! The other lift. The minimum of the damping bound is controlled
by four endpoints of concave quadratics. -/

variable {a b d t : ℝ}

def piece (u a b c e q : ℝ) :=
  a+b*q+(8*u+48*u^3)*(q*(1-q/3))+24*u^2*(c+e*q)

def ends (u t : ℝ) :=
  t ≤ piece u 4 (-(5/2)) 2 (-2) 0 ∧
  t ≤ piece u 4 (-(5/2)) 2 (-2) (9/16) ∧
  t ≤ piece u (5/4) 0 (7/8) 0 (11/10) ∧
  t ≤ piece u (5/4) 0 (7/8) 0 (3/2)

lemma piece_min (hu : 0 < u) {A B D E : ℝ}
    (ha : a ≤ Q) (hb : Q ≤ b) (hab : a < b)
    (hl : t ≤ piece u A B D E a) (hr : t ≤ piece u A B D E b) :
    t ≤ piece u A B D E Q := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  have he := mul_nonneg (show 0 ≤ (8*u+48*u^3)*(b-a) by
    have := sub_pos.mpr hab; positivity) (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
  unfold piece at *
  linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr ha),he]

lemma ends_low (hu : 0 < u) (hu' : u ≤ 1/5) : ends u (8/10*jac u) := by
  unfold ends piece jac
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [hu',sq_nonneg u,pow_le_pow_left₀ hu.le hu' 2,pow_le_pow_left₀ hu.le hu' 3]

lemma ends_mid (hu : 1/5 ≤ u) (hu' : u ≤ 1) : ends u (1/2*jac u) := by
  have hp : 0 < u := by linarith
  unfold ends piece jac
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [hp,hu',sq_nonneg u,pow_pos hp 3,mul_le_mul_of_nonneg_right hu' (sq_nonneg u),
      mul_le_mul_of_nonneg_right hu hp.le]

lemma ends_high (hu : 1 ≤ u) (hu' : u ≤ 15/4) : ends u (228/1000*jac u) := by
  have hp : 0 < u := by linarith
  unfold ends piece jac
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [hp,hu',sq_nonneg u,pow_pos hp 3,mul_le_mul_of_nonneg_right hu' (sq_nonneg u),
      mul_le_mul_of_nonneg_right hu hp.le,sq_nonneg (u-2)]

lemma Rim.other (w : Rim C Q P H) (hu : 0 < u) (ht : ends u t) :
    t ≤ cost u (-C) Q P H := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht
  have hl : 4-5/2*Q ≤ 2*(1- -C-H) := by linarith [w.c2,w.hs.1,le_abs_self H]
  have hr : 5/4 ≤ 2*(1- -C-H) := by linarith [w.c0,w.hs.2,le_abs_self H]
  have hm := mul_le_mul_of_nonneg_left (show 1-5/4*Q ≤ C+H by
    linarith [w.c2,w.hs.1,neg_le_abs H]) w.eq.1
  unfold modeQ at hm
  have hq : 2-2*Q ≤ 1-modeQ Q*(-C-H) := by unfold modeQ; linarith only [hm,w.q0,sq_nonneg Q]
  have he : 7/8 ≤ 1-modeQ Q*(-C-H) := by unfold modeQ; linarith only [hm,sq_nonneg (Q-23/20)]
  have hb : Q*(1-Q/3) ≤ Q-P := by linarith [w.p]
  rcases le_total Q (9/16) with h|h
  · have hh := piece_min hu w.q0 h (by norm_num) h₁ h₂
    unfold piece at hh
    linarith only [hh,common hu hl hb hq le_rfl]
  rcases le_total Q (11/10) with h'|h'
  · have h₂' : t ≤ piece u 4 (-(5/2)) (7/8) 0 (9/16) := by
      unfold piece at *;linarith only [h₂]
    have h₃' : t ≤ piece u 4 (-(5/2)) (7/8) 0 (11/10) := by
      unfold piece at *;linarith only [h₃]
    have hh := piece_min hu h h' (by norm_num) h₂' h₃'
    unfold piece at hh
    linarith only [hh,common hu hl hb he le_rfl]
  have hh := piece_min hu h' w.q1 (by norm_num) h₃ h₄
  unfold piece at hh
  linarith only [hh,common hu hr hb he le_rfl]

lemma large_scale (h : Band n u) (hu : 1/5 ≤ u) : 27 ≤ n*slope u := by
  have hp := h.pos
  have hs : 1/3 ≤ slope u := by
    rw [slope,le_div_iff₀ (den_pos hp)]
    unfold den jac
    linarith only [hu,mul_le_mul_of_nonneg_right hu hp.le,pow_le_pow_left₀ (by norm_num) hu 2,pow_le_pow_left₀ (by norm_num) hu 3,
      pow_le_pow_left₀ (by norm_num) hu 4]
  have hh : (81:ℝ) ≤ n := by exact_mod_cast h.height
  exact le_trans (by norm_num : (27:ℝ) ≤ 81*(1/3)) (mul_le_mul hh hs (by norm_num) (by positivity))

lemma high_scale (hu : 1 ≤ u) : 6/10 ≤ slope u := by
  have hp : 0 < u := by linarith
  rw [slope,le_div_iff₀ (den_pos hp)]
  unfold den jac
  linarith only [hu,mul_le_mul_of_nonneg_right hu hp.le,mul_le_mul_of_nonneg_right hu (sq_nonneg u),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hp.le 3)]

end
end BalancedArrays.U24.Shell
