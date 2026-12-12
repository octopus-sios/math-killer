import Conjectures.ManickamMiklosSinghi.BernoulliOneSeventh

/-!
A fourth moment contraction for the disjoint-mask operator and its
consequence for deficits under conditioning on one Bernoulli bit.
-/
namespace ManickamMiklosSinghi.Bernoulli
open Finset
noncomputable section

private theorem fourth_scalar (p r a b : ℝ) (hp : 1/4 ≤ p)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (he : (1-p)*r = p) :
    (1-p)*((1-r)*a+r*b)^4 + p*a^4 ≤ ((1-p)*a^2+p*b^2)^2 := by
  have h0 : 0 ≤ 2*(1-r)*(1-2*r) := by
    exact mul_nonneg (by linarith) (by linarith)
  have h1 : 0 ≤ p-r^2 := by
    nlinarith only [hp,mul_nonneg (show 0 ≤ 1/2+r by linarith)
      (sub_nonneg.mpr hr')]
  have h2 : 0 ≤ r^2*(1-r) := mul_nonneg (sq_nonneg _) (by linarith)
  have h3 := add_nonneg (add_nonneg (mul_nonneg h0 (sq_nonneg a))
    (mul_nonneg h1 (sq_nonneg (a+b)))) (mul_nonneg h2 (sq_nonneg (b-a)))
  have hid : (1-p)*((1-r)*a+r*b)^4 + p*a^4 =
      a^4 + (1-p)*r*(4*a^3*(b-a)+6*r*a^2*(b-a)^2+4*r^2*a*(b-a)^3+r^3*(b-a)^4) := by
    ring
  rw [hid,he]
  linarith only [mul_nonneg (mul_nonneg (show 0 ≤ p by linarith) (sq_nonneg (b-a))) h3]

/-- At the last-band biases the noise from disjoint masking contracts
from the second to the fourth norm. -/
theorem mask_fourth {n} {p r : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (he : (1-p)*r = p) (g : Cube n → ℝ) :
    E p (fun v => (T r g v)^4) ≤ (E p (fun v => (g v)^2))^2 := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hq := sub_nonneg.mpr hp1
  induction n with
  | zero =>
    have h (v : Cube 0) : v = Fin.elim0 := funext fun i => i.elim0
    simp only [T,E_zero_cube,h (mask Fin.elim0 Fin.elim0),← pow_mul,
      show 2*2=4 by decide,le_refl]
  | succ n ih =>
    let g₀ := fun v : Cube n => g (Fin.cons false v)
    let g₁ := fun v : Cube n => g (Fin.cons true v)
    let A := T r g₀
    let B := T r g₁
    let X := E p (fun v => (g₀ v)^2)
    let Y := E p (fun v => (g₁ v)^2)
    have hA : E p (fun v => (A v)^4) ≤ X^2 := ih g₀
    have hB : E p (fun v => (B v)^4) ≤ Y^2 := ih g₁
    have hc : E p (fun v => (A v)^2*(B v)^2) ≤ X*Y := by
      have h := E_cs hp0 hp1 (fun v => (A v)^2) (fun v => (B v)^2)
      simp only [← pow_mul,show 2*2=4 by decide] at h
      have hY : 0 ≤ Y := E_nn hp0 hp1 fun _ => sq_nonneg _
      have hX : 0 ≤ X := E_nn hp0 hp1 fun _ => sq_nonneg _
      have hd := h.trans (mul_le_mul hA hB (E_nn hp0 hp1 fun _ => by positivity) (sq_nonneg _))
      rw [← mul_pow] at hd
      exact le_of_sq_le_sq hd (mul_nonneg hX hY)
    have hg : E p (fun v => (g v)^2) = (1-p)*X+p*Y := by
      simp only [E_succ (n:=n),E_add,E_mul]
      rfl
    rw [hg,E_succ]
    have aux (v : Cube n) :
        (1-p)*(T r g (Fin.cons false v))^4 + p*(T r g (Fin.cons true v))^4 ≤
        (1-p)^2*(A v)^4 + (2*(1-p)*p)*((A v)^2*(B v)^2) + p^2*(B v)^4 := by
      have h := fourth_scalar p r (A v) (B v) hp hr hr' he
      simp only [T_cons,Bool.not_false,Bool.not_true]
      change (1-p)*((1-r)*A v+r*B v)^4 + p*((1-r)*A v+r*A v)^4 ≤ _
      rw [show (1-r)*A v+r*A v = A v by ring]
      linarith only [h]
    apply (E_mono hp0 hp1 aux).trans
    simp only [E_add,E_mul]
    linarith only [mul_le_mul_of_nonneg_left hA (sq_nonneg (1-p)),
      mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hq) hp0),
      mul_le_mul_of_nonneg_left hB (sq_nonneg p)]

theorem mask_indicator {n} {p r : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (he : (1-p)*r = p)
    (F G : Cube n → Prop) [DecidablePred F] [DecidablePred G] :
    let f := fun a => ind (F a)
    let g := fun a => ind (G a)
    E p (fun a => f a*T r g a)^4 ≤ E p f ^ 3 * E p g ^ 2 := by
  intro f g
  let L := E p f
  let H := E p g
  let J := E p (fun a => f a*T r g a)
  let K := E p (fun a => f a*(T r g a)^2)
  have h0 : 0 ≤ p := by linarith
  have h1 : p ≤ 1 := by linarith
  have hL : 0 ≤ L := E_nn h0 h1 fun a => (ind_bounds (F a)).1
  have hf a : f a ^ 2 = f a := by
    by_cases h : F a <;> simp [f,ind,h]
  have hJ : J^2 ≤ L*K := by
    have h := E_cs h0 h1 f (fun a => f a*T r g a)
    have hfa (a) : f a*f a = f a := by rw [← sq,hf]
    simp only [← mul_assoc,mul_pow,hf,hfa] at h
    exact h
  have hK : K^2 ≤ L * H^2 := by
    have h := E_cs h0 h1 f (fun a => (T r g a)^2)
    simp only [hf,← pow_mul,show 2*2=4 by decide] at h
    have h4 := mask_fourth hp hp' hr hr' he g
    rw [show E p (fun a => g a ^ 2) = H from ind_sq p G] at h4
    exact h.trans (mul_le_mul_of_nonneg_left h4 hL)
  have h := pow_le_pow_left₀ (sq_nonneg J) hJ 2
  change J^4 ≤ L^3*H^2
  linarith only [h,mul_le_mul_of_nonneg_left hK (sq_nonneg L)]

/-- The nonpositive fourth cumulant in this auxiliary range gives a
uniform, if deliberately coarse, strictly positive tail probability. -/
theorem auxiliary_last {n} (w : Fin n → ℝ) {r : ℝ} (hr : 1/3 ≤ r) (hr' : r ≤ 1/2)
    (hn : ∃ i, 0 < w i) : 23/150 < win w r := by
  have h0 : 0 < r := by linarith
  have h1 : 0 < 1-r := by linarith
  have h2 : r ≤ 1 := by linarith
  have hs : 0 < W w 2 := by
    obtain ⟨i,hi⟩ := hn
    exact sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_pos hi⟩
  obtain ⟨hm,hv,hk⟩ := moments w r
  have hV : 0 < r*(1-r)*W w 2 := mul_pos (mul_pos h0 h1) hs
  have h := positive_moment_bound h0.le h2 (Z w r) hm (by rw [hv]; exact hV)
  rw [hv,hk] at h
  have hP : 0 ≤ win w r := (E_ind_bounds h0.le h2 (fun a => 0 < Z w r a)).1
  have hC : 1-6*(r*(1-r)) ≤ 0 := by
    nlinarith only [mul_le_mul hr (show 1/2 ≤ 1-r by linarith) (by norm_num) h0.le]
  have hw4 : 0 ≤ W w 4 := sum_nonneg fun _ _ => by positivity
  have hc := mul_nonpos_of_nonneg_of_nonpos hP (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0.le h1.le) hC) hw4)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (r*(1-r)*W w 2))
  unfold win at hc ⊢
  linarith only [h,hc]

theorem mask_deficit {n} (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) {p r : ℝ}
    (hp : 1/4 ≤ p) (hp' : p ≤ 1/3) (hr : 1/3 ≤ r) (hr' : r ≤ 1/2)
    (he : (1-p)*r = p) :
    let L := E p (fun a => ind (Z u p a ≤ -(1-p)))
    let H := E p (fun a => ind (p < Z u p a))
    0 < L → H ≤ r*L → (23/150)^4 ≤ r^2*L := by
  intro L H hL hh
  let f := fun a => ind (Z u p a ≤ -(1-p))
  let g := fun a => ind (p < Z u p a)
  let J := E p (fun a => f a*T r g a)
  have hp0 : 0 ≤ p := by linarith
  have hp1 : p < 1 := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hH : 0 ≤ H := (E_ind_bounds hp0 hp1.le (fun a => p < Z u p a)).1
  have hj : 23/150 * L ≤ J := by
    unfold L J
    rw [← E_mul]
    apply E_mono hp0 hp1.le
    intro a
    by_cases hl : Z u p a ≤ -(1-p)
    · have hpos := rest_exists u hu hp1 a hl
      have hw := auxiliary_last (rest u a) hr hr' hpos
      have ht : win (rest u a) r ≤ T r g a := by
        apply E_mono hr0 (by linarith)
        intro c
        by_cases hc : 0 < Z (rest u a) r c
        · have hb : p < Z u p (mask a c) := by
            rw [mask_center u he]
            nlinarith only [mul_le_mul_of_nonneg_left hl hr0,he,hc]
          simp [ind,hc,g,hb]
        · simpa only [g,ind,ite_eq_right hc] using (ind_bounds (p < Z u p (mask a c))).1
      simpa only [f,ind,ite_eq_left hl,mul_one,one_mul] using hw.le.trans ht
    · simp only [f,ind,ite_eq_right hl,mul_zero,zero_mul,le_refl]
  have hJ : J^4 ≤ L^3*H^2 := mask_indicator hp hp' hr0 hr' he
    (fun a => Z u p a ≤ -(1-p)) (fun a => p < Z u p a)
  have hU := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH hh 2) (pow_nonneg hL.le 3)
  have h := (pow_le_pow_left₀ (by positivity) hj 4).trans (hJ.trans hU)
  apply le_of_mul_le_mul_right _ (pow_pos hL 4)
  linarith only [h]

end
end ManickamMiklosSinghi.Bernoulli
