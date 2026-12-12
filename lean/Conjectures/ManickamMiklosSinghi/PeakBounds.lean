import Conjectures.ManickamMiklosSinghi.MaskFourth
import Conjectures.ManickamMiklosSinghi.NegativeMoments
import Conjectures.ManickamMiklosSinghi.SteinTail

/-! A large exceptional summand: if one site is at least 11/2 times
the standard deviation of the rest, the disjoint-mask contraction
rules out a deficit. -/
namespace ManickamMiklosSinghi
open Finset Bernoulli
noncomputable section

theorem win_of_rare_loss {n} (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    {p : ℝ} (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (hloss : E p (fun a => ind (Z u p a ≤ -(1-p))) < 1/500)
    (ht : p < (∑ i,u i)*(1-p)) : p < win (Fin.cons 1 u) p := by
  let r := p/(1-p)
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1-p := by linarith
  have hr : 1/3 ≤ r := (le_div_iff₀ hq).mpr (by linarith)
  have hr' : r ≤ 1/2 := (div_le_iff₀ hq).mpr (by linarith)
  have he : (1-p)*r = p := mul_div_cancel₀ _ hq.ne'
  let L := E p (fun a => ind (Z u p a ≤ -(1-p)))
  let H := E p (fun a => ind (p < Z u p a))
  have hL0 : 0 ≤ L := E_nn hp0.le (by linarith) fun _ => (ind_bounds _).1
  have hH : r*L < H := by
    rcases hL0.eq_or_lt with hl|hl
    · rw [← hl,mul_zero]
      have hall : p < Z u p (fun _ => true) := by simpa [Z,atom,sum_mul] using ht
      apply sum_pos'
      · intro a _
        exact mul_nonneg (mass_nn hp0.le (by linarith) _) (ind_bounds _).1
      · refine ⟨fun _ => true, mem_univ _,?_⟩
        simp only [ind,ite_eq_left hall,mul_one]
        exact prod_pos (fun i _ => by simp [hp0])
    · by_contra! h
      have hmask := mask_deficit u hu hp hp' hr hr' he hl h
      have hs : L < 1/500 := hloss
      have hsq := pow_le_pow_left₀ (show 0 ≤ r by linarith) hr' 2
      change (23/150:ℝ)^4 ≤ r^2*L at hmask
      linarith only [hmask,mul_le_mul hsq hs.le hl.le (by norm_num)]
  rw [win_split]
  change p < p*(1-L)+(1-p)*H
  have h := mul_lt_mul_of_pos_left hH hq
  rw [← mul_assoc,he] at h
  linarith

/-- In particular, covers the regime where the loss event on hitting
the largest site may be arbitrarily rare. -/
theorem bernoulli_large_peak {m} (w : Fin m → ℝ) {p : ℝ} (hp : 1/4 ≤ p) (hu : p ≤ 1/3)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i = 1)
    (i : Fin m) (hi : 0 < w i) (hc : w i ≤ p)
    (hd : 11/2 * residualSD w p i ≤ w i) :
    p < strictExceedance w p := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := Equiv.swap (0 : Fin (n+1)) i
    have he : e 0 = i := Equiv.swap_apply_left _ _
    let v := fun j : Fin n => w (e j.succ)
    let u := fun j : Fin n => v j/w i
    have hv (j : Fin n) : 0 ≤ u j := div_nonneg (hw _) hi.le
    have hW : W w 2-(w i)^2 = W v 2 := by
      unfold W
      rw [← Equiv.sum_comp e (fun j => w j ^ 2),Fin.sum_univ_succ,he]
      unfold v
      ring
    have hsd : (residualSD w p i)^2 = p*(1-p)*W v 2 := by
      unfold residualSD
      rw [hW,Real.sq_sqrt (mul_nonneg (mul_nonneg (by linarith : 0 ≤ p) (by linarith))
        (show 0 ≤ W v 2 from sum_nonneg fun _ _ => sq_nonneg _))]
    have hlow : p*(1-p)*W u 2 ≤ 4/121 := by
      have h0 : 0 ≤ residualSD w p i := Real.sqrt_nonneg _
      have h := pow_le_pow_left₀ (by positivity) hd 2
      have hU : W u 2 = W v 2/(w i)^2 := by simp [W,u,div_pow,sum_div]
      rw [hU,← mul_div_assoc,← hsd,div_le_iff₀ (sq_pos_of_pos hi)]
      linarith only [h]
    have hsum : (∑ j,u j) = (1-w i)/w i := by
      have heq : ∑ j,w (e j) = 1 := (Equiv.sum_comp e w).trans hs
      rw [Fin.sum_univ_succ,he] at heq
      unfold u v
      rw [← sum_div,show (∑ j : Fin n, w (e j.succ)) = 1-w i by linarith]
    have ht : p < (∑ j,u j)*(1-p) := by
      rw [hsum,div_mul_eq_mul_div,lt_div_iff₀ hi]
      linarith
    have hm : (fun j => w (e j)/w i) = Fin.cons (1 : ℝ) u := by
      funext j
      refine Fin.cases ?_ (fun _ => rfl) j
      simp [he,hi.ne']
    rw [Small.eq_win _ _ hs,← win_perm w p e,← win_div _ _ _ hi,hm]
    exact win_of_rare_loss u hv hp hu (Stein.lower_small u hv (by linarith) hu hlow) ht

/-- Only peak configurations remain after the two Stein bounds and the
seven-site test. The hypothesis here is an explicit outstanding input. -/
theorem last_band_of_peaks
    (tail : ∀ (m : ℕ) (p : ℝ), 8 ≤ m → 1/4 < p → p < 1/3 →
      ∀ w : Fin m → ℝ, (∀ i,0 ≤ w i) → ∑ i,w i = 1 → (∀ i,w i ≤ p) →
      (∀ e : Fin 7 ↪ Fin m, 3*p < ∑ i,w (e i) →
        (∑ i,w (e i)) < 9/10 ∧ p < 9/35) →
      ∀ i, (∀ j, w j ≤ w i) → 7/10 * bernoulliSD w p < w i →
      w i < 11/2 * residualSD w p i →
      (residualSD w p i < w i ∨ ∃ j, j ≠ i ∧ 7/10 * residualSD w p i < w j) →
      p < strictExceedance w p) :
    LastBand := by
  apply last_band_of_tail
  intro m p hm hp hu w hw hs hc h7
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ w univ_nonempty
  have hmax j := hi j (mem_univ _)
  rcases le_or_gt (w i) (7/10 * bernoulliSD w p) with hlo|hlo
  · exact bernoulli_diffuse w (by linarith) hu.le hw hs (fun j => (hmax j).trans hlo)
  rcases le_or_gt (11/2 * residualSD w p i) (w i) with hlarge|hlarge
  · have hi0 : 0 < w i := lt_of_le_of_lt (show 0 ≤ 7/10 * bernoulliSD w p from
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hlo
    exact bernoulli_large_peak w hp.le hu.le hw hs i hi0 (hc i) hlarge
  have he := tail _ _ hm hp hu w hw hs hc h7 i hmax hlo hlarge
  rcases lt_or_ge (residualSD w p i) (w i) with hbig|hbig
  · exact he (.inl hbig)
  by_cases h : ∃ j, j ≠ i ∧ 7/10 * residualSD w p i < w j
  · exact he (.inr h)
  push Not at h
  exact bernoulli_one_peak w hp.le hu.le hw hs i hbig h

end
end ManickamMiklosSinghi
