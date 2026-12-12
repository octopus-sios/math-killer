import Conjectures.ManickamMiklosSinghi.SteinCross
import Conjectures.ManickamMiklosSinghi.PeakBounds

/-! A single large coordinate with otherwise diffuse weights, including
the intermediate range where neither small shifts nor the mask bound
alone suffices. -/
namespace ManickamMiklosSinghi
open Finset Bernoulli
noncomputable section

namespace Stein

def excess (p a x : ℝ) :=
  (1-p)*ind (p*(3*a) < x) - p*ind (x ≤ -(1-p)*(3*a))

def twoF (p a x : ℝ) :=
  if x ≤ -(1-p)*(3*a) then p*left (-x)
  else if p*(3*a) < x then (1-p)*right x
  else bridgeScale a*J x

def twoG (p a x : ℝ) := x*twoF p a x - excess p a x

set_option maxHeartbeats 600000 in
/-- Both thresholds use the exact tie convention for strict excess.
They are separated by 3a, larger than any step in the residual sum. -/
theorem two_step {a p : ℝ} (ha : 1/3 ≤ a) (ha' : a ≤ 11/6)
    (hp : 1/4 ≤ p) (hp' : p ≤ 1/3) (x h : ℝ) (hh : 0 < h) (hh' : h ≤ 7/10) :
    h*((1-p)*twoG p a x+p*twoG p a (x+h)) < twoF p a (x+h) - twoF p a x := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < 1-p := by linarith
  have ha0 : 0 < 3*a := by linarith
  have hl : -(1-p)*(3*a) < 0 := mul_neg_of_neg_of_pos (by linarith) ha0
  have hr : 0 < p*(3*a) := mul_pos hp0 ha0
  by_cases hx : x ≤ -(1-p)*(3*a)
  · have hx' : ¬ p*(3*a) < x := by linarith
    have hy' : ¬ p*(3*a) < x+h := by linarith only [hx,hh',ha]
    by_cases hy : x+h ≤ -(1-p)*(3*a)
    · have hL := left_delta (-(x+h)) h p (by linarith) hh hh' hp0.le hp'
      rw [show -(x+h)+h = -x by ring] at hL
      simp only [twoG,twoF,excess,ind,hx,hx',hy,hy',ite_false,ite_true]
      linarith only [mul_lt_mul_of_pos_left hL hp0]
    · have hc := cross_low ha ha' hp hp' hh hh' hx (lt_of_not_ge hy)
      simp only [twoG,twoF,excess,ind,hx,hx',hy,hy',ite_false,ite_true]
      linarith only [hc]
  have hy : ¬ x+h ≤ -(1-p)*(3*a) := by linarith
  by_cases hx' : p*(3*a) < x
  · have hy' : p*(3*a) < x+h := by linarith
    simp only [twoG,twoF,excess,ind,hx,hx',hy,hy',ite_false,ite_true]
    linarith only [mul_lt_mul_of_pos_left (right_delta x h p (by linarith) hh hh' hp') hp1]
  by_cases hy' : p*(3*a) < x+h
  · have hc := cross_high ha ha' hp hp' hh hh' (le_of_not_gt hx') hy'
    simp only [twoG,twoF,excess,ind,hx,hx',hy,hy',ite_false,ite_true]
    linarith only [hc]
  have hl' : x+h ≤ 11/6 := by
    linarith only [hy',ha',mul_le_mul_of_nonneg_right hp' ha0.le]
  simp only [twoG,twoF,excess,ind,hx,hx',hy,hy',ite_false]
  linarith only [mul_lt_mul_of_pos_left (J_step p x h hp0 hp' hh hh' hl')
    (bridgeScale_pos ha ha')]

theorem intermediate {n} (p a : ℝ) (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (ha : 1/3 ≤ a) (ha' : a ≤ 11/6)
    (w : Fin (n+1) → ℝ) (he : w 0 = 3*a)
    (hw : ∀ i : Fin n, 0 ≤ w i.succ ∧ w i.succ ≤ 7/10)
    (hv : p*(1-p)*W (fun i : Fin n => w i.succ) 2 = 1) :
    p < win w p := by
  let u := fun i : Fin n => w i.succ
  have hn : ∃ i, 0 < u i := by
    by_contra! h
    have hz : ∀ i,u i = 0 := fun i => le_antisymm (h i) (hw i).1
    change p*(1-p)*W u 2 = 1 at hv
    simp [W,hz] at hv
  have hc := (compare p (7/10) (by linarith) (by linarith)
    (twoF p a) (twoG p a) (two_step ha ha' hp hp') u hw 0).2 hn
  change p*(1-p)*W u 2 = 1 at hv
  have hid (z : ℝ) : term 1 z 0 (twoF p a) (twoG p a) = excess p a z := by
    unfold term twoG; rw [zero_add]; ring
  simp only [gap,hv,hid] at hc
  have heq : win w p = E p (fun v => excess p a (Z u p v)) + p := by
    unfold win
    have hsum : E p (fun v => excess p a (Z u p v)) + p =
        E p (fun v => excess p a (Z u p v)+p) := by rw [E_add,E_const]
    rw [E_succ,hsum]
    apply E_congr
    intro v
    have h0 : (0 < 3*a*(0-p)+Z u p v) ↔ p*(3*a) < Z u p v := by
      constructor <;> intro <;> linarith
    have h1 : (0 < 3*a*(1-p)+Z u p v) ↔ ¬ Z u p v ≤ -(1-p)*(3*a) := by
      constructor <;> intro <;> linarith
    simp only [Z_cons,atom,he,Bool.false_eq_true,ite_true,ite_false]
    change (1-p)*ind (0 < 3*a*(0-p)+Z u p v)+p*ind (0 < 3*a*(1-p)+Z u p v) =
      excess p a (Z u p v)+p
    by_cases h : Z u p v ≤ -(1-p)*(3*a) <;>
      simp only [excess,ind,h0,h1,h,not_true_eq_false,not_false_eq_true,
        ite_true,ite_false] <;> ring
  linarith only [hc,heq]

end Stein

/-- Any size of one exceptional weight is now allowed (under the
original cap), provided the residual sum has small enough increments. -/
theorem bernoulli_one_exception {m} (w : Fin m → ℝ) {p : ℝ} (hp : 1/4 ≤ p) (hu : p ≤ 1/3)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i = 1) (i : Fin m) (hc : w i ≤ p)
    (hd : ∀ j, j ≠ i → w j ≤ 7/10 * residualSD w p i) :
    p < strictExceedance w p := by
  rcases le_or_gt (w i) (residualSD w p i) with hi|hi
  · exact bernoulli_one_peak w hp hu hw hs i hi hd
  rcases le_or_gt (11/2 * residualSD w p i) (w i) with hb|hb
  · exact bernoulli_large_peak w hp hu hw hs i
      ((Real.sqrt_nonneg _).trans_lt hi) hc hb
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := Equiv.swap (0 : Fin (n+1)) i
    have he : e 0 = i := Equiv.swap_apply_left _ _
    let u := fun j : Fin n => w (e j.succ)
    let s := residualSD w p i
    have h0 : 0 < s := by unfold s; linarith
    have hv : p*(1-p)*W u 2 = s^2 := by
      have hW : W w 2-(w i)^2 = W u 2 := by
        unfold W
        rw [← Equiv.sum_comp e (fun j => w j ^ 2),Fin.sum_univ_succ,he]
        unfold u
        ring
      unfold s residualSD
      rw [hW,Real.sq_sqrt (mul_nonneg (mul_nonneg (by linarith : 0 ≤ p) (by linarith))
        (show 0 ≤ W u 2 from sum_nonneg fun _ _ => sq_nonneg _))]
    rw [Small.eq_win _ _ hs,← win_perm w p e,← win_div _ _ s h0]
    have h1 : 1 ≤ w i/s := (one_le_div h0).mpr hi.le
    have h2 : w i/s ≤ 11/2 := (div_le_iff₀ h0).mpr hb.le
    apply Stein.intermediate p (w i/s/3) hp hu (by linarith) (by linarith)
    · rw [he]; ring
    · intro j
      refine ⟨div_nonneg (hw _) h0.le,(div_le_iff₀ h0).mpr (hd _ ?_)⟩
      intro hj
      exact j.succ_ne_zero (e.injective (hj.trans he.symm))
    · exact Stein.scale u p s h0 hv

/-- Only configurations with at least two appreciable summands remain
to be treated. This is a reduction, not a proof of the residual case. -/
theorem last_band_of_two_peaks
    (tail : ∀ (m : ℕ) (p : ℝ), 8 ≤ m → 1/4 < p → p < 1/3 →
      ∀ w : Fin m → ℝ, (∀ i,0 ≤ w i) → ∑ i,w i = 1 → (∀ i,w i ≤ p) →
      (∀ e : Fin 7 ↪ Fin m, 3*p < ∑ i,w (e i) →
        (∑ i,w (e i)) < 9/10 ∧ p < 9/35) →
      ∀ i, (∀ j, w j ≤ w i) → 7/10 * bernoulliSD w p < w i →
      w i < 11/2 * residualSD w p i →
      ∀ j, j ≠ i → 7/10 * residualSD w p i < w j →
      p < strictExceedance w p) :
    LastBand := by
  apply last_band_of_peaks
  intro m p hm hp hu w hw hs hc h7 i hi ha hb _
  by_cases h : ∃ j, j ≠ i ∧ 7/10 * residualSD w p i < w j
  · obtain ⟨j,hj,hj'⟩ := h
    exact tail _ _ hm hp hu w hw hs hc h7 i hi ha hb j hj hj'
  push Not at h
  exact bernoulli_one_exception w hp.le hu.le hw hs i (hc i) h

end
end ManickamMiklosSinghi
