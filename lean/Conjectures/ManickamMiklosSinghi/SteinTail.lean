import Conjectures.ManickamMiklosSinghi.SmallSeven
import Conjectures.ManickamMiklosSinghi.SteinComparison
import Conjectures.ManickamMiklosSinghi.SteinShift

/-!
Dimension-independent tail regimes, including conditioning on one
arbitrary exceptional weight. No lower bound on the positive weights.
-/
namespace ManickamMiklosSinghi
open Finset Bernoulli
noncomputable section

namespace Stein

/-- The probability lies strictly above an affine function, so a
mean-zero random perturbation in this interval is harmless. -/
theorem shifted {n} (p t : ℝ) (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (ht : -(3/4) ≤ t) (ht' : t ≤ 1/3)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 7/10)
    (hv : p*(1-p)*W w 2 = 1) :
    c p t < E p (fun v => ind (t < Z w p v)) := by
  have he : ∃ i, 0 < w i := by
    by_contra! h
    have hw' : ∀ i,w i = 0 := fun i => le_antisymm (h i) (hw i).1
    simp [W,hw'] at hv
  have h := (compare p (7/10) (by linarith) (by linarith) (sf p t) (sg p t)
    (fun x a ha hb => shifted_difference x a p t ha hb hp hp' ht ht') w hw 0).2 he
  have hid (z : ℝ) : term 1 z 0 (sf p t) (sg p t) = ind (t < z)-c p t := by
    unfold term sg
    rw [zero_add]
    ring
  simp only [gap,hv,hid,E_sub,E_const] at h
  exact sub_pos.mp h

theorem with_head {n} (p : ℝ) (hp : 1/4 ≤ p) (hp' : p ≤ 1/3)
    (w : Fin (n+1) → ℝ) (ha : 0 ≤ w 0) (ha' : w 0 ≤ 1)
    (hw : ∀ i : Fin n, 0 ≤ w i.succ ∧ w i.succ ≤ 7/10)
    (hv : p*(1-p)*W (fun i : Fin n => w i.succ) 2 = 1) :
    p < win w p := by
  let a := w 0
  let u := fun i : Fin n => w i.succ
  have h0 : 0 < p := by linarith
  have h1 : 0 < 1-p := by linarith
  have hl := shifted p (p*a) hp hp' (by linarith only [mul_nonneg h0.le ha])
    (by linarith only [mul_le_mul hp' ha' ha (by norm_num)]) u hw hv
  have hr := shifted p (-(1-p)*a) hp hp'
    (by linarith only [mul_le_mul (show 1-p ≤ 3/4 by linarith) ha' ha (by norm_num)])
    (by linarith only [mul_nonneg h1.le ha]) u hw hv
  have h := add_lt_add (mul_lt_mul_of_pos_left hl h1) (mul_lt_mul_of_pos_left hr h0)
  rw [show (1-p)*c p (p*a) + p*c p (-(1-p)*a) = p by unfold c; ring] at h
  rw [← E_mul,← E_mul,← E_add] at h
  unfold win
  rw [E_succ]
  refine h.trans_eq (E_congr _ fun v => ?_)
  simp only [Z_cons,atom,Bool.false_eq_true,ite_true,ite_false]
  change (1-p)*ind (p*a < Z u p v) + p*ind (-(1-p)*a < Z u p v) =
    (1-p)*ind (0 < a*(0-p)+Z u p v) + p*ind (0 < a*(1-p)+Z u p v)
  simp only [show (0 < a*(0-p)+Z u p v) ↔ p*a < Z u p v by constructor <;> intro <;> linarith,
    show (0 < a*(1-p)+Z u p v) ↔ -(1-p)*a < Z u p v by constructor <;> intro <;> linarith]

theorem scale {n} (w : Fin n → ℝ) (p s : ℝ) (hs : 0 < s) (hv : p*(1-p)*W w 2 = s^2) :
    p*(1-p)*W (fun i => w i/s) 2 = 1 := by
  unfold W at *
  simp_rw [div_pow,← sum_div,← mul_div_assoc,hv]
  exact div_self (pow_ne_zero _ hs.ne')

end Stein

/-- The standard deviation of the weighted sum of independent Bernoulli
bits. Equivalently, of its centered version. -/
def bernoulliSD {m} (w : Fin m → ℝ) (p : ℝ) := Real.sqrt (p*(1-p)*W w 2)

theorem bernoulli_diffuse {m} (w : Fin m → ℝ) {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/3)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i = 1)
    (hd : ∀ i, w i ≤ 7/10 * bernoulliSD w p) :
    p < strictExceedance w p := by
  let s := bernoulliSD w p
  have h0 : 0 < s := by
    by_contra! hn
    have : ∑ i,w i ≤ ∑ _ : Fin m,(0:ℝ) :=
      sum_le_sum fun i _ => (hd i).trans (by change 7/10*s ≤ 0; linarith)
    norm_num [hs] at this
  have hv : p*(1-p)*W w 2 = s^2 := by
    unfold s bernoulliSD
    exact (Real.sq_sqrt (mul_nonneg (mul_nonneg hp.le (by linarith))
      (sum_nonneg fun _ _ => sq_nonneg _))).symm
  rw [Small.eq_win _ _ hs,← win_div w p s h0]
  exact Stein.standardized p hp hu _ (fun i =>
    ⟨div_nonneg (hw i) h0.le, (div_le_iff₀ h0).mpr (hd i)⟩) (Stein.scale w p s h0 hv)

/-- Standard deviation after omitting a distinguished coordinate. -/
def residualSD {m} (w : Fin m → ℝ) (p : ℝ) (i : Fin m) :=
  Real.sqrt (p*(1-p)*(W w 2-(w i)^2))

/-- The distinguished site can be as large as the standard deviation of
all *other* sites together. -/
theorem bernoulli_one_peak {m} (w : Fin m → ℝ) {p : ℝ} (hp : 1/4 ≤ p) (hu : p ≤ 1/3)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i = 1)
    (i : Fin m) (hi : w i ≤ residualSD w p i)
    (hd : ∀ j, j ≠ i → w j ≤ 7/10 * residualSD w p i) :
    p < strictExceedance w p := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := Equiv.swap (0 : Fin (n+1)) i
    have he : e 0 = i := Equiv.swap_apply_left _ _
    let u := fun j : Fin n => w (e j.succ)
    let s := residualSD w p i
    have h0 : 0 < s := by
      by_contra! hn
      have : ∑ j,w j ≤ ∑ _ : Fin (n+1),(0:ℝ) := by
        apply sum_le_sum
        intro j _
        by_cases h : j=i
        · rw [h]; exact hi.trans hn
        exact (hd j h).trans (by change 7/10*s ≤ 0; linarith)
      norm_num [hs] at this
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
    apply Stein.with_head p hp hu
    · exact div_nonneg (hw _) h0.le
    · rw [div_le_one h0,he]
      exact hi
    · intro j
      refine ⟨div_nonneg (hw _) h0.le,(div_le_iff₀ h0).mpr (hd _ ?_)⟩
      intro hj
      exact j.succ_ne_zero (e.injective (hj.trans he.symm))
    · exact Stein.scale u p s h0 hv


end
end ManickamMiklosSinghi
