import Conjectures.BalancedArrays.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Full strict consecutive interlacing in two explicit sectors. -/
namespace BalancedArrays
noncomputable section
open Real
variable {n d r m : ℕ} {T L : ℝ}

theorem log_factor (d : ℕ) {x : ℝ} (hx : 0 < x) :
    d / (x + 1/2) ≤ log (factor d x) := by
  rw [factor, log_pow, div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  refine le_trans ?_ (le_log_one_add_of_nonneg (by positivity : 0 ≤ 1/x))
  field_simp
  linarith

theorem exp_factor (d : ℕ) {x : ℝ} (hx : 0 < x) :
    exp (d / (x + 1/2)) ≤ factor d x :=
  (le_log_iff_exp_le (by unfold factor; positivity)).mp (log_factor d hx)

theorem linear_factor (d : ℕ) {x : ℝ} (hx : 0 < x) :
    1 + d/x ≤ factor d x := by
  unfold factor
  simpa [add_comm, div_eq_mul_inv] using one_add_mul_le_pow (show -2 ≤ 1/x by
    have : 0 < 1/x := by positivity
    linarith) d

namespace Params
variable (h : Params d r)
include h

theorem separated (ht : Test T L)
    (hg : Spaced (P n d r) (min m (D n d r)) T)
    (hg' : Spaced (P (n+1) d r) (min m (D (n+1) d r)) T)
    (hc : ∀ i < min m (D n d r), L^2 ≤ factor d ((n:ℝ)-i))
    (hc' : ∀ i, i+1 < min m (D (n+1) d r) → L^2 ≤ factor d (i+1)) :
    Alternates n d r m := by
  have hp := h.regular n
  have hq := h.regular (n+1)
  obtain ⟨u,hu,hw⟩ := ht.locate hp (by rw [h.deg]; exact min_le_right _ _) hg
  obtain ⟨v,hv,hw'⟩ := ht.locate hq (by rw [h.deg]; exact min_le_right _ _) hg'
  have := h.d_succ n
  refine ⟨u,v,hu,hv,?_,?_⟩
  · intro i hi
    apply hw'.lt hw hq hp ht.low (by omega) hi
    exact (mul_le_mul_of_nonneg_right (hc i hi) (hp.rnn _)).trans (h.miss n (by omega))
  intro i hi
  apply hw.lt hw' hp hq ht.low (by omega) hi
  exact (mul_le_mul_of_nonneg_right (hc' i hi) (hq.rnn _)).trans (h.hit n i)

theorem full (ht : Test T L)
    (hg : ∀ j ≤ n+1, Spaced (P j d r) (D j d r) T)
    (hc : ∀ x : ℝ, 0 < x → x ≤ n → L^2 ≤ factor d x) :
    Alternates n d r (D (n+1) d r) := by
  apply h.separated ht
  · rw [min_eq_right (h.d_succ n).1]; exact hg n n.le_succ
  · rw [min_self]; exact hg _ le_rfl
  · intro i hi
    have hi' := (lt_min_iff.mp hi).2.trans_le (h.d_le n)
    exact hc _ (sub_pos.mpr (by exact_mod_cast hi')) (by simp)
  intro i hi
  have hi' := (lt_min_iff.mp hi).2.trans_le (h.d_le (n+1))
  exact hc _ (by positivity) (by exact_mod_cast (show i+1 ≤ n by omega))

theorem wide_spacing (hn : n+1 ≤ 2*d) : Spaced (P n d r) (D n d r) 7 := by
  intro i _
  by_cases hi : i+1 < D n d r
  · have hn' : (n:ℝ)+1 ≤ 2*d := by exact_mod_cast hn
    have hx : 0 < (i:ℝ)+1 := by positivity
    have hy : 0 < (n:ℝ)-(i+1) := sub_pos.mpr (by exact_mod_cast hi.trans_le (h.d_le n))
    have hsum : 2 ≤ d / ((i:ℝ)+1+1/2) + d / ((n:ℝ)-(i+1)+1/2) := by
      have ha : 0 < (i:ℝ)+1+1/2 := by positivity
      have hb : 0 < (n:ℝ)-(i+1)+1/2 := by positivity
      field_simp
      nlinarith [sq_nonneg ((n:ℝ)-2*(i+1)), mul_le_mul_of_nonneg_right hn'
        (show 0 ≤ (n:ℝ)+1 by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (h.rnn n (i+1))) (h.curve n hi)
    have h₂ : (7:ℝ) ≤ exp 2 := by
      rw [show (2:ℝ)=1+1 by norm_num, exp_add]
      nlinarith [exp_one_gt_d9]
    refine h₂.trans ((exp_le_exp.mpr hsum).trans ?_)
    rw [exp_add]
    exact mul_le_mul (exp_factor d hx) (exp_factor d hy) (exp_pos _).le
      (by unfold factor; positivity)
  rw [h.roff _ (not_lt.mp hi),mul_zero]
  exact h.rnn _ _

/-- The first sector: 2d ≥ n+2. -/
theorem wide (hn : n+2 ≤ 2*d) : Alternates n d r (D (n+1) d r) := by
  apply h.full (show Test 7 (5/4) from ⟨by norm_num,by norm_num,by norm_num,by norm_num⟩)
    (fun _ hj => h.wide_spacing (by omega))
  intro x hx hxn
  have h₁ : (1:ℝ)/2 ≤ d / (x+1/2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show (n:ℝ)+2 ≤ 2*d by exact_mod_cast hn]
  refine le_trans ?_ ((exp_le_exp.mpr h₁).trans (exp_factor d hx))
  have he := exp_add (1/2) (1/2)
  rw [show (1:ℝ)/2+1/2=1 by norm_num] at he
  nlinarith [exp_one_gt_d9,exp_pos (1/2)]

theorem log_spacing (hd : d < n+1)
    (hn : ((n:ℝ)+1)*r*log (8*(n+1)/d) ≤ (d:ℝ)^2) {j : ℕ} (hj : j ≤ n+1) :
    Spaced (P j d r) (D j d r) (8*(n+1)/d) := by
  intro i _
  by_cases hi : i+1 < D j d r
  · have hk := (Nat.le_div_iff_mul_le h.dim).mp hi
    have hbound : ((i:ℝ)+2) * d ≤ (n+1 : ℝ) * r := by
      exact_mod_cast hk.trans (Nat.mul_le_mul_right r hj)
    have hd' : (0:ℝ) < d := by exact_mod_cast h.dim
    have ha : (d:ℝ) < n+1 := by exact_mod_cast hd
    have hlog : 0 ≤ log (8*(n+1)/d) :=
      log_nonneg ((le_div_iff₀ hd').mpr (by linarith))
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (h.rnn j (i+1))) (h.gap j i)
    apply le_trans _ (exp_factor d (by positivity : 0 < (i:ℝ)+1))
    rw [← log_le_iff_le_exp (by positivity), le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hd'
    have haux : ((i:ℝ)+1+1/2)*d ≤ (n+1:ℝ)*r := by linarith
    linarith [mul_le_mul_of_nonneg_right haux hlog]
  rw [h.roff _ (not_lt.mp hi),mul_zero]
  exact h.rnn _ _

/-- The logarithmic sector; the logarithm is natural. -/
theorem log_sector (hd : d < n+1)
    (hn : ((n:ℝ)+1)*r*log (8*(n+1)/d) ≤ (d:ℝ)^2) :
    Alternates n d r (D (n+1) d r) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast h.dim
  have ha : (d:ℝ) < n+1 := by exact_mod_cast hd
  let z := (d:ℝ)/(4*(n+1))
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1/4 := by unfold z; rw [div_le_iff₀ (by positivity)]; linarith
  have hh : z * (8*(n+1)/d) = 2 := by unfold z; field_simp; norm_num
  have ht : Test (8*(n+1)/d) (1+z) := by
    refine ⟨by linarith, by linarith, (le_div_iff₀ hd').mpr (by linarith), ?_⟩
    rw [add_sub_cancel_left, hh]
    nlinarith
  apply h.full ht (fun _ hj => h.log_spacing hd hn hj)
  intro x hx hxn
  apply le_trans _ (linear_factor d hx)
  have he : 4*z ≤ (d:ℝ)/x := by
    unfold z
    field_simp
    linarith
  nlinarith

end Params
end
end BalancedArrays
