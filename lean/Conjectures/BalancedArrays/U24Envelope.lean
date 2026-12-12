import Conjectures.BalancedArrays.U24Power
import Conjectures.BalancedArrays.U24Cone
/-! Pair the two signs before summing. The dominant term need not be
real, or close to the real axis after raising to the n-th power. -/
namespace BalancedArrays.U24
noncomputable section
open Complex

structure Modes (a e : ℝ) (z w : ℂ) : Prop where
  low : 0 ≤ e
  high : e ≤ 1
  near : ‖z-e‖ ≤ a*(1-e)
  far : ‖w‖ ≤ (1-8/5*a)*(e+7/6*a*(1-e))
  dist : ‖w-1‖ ≤ 1-e + 3*a

def loss (m : ℕ) (e : ℝ) := 27/2000*((1+e)/2)^m

structure Control (m n : ℕ) (a D e : ℝ) (z w : ℂ) : Prop where
  lower : (1-D)*e^m - (10*a+D*(35/3*a))*(major e^m-e^m) - 11/10*loss m e ≤ (z^n+w^n).re
  step : ∀ j, n-1 ≤ j → ‖(z^(j+1)+w^(j+1)) - (z^j+w^j)‖ ≤
    11/10*loss m e + D*(loss m e+3*a*(major e^m+loss m e))

private theorem norm_gap {z : ℂ} {e f : ℝ} (he : 0 ≤ e) (hf : e ≤ f)
    (hz : ‖z-e‖ ≤ f-e) (m : ℕ) : ‖z^m-(e:ℂ)^m‖ ≤ f^m-e^m := by
  have hn : ‖z‖ ≤ f := by
    have H := norm_sub_norm_le z (e:ℂ)
    rw [norm_real,Real.norm_of_nonneg he] at H
    linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ,pow_succ,pow_succ,
      show z^m*z-(e:ℂ)^m*e = (z^m-(e:ℂ)^m)*z + (e:ℂ)^m*(z-e) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg he]
    linarith [mul_le_mul ih hn (norm_nonneg _) (by linarith [pow_le_pow_left₀ he hf m]),
      mul_le_mul_of_nonneg_left hz (show 0 ≤ e^m by positivity)]


theorem Modes.bound {n m : ℕ} {a e : ℝ} {z w : ℂ}
    (h : Modes a e z w) (ha : 0 < a) (ha' : a ≤ 4/45)
    (hm : 80 ≤ m) (hmn : m ≤ n) (hnm : n ≤ m+1) :
    Control m n a ((1-8/5*a)^(n-1)) e z w := by
  let f := major e
  let u := e+a*(1-e)
  let v := e+7/6*a*(1-e)
  let b := 1-8/5*a
  have hb : 0 ≤ b := by unfold b; linarith
  have hb' : b ≤ 1 := by unfold b; linarith
  obtain ⟨hl,hu,hz,hw,hd⟩ := h
  have hu₁ : e ≤ u := by unfold u; nlinarith
  have hv : u ≤ v := by unfold u v; nlinarith
  have hf : v ≤ f := by unfold v f major; nlinarith
  have h₀ : 0 ≤ f := le_trans (hl.trans hu₁) (hv.trans hf)
  have h₁ : f ≤ 1 := by unfold f major;linarith
  have hv₀ := (hl.trans hu₁).trans hv
  have hz' : ‖z‖ ≤ u := by
    have H := norm_sub_norm_le z (e:ℂ)
    rw [norm_real,Real.norm_of_nonneg hl] at H
    unfold u; linarith
  have hg (j : ℕ) (hj : m ≤ j+1) : (1-e)*f^j ≤ loss m e := weighted hl hu hm hj
  have hZ (j : ℕ) (hj : m ≤ j+1) : ‖z^(j+1)-z^j‖ ≤ 11/10*loss m e := by
    have H : ‖z-1‖ ≤ 11/10*(1-e) := by
      rw [show z-1=z-e+((e:ℂ)-1) by ring]
      apply (norm_add_le _ _).trans
      rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
      nlinarith
    rw [pow_succ,← mul_sub_one,norm_mul,norm_pow]
    linarith [mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hz'.trans (hv.trans hf)) j)
      H (norm_nonneg _) (pow_nonneg h₀ j),hg j hj]
  have hw' (j : ℕ) (hj : n-1 ≤ j) :
      ‖w‖^j ≤ b^(n-1)*v^j :=
    (pow_le_pow_left₀ (norm_nonneg _) hw j).trans (by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb hb' hj) (pow_nonneg hv₀ _))
  constructor
  · have H := norm_gap hl hu₁ (z:=z) (by unfold u; linarith) m
    have H' := (abs_re_le_norm (z^m-(e:ℂ)^m)).trans H
    rw [sub_re,← ofReal_pow,ofReal_re] at H'
    have h₃ : (z^m).re-(z^n).re ≤ 11/10*loss m e := by
      rcases (show n=m ∨ n=m+1 by omega) with rfl|rfl
      · simp [loss]; positivity
      have hh := (abs_re_le_norm _).trans (hZ m (by omega))
      rw [sub_re] at hh
      linarith [(abs_le.mp hh).1]
    have h₄ : u^m ≤ e^m+10*a*(major e^m-e^m) := interpolate hl hu ha.le (by linarith) m
    have h₅ : v^n ≤ e^m+10*(7/6*a)*(major e^m-e^m) :=
      (pow_le_pow_of_le_one hv₀ (hf.trans h₁) hmn).trans
        (interpolate hl hu (by positivity) (by linarith) m)
    have h₆ := hw' n (by omega)
    have h₇ := abs_re_le_norm (w^n)
    rw [norm_pow] at h₇
    rw [add_re]
    unfold b at *
    linarith [(abs_le.mp H').1,(abs_le.mp h₇).1,
      mul_le_mul_of_nonneg_left h₅ (pow_nonneg hb (n-1))]
  intro j hj'
  have hj : m ≤ j+1 := by omega
  rw [add_sub_add_comm]
  apply (norm_add_le _ _).trans
  apply add_le_add (hZ j hj)
  have h₃ : f^j ≤ f^m+loss m e := by
    have h₄ := pow_le_pow_of_le_one h₀ h₁ hj
    rw [pow_succ] at h₄
    linarith [hg j hj,mul_le_mul_of_nonneg_right (hu₁.trans (hv.trans hf)) (pow_nonneg h₀ j)]
  have hw₁ : ‖w‖^j ≤ b^(n-1)*f^j :=
    (hw' j (by omega)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hv₀ hf j) (pow_nonneg hb _))
  rw [pow_succ,← mul_sub_one,norm_mul,norm_pow]
  apply (mul_le_mul hw₁ hd (norm_nonneg _) (by positivity)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb _)
  change f^j * _ ≤ loss m e + 3*a*(f^m+loss m e)
  linarith [hg j hj,mul_le_mul_of_nonneg_left h₃ ha.le]

end
end BalancedArrays.U24
