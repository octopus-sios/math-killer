import Conjectures.BalancedArrays.U24Even
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
/-! Localization of the phase of a single normalized sample
at the centre of each paired lift. -/
namespace BalancedArrays.U24.Shell
noncomputable section
open Real Finset

theorem span {a b y : ℝ} (ha : a^2 ≤ y) (hb : y ≤ b^2) (hy : y ≤ 361/100) :
    93/1000 ≤ width a b ∧ y^2/43 ≤ width a b ∧ y^2/200 ≤ width a b := by
  have h₁ : 122/100-9/10*y ≤ width a b :=
    le_trans (by linarith : _ ≤ 122/100-9/10*a^2) (le_max_left _ _)
  have h₂ : 105/100*y-122/100 ≤ width a b :=
    le_trans (by linarith : _ ≤ 105/100*b^2-122/100) (le_max_right _ _)
  have hh : 93/1000 ≤ width a b := by linarith
  have hp : 0 ≤ y := (sq_nonneg _).trans ha
  have he : y^2/43 ≤ width a b := by
    rcases le_total y (19/10) with h|h
    · nlinarith
    nlinarith
  exact ⟨hh,he,by linarith⟩

theorem phase {a b y k t : ℝ} (ha : a^2 ≤ y) (hb : y ≤ b^2) (hy : y ≤ 361/100)
    (hk : 0 ≤ k) (hk' : k ≤ 1) (ht : k*y-y^2/43 ≤ t)
    (ht' : t ≤ k*(105/100*y)+(1-k)*(y^2/200)) :
    |122/100*k-t| ≤ width a b := by
  obtain ⟨hh,hh',hw⟩ := span ha hb hy
  have h₁ : 122/100-9/10*y ≤ width a b :=
    le_trans (by linarith : _ ≤ 122/100-9/10*a^2) (le_max_left _ _)
  have h₂ : 105/100*y-122/100 ≤ width a b :=
    le_trans (by linarith : _ ≤ 105/100*b^2-122/100) (le_max_right _ _)
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₂ hk,mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hk')]
  rcases le_total y (122/100) with h|h
  · have hp : 0 ≤ y := (sq_nonneg _).trans ha
    nlinarith
  nlinarith

theorem center_arg {z : ℂ} {n : ℕ} {a b y k : ℝ} (ha : a^2 ≤ y)
    (hb : y ≤ b^2) (hy : y ≤ 361/100)
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hz : 955/1000 ≤ z.re)
    (hz' : ‖z‖ ≤ 1) (hz₀ : z.im ≤ 0)
    (hi : k*y-y^2/43 ≤ n*(-z.im))
    (hi' : n*(-z.im) ≤ k*y+(1-k)*(y^2/280)) :
    |122/100*k+n*z.arg| ≤ width a b := by
  rw [show 122/100*k+n*z.arg = 122/100*k-(n:ℝ)*(-z.arg) by ring]
  have hpos : 0 < z.re := by linarith
  have harg : -z.arg = arctan (-z.im/z.re) := by
    have ha := (Complex.neg_pi_div_two_le_arg_iff.mpr (.inl hpos.le)).lt_of_ne (by
      intro e; exact hpos.ne (Complex.arg_eq_neg_pi_div_two_iff.mp e.symm).1.symm)
    have hb := (Complex.arg_le_pi_div_two_iff.mpr (.inl hpos.le)).lt_of_ne (by
      intro e; exact hpos.ne' (Complex.arg_eq_pi_div_two_iff.mp e).1)
    rw [neg_div,arctan_neg,← Complex.tan_arg,arctan_tan ha hb]
  have him : 0 ≤ -z.im := by linarith
  have hx : 0 ≤ -z.im / z.re := by positivity
  apply phase ha hb hy hk hk'
  · have hpos' : 0 < ‖z‖ := hpos.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    apply le_trans hi
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h := Real.sin_le (x:= -z.arg) (by rw [harg];exact arctan_nonneg.mpr hx)
    rw [sin_neg,Complex.sin_arg,← neg_div] at h
    exact le_trans ((le_div_iff₀ hpos').mpr (by nlinarith)) h
  · rw [harg]
    apply le_trans (mul_le_mul_of_nonneg_left (arctan_le_self hx) (Nat.cast_nonneg _))
    rw [← mul_div_assoc,div_le_iff₀ hpos]
    have hp : 0 ≤ y := (sq_nonneg _).trans ha
    linarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ k*(105/100*y)+(1-k)*(y^2/200) by
      have := sub_nonneg.mpr hk'; positivity),
      mul_nonneg (sub_nonneg.mpr hk') (sq_nonneg y),mul_nonneg hk hp]

def project (α : ℝ) (z : ℂ) : ℝ := (Complex.exp (α*Complex.I)*z).re

theorem project_pow (α : ℝ) (z : ℂ) (n : ℕ) :
    project α (z^n) = cos (α+n*z.arg) * ‖z‖^n := by
  calc
    project α (z^n) = project α (((‖z‖:ℂ)*Complex.exp (z.arg*Complex.I))^n) := by
      rw [Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by
      unfold project
      rw [mul_pow,mul_left_comm,← Complex.exp_nat_mul,← Complex.exp_add,
        show (α:ℂ)*Complex.I + (n:ℂ)*(z.arg*Complex.I) = (↑(α+n*z.arg:ℝ):ℂ)*Complex.I by push_cast;ring,
        ← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,mul_comm]

theorem chord_bound {a b θ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 19/10) (hab : a ≤ b)
    (ht : |θ| ≤ width a b) : chord a b - 1 ≤ cos θ := by
  have hw : width a b ≤ 26/10 := by
    unfold width
    exact max_le (by nlinarith) (by nlinarith)
  have hl := (abs_nonneg _).trans ht
  have h : 1-width a b^2/8 ≤ cos (θ/2) := by
    nlinarith [sq_abs θ,Real.one_sub_sq_div_two_le_cos (x:=θ/2),
      pow_le_pow_left₀ (abs_nonneg θ) ht 2]
  have h' : 0 ≤ 1-width a b^2/8 := by nlinarith
  have hc : cos θ = 2*cos (θ/2)^2 - 1 := by rw [← cos_two_mul, mul_div_cancel₀ _ (by norm_num)]
  unfold chord
  nlinarith

end
end BalancedArrays.U24.Shell

/-! Shell comparison for a pair of conjugate-parameter samples.
`score` is twice the projected contribution after the two adjacent
moment errors have been allowed for. -/
namespace BalancedArrays.U24.Shell
noncomputable section
open Real Finset

def toll (σ : ℝ) (n : ℕ) (z : ℂ) := ‖z-1‖/σ * ‖z‖^(n-1)
def score (α σ : ℝ) (n : ℕ) (z w : ℂ) :=
  project α (z^n+w^n) - toll σ n z - toll σ n w

theorem project_le (α : ℝ) (z : ℂ) : |project α z| ≤ ‖z‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem project_sum (α : ℝ) (z w : ℂ) : project α (z+w) = project α z + project α w := by
  simp [project,mul_add]

theorem projection (n : ℕ) (α : ℝ) (z w : ℂ) (hn : 81 ≤ n)
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    -(‖z‖^(n-1)+‖w‖^(n-1)) ≤ project α (z^n+w^n) := by
  have H := (abs_le.mp ((project_le α (z^n+w^n)).trans (norm_add_le _ _))).1
  rw [norm_pow,norm_pow] at H
  exact le_trans (neg_le_neg (add_le_add
    (pow_le_pow_of_le_one (norm_nonneg _) hz (by omega))
    (pow_le_pow_of_le_one (norm_nonneg _) hw (by omega)))) H

theorem toll_le {z : ℂ} {n : ℕ} {σ c : ℝ} (hc : ‖z-1‖/σ ≤ c) :
    toll σ n z ≤ c * ‖z‖^(n-1) := mul_le_mul_of_nonneg_right hc (by positivity)

theorem coarse {z w : ℂ} {n : ℕ} {α σ c : ℝ} (hn : 81 ≤ n)
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hc : ‖z-1‖/σ ≤ c) (hd : ‖w-1‖/σ ≤ c) :
    -(1+c)*(‖z‖^(n-1)+‖w‖^(n-1)) ≤ score α σ n z w := by
  unfold score
  linarith only [projection n α z w hn hz hw,toll_le (n:=n) hc,toll_le (n:=n) hd]

theorem fine {z w : ℂ} {n : ℕ} {α σ a b v : ℝ} (hn : 81 ≤ n)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 19/10)
    (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hz : 955/1000 ≤ ‖z‖) (hw : n*‖w‖ ≤ 145/1000*b^3*Real.sqrt v)
    (hm : near b ≤ ‖z‖^n) (hm' : ‖z‖^n ≤ mass a b)
    (hp : |α+n*z.arg| ≤ width a b)
    (hd : ‖z+w-1‖/σ ≤ fall b) (hd' : ‖z-w-1‖/σ ≤ fall b)
    (ht : ‖z+w‖^(n-1)+‖z-w‖^(n-1) ≤ 2*(mass a b+v/2*wing a b)) :
    2*(max (chord a b-1) 0 * near b - max (1-chord a b) 0 * mass a b -
      v*bend b*mass a b - fall b*(mass a b+v/2*wing a b)) ≤ score α σ n (z+w) (z-w) := by
  have hb₀ := ha.trans hab
  have hf : 0 ≤ fall b := by unfold fall; positivity
  have he : 0 ≤ bend b := by unfold bend; positivity
  have H := (abs_le.mp ((project_le α _).trans (signed_average hn hb₀ hb hv hv' hz hw))).1
  rw [show project α ((z+w)^n+(z-w)^n-2*z^n) =
    project α ((z+w)^n+(z-w)^n)-2*project α (z^n) by
      simp only [project,mul_sub,mul_left_comm _ (2:ℂ),Complex.sub_re,
        Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat]; ring] at H
  have hp' : max (chord a b-1) 0 * near b - max (1-chord a b) 0 * mass a b ≤
      project α (z^n) := by
    rw [project_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_right (chord_bound ha hb hab hp) (by positivity))
    have hx : max (chord a b-1) 0 - max (1-chord a b) 0 = chord a b - 1 := by
      rcases le_total (chord a b) 1 with h|h
      · rw [max_eq_right (by linarith),max_eq_left (by linarith)];ring
      rw [max_eq_left (by linarith),max_eq_right (by linarith)];ring
    conv_rhs => rw [← hx,sub_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_left hm (le_max_right _ _))
      (mul_le_mul_of_nonneg_left hm' (le_max_right _ _))
  unfold score
  linarith only [H,hp',mul_le_mul_of_nonneg_left ht hf,
    mul_le_mul_of_nonneg_left hm' (mul_nonneg hv he),toll_le (n:=n) hd,toll_le (n:=n) hd']

end
end BalancedArrays.U24.Shell
