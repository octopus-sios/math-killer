import Conjectures.BalancedArrays.U24Mesh
import Mathlib.Analysis.Complex.ExponentialBounds

namespace BalancedArrays.U24
noncomputable section
open Finset

def major (e : ℝ) := e+21/200*(1-e)

private theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    m*(y-x)*x^m ≤ (y^m-x^m)*x := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    have H : 0 ≤ (y^m-x^m)*(y-x) := by
      rcases le_total x y with h|h
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx h m)) (sub_nonneg.mpr h)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [pow_le_pow_left₀ hy h m]) (by linarith)
    rw [pow_succ,pow_succ]
    linarith [mul_le_mul_of_nonneg_right ih hx,mul_nonneg H hx]

theorem chord {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (m : ℕ) : ((1-t)*x+t*y)^m ≤ (1-t)*x^m+t*y^m := by
  let z := (1-t)*x+t*y
  have hz : 0 ≤ z := add_nonneg (mul_nonneg (by linarith) hx) (mul_nonneg ht hy)
  rcases hz.eq_or_lt with h|h
  · change z^m ≤ _
    rw [← h]
    cases m with
    | zero => simp
    | succ m =>
      rw [zero_pow (by omega : m+1 ≠ 0)]
      exact add_nonneg (mul_nonneg (by linarith) (pow_nonneg hx _)) (by positivity)
  have he : (1-t)*(x-z)+t*(y-z) = 0 := by unfold z; ring
  change z^m ≤ _
  apply le_of_mul_le_mul_right _ h
  linarith [mul_le_mul_of_nonneg_left (tangent hz hx m) (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left (tangent hz hy m) ht,
    congrArg (fun w => m*w*z^m) he]

private theorem scales {m : ℕ} (hm : 80 ≤ m) :
    let k := 1+11/5/(m:ℝ)
    8 ≤ k^m ∧ (79/100+21/100*k)^m ≤ 8/5 := by
  let k := 1+11/5/(m:ℝ)
  have hm' : (80:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hk : 1 ≤ k := by unfold k; simp; positivity
  have hk' : k ≤ 1+11/400 := by unfold k; apply add_le_add le_rfl; rw [div_le_iff₀ hp]; linarith
  have he : (k-1)*m = 11/5 := by unfold k; field_simp;ring
  have H := Real.exp_one_gt_d9
  constructor
  · have h : Real.exp ((k-1)/k) ≤ k := by
      rw [← one_div_le_one_div (show 0 < k by linarith) (Real.exp_pos _),one_div,one_div,← Real.exp_neg]
      apply le_trans _ (Real.add_one_le_exp _)
      have hk0 : 0 < k := by linarith
      field_simp
      linarith
    have h' := pow_le_pow_left₀ (Real.exp_pos _).le h m
    rw [← Real.exp_nat_mul] at h'
    refine le_trans (b:=Real.exp (1+1+1/8)) ?_ (le_trans (Real.exp_le_exp.mpr ?_) h')
    · rw [Real.exp_add,Real.exp_add]
      have h₂ : (27:ℝ)/10 ≤ Real.exp 1 := by linarith
      exact le_trans (by norm_num : (8:ℝ) ≤ 27/10*(27/10)*(1/8+1))
        (mul_le_mul (mul_le_mul h₂ h₂ (by norm_num) (by positivity)) (Real.add_one_le_exp _) (by norm_num) (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0 < k)]
    linarith
  have h : 0 ≤ 79/100+21/100*k := by linarith
  refine (pow_le_pow_left₀ h (b:=Real.exp (21/100*(k-1))) (by linarith [Real.add_one_le_exp (21/100*(k-1))]) m).trans ?_
  rw [← Real.exp_nat_mul,show (m:ℝ)*(21/100*(k-1))=231/500 by linarith]
  have h' : Real.exp (231/500)^2*(19/250+1) ≤ Real.exp 1 := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg _)).trans ?_
    rw [sq,← Real.exp_add,← Real.exp_add]
    norm_num
  nlinarith [Real.exp_one_lt_d9]

theorem mass {ι : Type} [Fintype ι] {m : ℕ} (hm : 80 ≤ m) (e : ι → ℝ)
    (he : ∀ i, 0 ≤ e i)
    (hb : ∑ i, ((1+e i)/2)^m ≤ 8*∑ i, e i ^ m) :
    ∑ i, major (e i)^m ≤ 8/5 * ∑ i, e i ^ m := by
  let k := 1+11/5/(m:ℝ)
  let a := 79/100+21/100*k
  let t := 21/100*k/a
  have hk : 0 < k := by unfold k; positivity
  have ha : 0 < a := by unfold a; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := by unfold t; rw [div_le_iff₀ ha]; unfold a;linarith
  have hf (i) : major (e i)^m ≤
      a^m*((1-t)*e i^m + t*(((1+e i)/2)^m / k^m)) := by
    rw [← div_pow]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (chord (he i) (show 0 ≤ ((1+e i)/2)/k by have := he i; positivity) ht ht' m) (by positivity))
    rw [← mul_pow]
    congr 1
    unfold major t
    field_simp
    unfold a
    ring
  refine (sum_le_sum (fun i _ => hf i)).trans ?_
  have h₀ : 0 ≤ ∑ i, e i ^ m := sum_nonneg fun i _ => pow_nonneg (he _) _
  have H : ∑ i, ((1+e i)/2)^m/k^m ≤ ∑ i, e i ^m := by
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact hb.trans (by linarith [mul_le_mul_of_nonneg_right (scales hm).1 h₀])
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
  refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha.le m)).trans
    (mul_le_mul_of_nonneg_right (scales hm).2 h₀)
  linarith [mul_le_mul_of_nonneg_left H ht]

private theorem quartic {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (y-x)*x^3 ≤ 27/256*y^4 := by
  have H := mul_nonneg (sq_nonneg (4*x-3*y)) (show 0 ≤ 16*x^2+8*x*y+3*y^2 by positivity)
  linarith

theorem weighted {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) {j m : ℕ} (hm : 80 ≤ m)
    (hj : m ≤ j+1) :
    (1-e)*major e^j ≤ 27/2000*((1+e)/2)^m := by
  let f := major e
  let b := (1+e)/2
  have hp : 0 < f := by unfold f major; linarith
  have hb : 0 < b := by unfold b; linarith
  have hb' : b ≤ 1 := by unfold b; linarith
  have hf : f ≤ b := by unfold f major b; linarith
  have ha : 79/10*(1-e)*f^19 ≤ b^20-f^20 := by
    have H := tangent hp.le hb.le 20
    norm_num only [Nat.cast_ofNat] at H
    apply le_of_mul_le_mul_right _ hp
    rw [show (79:ℝ)/10*(1-e)=20*(b-f) by unfold f major b;ring]
    linarith
  have ha' : (1-e)*f^79 ≤ 27/2000*b^80 := by
    have H := mul_le_mul_of_nonneg_right ha (pow_nonneg hp.le 60)
    have G := quartic (pow_nonneg hp.le 20) (pow_nonneg hb.le 20)
    linarith [pow_nonneg hb.le 80]
  change (1-e)*f^j ≤ 27/2000*b^m
  have ht : f^(j-79) ≤ b^(m-80) :=
    (pow_le_pow_left₀ hp.le hf _).trans (pow_le_pow_of_le_one hb.le hb' (by omega))
  have H := mul_le_mul ha' ht (by positivity) (by positivity)
  rw [mul_assoc,mul_assoc (27/2000:ℝ),← pow_add,← pow_add,
    Nat.add_sub_of_le (by omega : 79 ≤ j),Nat.add_sub_of_le hm] at H
  exact H

theorem interpolate {e r : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 21/200) (m : ℕ) :
    (e+r*(1-e))^m ≤ e^m+10*r*(major e^m-e^m) := by
  let t := 200/21*r
  have hf : e ≤ major e := by unfold major; linarith
  have ht : t ≤ 1 := by unfold t;linarith
  have H := chord he (he.trans hf) (show 0 ≤ t by unfold t; positivity) ht m
  rw [show (1-t)*e+t*major e = e+r*(1-e) by unfold t major; ring] at H
  unfold t at H
  linarith [mul_nonneg hr (sub_nonneg.mpr (pow_le_pow_left₀ he hf m))]

end
end BalancedArrays.U24
