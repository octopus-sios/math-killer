import Conjectures.BalancedArrays.Two

/-! A growing prefix at all heights. -/
namespace BalancedArrays
noncomputable section
open Finset Polynomial
variable {n d r m : ℕ} {p q : ℝ[X]} {x t : ℝ} {i : ℕ}

private theorem alt_bound (A W : ℕ → ℝ) (N i : ℕ) (hi : i < N)
    (hx : 0 < x) (hw : ∀ j, 0 ≤ W j) (hw' : 0 < W (i+1))
    (hmid : W i ≤ 2*W (i+1)) (h0 : A i = 0)
    (h1 : A (i+1) ≤ -(x/4)*W (i+1))
    (hA : ∀ j, |A j| ≤ x*max (j:ℝ) i*W j)
    (hl : ∀ j < i, (16*(i:ℝ)+1)*W j ≤ W (j+1))
    (hr : ∀ j ≥ i+1, (16*((j:ℝ)+1)+1)*W (j+1) ≤ W j) :
    0 < (-1:ℝ)^i * alt A (N+1) := by
  have H (j) : |(-1:ℝ)^j*A j| ≤ x*max (j:ℝ) i*W j := by
    simpa [abs_mul, abs_pow] using hA j
  have ha (j) : alt A (j+1) = alt A j + (-1:ℝ)^j*A j := sum_range_succ _ _
  have left (j : ℕ) (hj : j ≤ i) : |alt A j| ≤ x/16 * W j := by
    induction j with
    | zero => simp [alt]; exact mul_nonneg (by positivity) (hw _)
    | succ j ih =>
      rw [ha]
      have h := H j
      rw [max_eq_right (by exact_mod_cast (show j ≤ i by omega) : (j:ℝ) ≤ i)] at h
      linarith [abs_add_le (alt A j) ((-1:ℝ)^j*A j), ih (by omega),
        mul_le_mul_of_nonneg_left (hl j hj) hx.le]
  have right : |alt A (N+1)-alt A (i+1+1)| ≤ x/16 * W (i+1) := by
    apply Nat.decreasingInduction'
      (P:=fun j => |alt A (N+1)-alt A (j+1)| ≤ x/16*W j) (n:=N) _ hi
    · simpa using mul_nonneg (show 0 ≤ x/16 by positivity) (hw N)
    intro j _ hj ih
    have h := H (j+1)
    rw [max_eq_left (show (i:ℝ) ≤ ↑(j+1) by exact_mod_cast (show i ≤ j+1 by omega))] at h
    push_cast at h
    have he := abs_add_le (alt A (N+1)-alt A (j+1+1)) ((-1:ℝ)^(j+1)*A (j+1))
    rw [show alt A (N+1)-alt A (j+1+1)+(-1:ℝ)^(j+1)*A (j+1) =
      alt A (N+1)-alt A (j+1) by rw [ha (j+1)]; ring] at he
    linarith [mul_le_mul_of_nonneg_left (hr _ hj) hx.le]
  have hL : |(-1:ℝ)^i * alt A i| ≤ x/16 * W i := by
    simpa [abs_mul,abs_pow] using left i le_rfl
  have hR : |(-1:ℝ)^i * (alt A (N+1)-alt A (i+1+1))| ≤ x/16*W (i+1) := by
    simpa [abs_mul,abs_pow] using right
  have hm : (-1:ℝ)^i * alt A (i+1+1) = (-1:ℝ)^i * alt A i - A (i+1) := by
    rw [ha (i+1),ha i,h0,pow_succ]
    have he : (-1:ℝ)^i*(-1:ℝ)^i = 1 := by rw [← mul_pow]; simp
    linear_combination -A (i+1)*he
  linarith [(abs_le.mp hL).1,(abs_le.mp hR).1,mul_pos hx hw',
    mul_le_mul_of_nonneg_left hmid hx.le]

theorem Loss.deep (h : Loss p q x) (hq : Regular q) (hi : i < p.natDegree)
    (hx : 0 < x) (hsmall : x*((i:ℝ)+1) ≤ 1/2)
    (ht : 0 < t) (hz : q.eval (-t) = 0)
    (ha : 1 < 2*(t*R q i))
    (hl : ∀ j < i, 16*(i:ℝ)+1 ≤ R q j*t)
    (hr : ∀ j ≥ i+1, (16*((j:ℝ)+1)+1)*(R q j*t) ≤ 1) :
    0 < (-1:ℝ)^i * p.eval (-t) := by
  have h₁ : x/4 ≤ share p q i - share p q (i+1) := by
    have hx' : x ≤ 1/2 := by nlinarith [(Nat.cast_nonneg (α:=ℝ) i)]
    apply le_of_mul_le_mul_left _ (show 0 < 1+x by positivity)
    have hg : 1/2 ≤ share p q i := by linarith [h.low i]
    nlinarith [h.drop i hi]
  have hi' := hi.trans_le h.deg
  rw [h.at_root hz i]
  refine alt_bound _ (w q t) _ _ hi' hx (hq.w_nn ht) (hq.w_pos ht hi') ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hq.w_step]
    linarith [mul_le_mul_of_nonneg_right ha.le (hq.w_nn ht i)]
  · simp [diff]
  · unfold diff; exact mul_le_mul_of_nonneg_right (by linarith) (hq.w_nn ht _)
  · intro j
    rw [diff,abs_mul,abs_of_nonneg (hq.w_nn ht _)]
    exact mul_le_mul_of_nonneg_right (h.dist j i) (hq.w_nn ht _)
  · intro j hj
    rw [hq.w_step]
    exact mul_le_mul_of_nonneg_right (hl j hj) (hq.w_nn ht _)
  intro j hj
  rw [hq.w_step,← mul_assoc]
  exact mul_le_of_le_one_left (hq.w_nn ht _) (hr j hj)

namespace Params

variable (h : Params d r)
include h

/-- Uniform in height, even when the first cross-height coefficient
gap is arbitrarily close to one. -/
theorem growing (hm : 1 ≤ m) (hg : 64*((m:ℝ)+1) ≤ factor d m) (n : ℕ) :
    Alternates n d r m := by
  let T := 64*((m:ℝ)+1)
  let a := 1/(8*((m:ℝ)+1))
  let L := 1+a
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/8 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg (α:=ℝ) m)]
  have he : a*T = 8 := by unfold a T; field_simp; norm_num
  have ht : Test T L := by
    unfold L
    refine ⟨by linarith, by linarith, by unfold T; linarith [(Nat.cast_nonneg (α:=ℝ) m)], ?_⟩
    rw [add_sub_cancel_left, he]
    nlinarith
  have hL : L^2 ≤ T := by nlinarith [ht.high, ht.low, ht.gap]
  have hF (i : ℕ) (hi : i < m) : T ≤ factor d ((i:ℝ)+1) :=
    hg.trans (factor_anti d (by positivity) (by exact_mod_cast hi))
  have hs (j) : Spaced (P j d r) (min m (D j d r)) T := fun i hi =>
    (mul_le_mul_of_nonneg_right (hF i (by omega)) (h.rnn j _)).trans (h.gap j i)
  let x := d/(n+1:ℝ)
  have hd : (0:ℝ) < d := by exact_mod_cast h.dim
  have hx : 0 < x := by unfold x; positivity
  by_cases hh : 1/2 ≤ x*((m:ℝ)+1)
  · apply h.separated ht (hs _) (hs _)
    · intro i hi
      have ha₄ : 4*a ≤ x := by
        apply le_of_mul_le_mul_right _ (show (0:ℝ) < m+1 by positivity)
        unfold T at he
        linarith
      have H : L^2 ≤ 1+x := by unfold L; nlinarith
      have hi' := (lt_min_iff.mp hi).2.trans_le (h.d_le n)
      exact H.trans ((linear_factor d (by positivity : 0 < (n:ℝ)+1)).trans
        (factor_anti d (sub_pos.mpr (by exact_mod_cast hi')) (by linarith
          [(Nat.cast_nonneg (α:=ℝ) i)])))
    exact fun i hi => hL.trans (hF _ (by omega))
  apply h.by_sign ht hF
  intro i hi t ht' hz hlo hhi
  have hdg := h.d_succ n
  let q := P (n+1) d r
  have hq : Regular q := h.regular _
  have hn := mul_nonneg ht'.le (hq.rnn i)
  have hb : 1 < 2*(t*R q i) := by
    exact hlo.trans_le (mul_le_mul_of_nonneg_right (by linarith [ht.high]) hn)
  have ht₂ : t*R q i < 2 := hhi.trans (by linarith [ht.high])
  have hm' : (i:ℝ)+1 ≤ m := by exact_mod_cast (lt_min_iff.mp hi).1
  apply (h.loss n).deep hq (by rw [h.deg]; omega) hx
    (le_trans (mul_le_mul_of_nonneg_left (show (i:ℝ)+1 ≤ m+1 by linarith) hx.le)
      (not_le.mp hh).le) ht' hz hb
  · intro j hj
    have H := (mul_le_mul_of_nonneg_left (hq.anti hj) (show 0 ≤ T by linarith [ht.gap])).trans
      (hs (n+1) j (by omega))
    have ht₃ := mul_le_mul_of_nonneg_right H ht'.le
    have ht₄ := mul_le_mul_of_nonneg_left hb.le (show 0 ≤ T by linarith [ht.gap])
    change T * R q i * t ≤ R q j*t at ht₃
    unfold T at ht₃ ht₄
    linarith [(Nat.cast_nonneg (α:=ℝ) i)]
  intro j hj
  have H := hs (n+1) i (by omega)
  change T*R q (i+1) ≤ R q i at H
  have hw := h.weighted (n+1) hj
  change ((j:ℝ)+1)*R q j ≤ ((↑(i+1):ℝ)+1)*R q (i+1) at hw
  push_cast at hw
  have he' : (16*((j:ℝ)+1)+1) * R q j ≤ T/2 * R q (i+1) := by
    unfold T
    linarith [hq.anti hj, hq.rnn (i+1),
      mul_le_mul_of_nonneg_right hm' (hq.rnn (i+1)), mul_nonneg
        (Nat.cast_nonneg (α:=ℝ) i) (hq.rnn (i+1))]
  linarith [mul_le_mul_of_nonneg_right he' ht'.le, mul_le_mul_of_nonneg_right H ht'.le]

end Params
end
end BalancedArrays
