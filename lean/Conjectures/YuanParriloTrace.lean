import Conjectures.YuanParriloRank
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Chebyshev
open Finset Matrix ComplexConjugate
open scoped InnerProductSpace Matrix
noncomputable section
namespace YuanParriloPermanentSphere


variable {S : Type} [Fintype S] [DecidableEq S]

def kernel (w : S → ℝ) (f : S → S → ℂ) : Matrix S S ℂ :=
  Matrix.of fun x y => (Real.sqrt (w x) : ℂ) * (Real.sqrt (w y) : ℂ) * f x y

omit [DecidableEq S] in
lemma trace_two (w : S → ℝ) (hw : ∀ i, 0 ≤ w i) (f : S → S → ℂ) :
    (kernel w f * (kernel w f)ᴴ).trace =
      ∑ x, ∑ y, ((w x : ℂ) * w y) * (f x y * conj (f x y)) := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    kernel, Matrix.of_apply, ← starRingEnd_apply, map_mul, Complex.conj_ofReal]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have e (i : S) : (Real.sqrt (w i) : ℂ)^2 = w i := by
    exact_mod_cast Real.sq_sqrt (hw i)
  linear_combination ((Real.sqrt (w y) : ℂ)^2 * f x y * conj (f x y)) * e x +
    ((w x : ℂ) * f x y * conj (f x y)) * e y

lemma trace_four (w : S → ℝ) (hw : ∀ i, 0 ≤ w i) (f : S → S → ℂ) :
    ((kernel w f * (kernel w f)ᴴ)^2).trace =
      ∑ x, ∑ y, ∑ u, ∑ v, ((w x : ℂ) * w y * (w u * w v)) *
        ((f x y * f u v) * conj (f x v * f u y)) := by
  simp only [sq, Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    kernel, Matrix.of_apply, ← starRingEnd_apply, map_mul, Complex.conj_ofReal,
    sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have e (i : S) : (Real.sqrt (w i) : ℂ)^2 = w i := by
    exact_mod_cast Real.sq_sqrt (hw i)
  conv_rhs => rw [← e x, ← e y, ← e u, ← e v]
  ring

omit [DecidableEq S] in
/-- Separable expansion, one binomial choice per column. -/
lemma rank_kernel {I : Type} [Fintype I] [DecidableEq I] (w : S → ℝ)
    (a : I → S → ℂ) (k : ℕ) :
    (kernel w (fun x y => (∏ i, (a i x + a i y))^k)).rank ≤
      (k+1)^Fintype.card I := by
  let L : Matrix S (I → Fin (k+1)) ℂ := Matrix.of fun x r =>
    (Real.sqrt (w x) : ℂ) * ∏ i, a i x ^ (r i).val
  let R : Matrix (I → Fin (k+1)) S ℂ := Matrix.of fun r y =>
    (Real.sqrt (w y) : ℂ) * ∏ i, a i y ^ (k - (r i).val) * (k.choose (r i).val : ℂ)
  have he : kernel w (fun x y => (∏ i, (a i x + a i y))^k) = L * R := by
    ext x y
    have e (i : I) : (a i x + a i y)^k =
        ∑ j : Fin (k+1), a i x ^ j.val * a i y ^ (k-j.val) * (k.choose j.val : ℂ) := by
      rw [add_pow, Fin.sum_univ_eq_sum_range
        (fun j => a i x ^ j * a i y ^ (k-j) * (k.choose j : ℂ))]
    simp only [kernel, Matrix.of_apply, ← prod_pow, e, Fintype.prod_sum, mul_sum,
      Matrix.mul_apply, L, R]
    apply sum_congr rfl
    intro r _
    simp only [prod_mul_distrib]
    ring
  rw [he]
  exact (rank_mul_le_left L R).trans (L.rank_le_card_width.trans (by simp))


lemma trace_bound {M : Matrix S S ℂ} (h : M.IsHermitian) {m : ℕ} (hm : M.rank ≤ m) :
    M.trace.re ^ 2 ≤ (m : ℝ) * (M^2).trace.re := by
  let r := h.eigenvalues
  have he : (M^2).trace = ∑ i, ((r i : ℂ)^2) := by
    conv_lhs => rw [h.spectral_theorem, ← map_pow, sq, Matrix.diagonal_mul_diagonal,
      Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
    simp [sq, r]
  rw [h.trace_eq_sum_eigenvalues, he]
  have e : ∀ i, (((r i : ℂ)^2).re) = (r i)^2 := by
    intro i; rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re, e]
  rw [h.rank_eq_card_non_zero_eigs, Fintype.card_subtype] at hm
  let s := univ.filter (fun i => r i ≠ 0)
  have hc : (∑ i ∈ s, r i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (r i)^2 :=
    sq_sum_le_card_mul_sum_sq
  unfold s at hc
  rw [sum_filter_of_ne (by intros; assumption),
    sum_filter_of_ne (by intro i _ h0 hi; simp [hi] at h0)] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm)
    (sum_nonneg fun _ _ => sq_nonneg _))

end YuanParriloPermanentSphere
