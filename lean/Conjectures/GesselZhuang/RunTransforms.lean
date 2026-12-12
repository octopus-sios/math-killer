import Conjectures.GesselZhuang.Triangular

/-!
# Run transforms for arbitrary counts

The inverse left-peak weight need not be invariant under reversal.
Instead, flip the signs of the horizontal letters in the matrix
enumerator. For an even alphabet the product is unchanged.
-/
namespace GesselZhuang.Joint
open Finset
noncomputable section

private theorem flip_lab {m r : ℕ} (p : Perm m) (f : Word r) :
    Nat.card (Lab f (complement p)) = Nat.card (Lab (flip f) p) := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.refl _) ?_
  intro x
  have he (i) : dir (f (x i)) (complement p i) = dir ((flip f) (x i)) (p i) := by
    cases e : f (x i) <;> simp [e,dir,flip]
  simp only [Valid, he, Equiv.refl_apply]

open PowerSeries in
private theorem flip_joint (m k : ℕ) (c : Bool) (j : ℕ) :
    (∑ p : Perm m, (Nat.card (Lab (sign true k) (complement p)) : ℝ) *
      Nat.card (Lab (sign c j) p.symm)) =
    coeff (m+1) (series true k c j) := by
  have prod : ∏ u : Cell (size true k) (size c j),
      factors (flip (sign true k) u.1) (sign c j u.2) = series true k c j := by
    rw [← factors_prod]
    conv_lhs => rw [Fintype.prod_prod_type, Finset.prod_comm]
    conv_rhs => rw [Fintype.prod_prod_type, Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    unfold flip
    rw [pair_prod true k (fun x => factors (!x) (sign c j i)),
        pair_prod true k (fun x => factors x (sign c j i))]
    simp [mul_comm]
  rw [← prod, matrix_coeff, ← Nat.card_congr (correspondence m _ _)]
  unfold Pair
  rw [Nat.card_sigma]
  simp [Nat.card_prod, flip_lab]

open PowerSeries in
private theorem same_clear (m k : ℕ) (c : Bool) :
    cleared m true k c =
      ∑ p : Perm m, C (weight m true k (pk (complement p))) *
        (Labels.numerator c (desc p.symm) : PowerSeries ℝ) := by
  let F (p : Perm m) := C (weight m true k (pk (complement p))) *
    (Labels.numerator c (desc p.symm) : PowerSeries ℝ)
  have he : raw m true k c = (∑ p : Perm m, F p) * geom^(m+2) := by
    ext j
    rw [raw, coeff_mk, ← flip_joint, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro p _
    unfold F pk
    rw [mul_assoc, coeff_C_mul, weight_eq (complement p), label_card p.symm,
      mul_comm (geom^(m+2))]
  unfold cleared
  rw [he, mul_assoc, ← mul_pow, geom_cancel, one_pow, mul_one]

open Polynomial

private def alt (m : ℕ) (L : Bool) (r : ℕ) : Polynomial ℝ :=
  ∑ p : Perm m, if pk (complement p) = r then Labels.numerator (!L) (desc p.symm) else 0

private theorem flip_triangular (m : ℕ) (L : Bool) (k : ℕ) :
    kernel m true (true.toNat+k) (!L) =
      ∑ j ∈ range (k+1), C (weight m true (true.toNat+k) j) * alt m L j := by
  have he : kernel m true (true.toNat+k) (!L) =
      ∑ p : Perm m, C (weight m true (true.toNat+k) (pk (complement p))) *
        Labels.numerator (!L) (desc p.symm) := by
    apply Polynomial.coe_injective ℝ
    rw [kernel_coe, ← cleared, same_clear]
    ext n
    simp [PowerSeries.coeff_C_mul, Polynomial.finsetSum_coeff, coeff_C_mul]
  rw [he]
  simp only [alt, Finset.mul_sum]
  rw [Finset.sum_comm (s := range (k+1))]
  apply Finset.sum_congr rfl
  intro p _
  let r := pk (complement p)
  by_cases hr : r ≤ k
  · rw [Finset.sum_eq_single_of_mem r (mem_range.mpr (by omega))]
    · simp [r]
    · intro i _ hi
      have hh : pk (complement p) ≠ i := hi.symm
      simp [hh]
  · have hh : ¬true.toNat+r ≤ true.toNat+k := by omega
    have hz : weight m true (true.toNat+k) r = 0 := by rw [weight_shift, ite_eq_right hh]
    change C (weight m true (true.toNat+k) r) * _ = _
    rw [hz, map_zero, zero_mul, eq_comm]
    apply Finset.sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    have hh : pk (complement p) ≠ i := show r ≠ i by omega
    simp [hh]

private theorem alt_eq (m : ℕ) (L : Bool) (k : ℕ) : alt m L k = slice m true L k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have he := (flip_triangular m L k).symm.trans (triangular m true L k)
    rw [sum_range_succ, sum_range_succ, diagonal] at he
    have hs : ∑ j ∈ range k, C (weight m true (true.toNat+k) j) * alt m L j =
        ∑ j ∈ range k, C (weight m true (true.toNat+k) j) * slice m true L j := by
      exact Finset.sum_congr rfl (fun j hj => by rw [ih _ (mem_range.mp hj)])
    rw [hs] at he
    have hc : C (scalar true * 4^k) ≠ (0 : Polynomial ℝ) :=
      C_ne_zero.mpr (by simp [scalar])
    exact mul_left_cancel₀ hc (add_left_cancel he)

/-- The same formula includes (d) at every count, without assuming
that reversal preserves the inverse left-peak weight. -/
theorem even_runs (m : ℕ) (L : Bool) (k : ℕ) {z : ℝ} (hz : 1+z ≠ 0) :
    normRow m (peakFamily true L) k z =
      normRow m (if L then .f else .e) (2*k+1) z +
      normRow m (if L then .f else .e) (2*k+2) z := by
  rw [norm_peak _ _ _ _ hz, ← alt_eq]
  have h (u : ℕ) : normRow m (if L then .f else .e) u z =
      scalar (!L) * ∑ p : Perm m, if udr p = u then
        (Labels.numerator (!L) (desc p.symm)).eval z else 0 := by
    rw [normRow, T, Labels.column_transform _ _ _ hz]
    cases L <;> simp [stat, left, scalar]
  rw [h, h, ← mul_add, ← Finset.sum_add_distrib, alt, eval_finsetSum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  simp only [valley_count_iff_udr]
  split_ifs <;> first | omega | simp

theorem odd_runs (m : ℕ) (L : Bool) (k : ℕ) (z : ℝ) :
    normRow m (peakFamily false L) k z =
      normRow m (if L then .f else .e) (2*k) z +
      normRow m (if L then .f else .e) (2*k+1) z := by
  cases L <;> simp [normRow, peakFamily, row_c_via_runs, row_b_via_runs, left, mul_add]

theorem birun_norm (m k : ℕ) (z : ℝ) :
    normRow (m+1) .g k z + normRow (m+1) .g (k+1) z =
      2 * normRow (m+1) .e (k+1) z := by
  unfold normRow
  simp only [left]
  rw [← mul_add, ← eval_add, row_g_via_runs, eval_add, two_mul, mul_add]

end
end GesselZhuang.Joint
