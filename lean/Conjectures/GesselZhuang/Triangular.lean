import Conjectures.GesselZhuang.Mixed
import Mathlib.Data.Nat.Choose.Bounds

/-!
# All fixed counts: finite triangular extraction

An explicit binomial convolution bounds each off-diagonal entry by
a polynomial in the size with exponent the distance from the diagonal.
No asymptotic thresholds are taken here.
-/
namespace GesselZhuang.Joint
open Finset
noncomputable section

open PowerSeries in
private theorem plus_coeff (N j : ℕ) :
    coeff j ((1 + X : PowerSeries ℝ)^N) = N.choose j := by
  rw [add_comm, add_pow, map_sum]
  by_cases he : j ≤ N
  · rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp
    · intro i _ h
      simp [coeff_X_pow, h.symm]
  · have hh : N < j := by omega
    rw [Nat.choose_eq_zero_of_lt hh, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    simp [coeff_X_pow, show j ≠ i by omega]

/-- Row entry at distance d. -/
def entry (m : ℕ) (b : Bool) (k d : ℕ) : ℝ :=
  weight m b (b.toNat + (k+d)) k

open PowerSeries in
theorem entry_formula (m : ℕ) (b : Bool) (k d : ℕ) :
    entry m b k d = scalar b * 4^k *
      ∑ u ∈ antidiagonal d, (((m+1+u.1).choose u.1 : ℕ) : ℝ) *
        (m+1-2*k-b.toNat).choose u.2 := by
  rw [entry, weight_shift, ite_eq_left (by omega), show b.toNat + (k+d) - (b.toNat + k) = d by omega,
    coeff_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [geom, mk_one_pow_eq_mk_choose_add, coeff_mk, plus_coeff, Nat.choose_symm_add]

theorem entry_bound (m : ℕ) (b : Bool) (k d : ℕ) :
    0 ≤ entry m b k d ∧
    entry m b k d ≤ scalar b * 4^k * ((d+1:ℝ)*(m+1+d:ℝ)^d) := by
  rw [entry_formula]
  have hs : 0 < scalar b := by cases b <;> norm_num [scalar]
  constructor
  · positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (d+1:ℝ)*(m+1+d:ℝ)^d = ∑ _u ∈ antidiagonal d, (m+1+d:ℝ)^d := by simp
  rw [he]
  apply Finset.sum_le_sum
  intro u hu
  have hh := Finset.mem_antidiagonal.mp hu
  have h₁ : (m+1+u.1).choose u.1 ≤ (m+1+d)^u.1 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have h₂ : (m+1-2*k-b.toNat).choose u.2 ≤ (m+1+d)^u.2 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have h := Nat.mul_le_mul h₁ h₂
  rw [← pow_add, hh] at h
  exact_mod_cast h

theorem diagonal (m : ℕ) (b : Bool) (k : ℕ) :
    weight m b (b.toNat+k) k = scalar b * 4^k := by
  rw [weight_shift]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, geom]

open Polynomial

/-- All four peak and left-peak row/column combinations, with the column
already transformed by `norm_peak`. -/
theorem triangular (m : ℕ) (b L : Bool) (k : ℕ) :
    kernel m b (b.toNat+k) (!L) =
      ∑ j ∈ range (k+1), C (weight m b (b.toNat+k) j) * slice m b L j := by
  rw [finite_expansion]
  simp only [slice, Finset.mul_sum]
  rw [Finset.sum_comm (s := range (k+1))]
  apply Finset.sum_congr rfl
  intro p _
  let r := rises b (desc p)
  by_cases hr : r ≤ k
  · rw [Finset.sum_eq_single_of_mem r (mem_range.mpr (by omega))]
    · simp [r]
    · intro i _ hi
      have hh : rises b (desc p) ≠ i := hi.symm
      simp [hh]
  · have hh : ¬b.toNat+r ≤ b.toNat+k := by omega
    have hz : weight m b (b.toNat+k) r = 0 := by rw [weight_shift, ite_eq_right hh]
    change C (weight m b (b.toNat+k) r) * _ = _
    rw [hz, map_zero, zero_mul, eq_comm]
    apply Finset.sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    have hh : rises b (desc p) ≠ i := show r ≠ i by omega
    simp [hh]

theorem triangular_step (m : ℕ) (b L : Bool) (k : ℕ) :
    C (scalar b * 4^k) * slice m b L k = kernel m b (b.toNat+k) (!L) -
      ∑ j ∈ range k, C (entry m b j (k-j)) * slice m b L j := by
  rw [triangular, sum_range_succ, diagonal, add_comm, add_sub_assoc]
  have he : ∑ j ∈ range k, C (weight m b (b.toNat+k) j) * slice m b L j =
      ∑ j ∈ range k, C (entry m b j (k-j)) * slice m b L j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [entry, Nat.add_sub_of_le (mem_range.mp hj).le]
  rw [he, sub_self, add_zero]

end
end GesselZhuang.Joint
