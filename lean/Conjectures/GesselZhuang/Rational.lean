import Conjectures.GesselZhuang.Extraction

/-!
# Rational kernel without convergence assumptions

Here z is an arbitrary scalar other than 1. We first sum the geometric
progression in the formal column variable, then clear the column
denominators separately at each x-degree. Only ordinary polynomials
are evaluated at z, never an infinite series.
-/
namespace GesselZhuang.Joint
open PowerSeries Finset
noncomputable section

def front (b : Bool) (k : ℕ) (c : Bool) : PowerSeries ℝ :=
  if c then 1 else ratio^k * (if b then 1 else geom)

def column (n : ℕ) (b : Bool) (k : ℕ) (c : Bool) : PowerSeries ℝ :=
  mk fun j => coeff n (series b k c j)

def clearedPoly (n : ℕ) (b : Bool) (k : ℕ) (c : Bool) : Polynomial ℝ :=
  match n with
  | 0 => 1
  | m+1 => kernel m b k c

theorem column_zero (b : Bool) (k : ℕ) (c : Bool) : column 0 b k c = geom := by
  ext i
  cases b <;> cases c <;>
    simp [column, series, coeff_zero_eq_constantCoeff_apply, ratio, geom]

theorem column_poly (n : ℕ) (b : Bool) (k : ℕ) (c : Bool) :
    (clearedPoly n b k c : PowerSeries ℝ) = column n b k c * (1-X)^(n+1) := by
  cases n with
  | zero => simp [clearedPoly, column_zero, geom_cancel]
  | succ m => exact kernel_coe _ _ _ _

theorem column_rec (n : ℕ) (b : Bool) (k : ℕ) (c : Bool) :
    column n b k c = C (coeff n (front b k c)) +
      X * ∑ u ∈ antidiagonal n,
        C (coeff u.1 (ratio ^ size b k)) * column u.2 b k c := by
  ext j
  cases j with
  | zero => simp [column, series, front]
  | succ j =>
    rw [map_add, coeff_succ_C, zero_add, coeff_succ_X_mul, map_sum]
    simp only [column, coeff_mk, coeff_C_mul]
    rw [show series b k c (j+1) = ratio^size b k * series b k c j by
      unfold series; rw [pow_succ', mul_assoc], coeff_mul]

private theorem clear_rec (n : ℕ) (b : Bool) (k : ℕ) (c : Bool) :
    clearedPoly n b k c = Polynomial.C (coeff n (front b k c)) * (1-Polynomial.X)^(n+1) +
      Polynomial.X * ∑ u ∈ antidiagonal n, Polynomial.C (coeff u.1 (ratio ^ size b k)) *
        clearedPoly u.2 b k c * (1-Polynomial.X)^u.1 := by
  apply Polynomial.coe_injective ℝ
  have sm {α : Type} (S : Finset α) (F : α → Polynomial ℝ) :
      ((∑ i ∈ S, F i : Polynomial ℝ) : PowerSeries ℝ) = ∑ i ∈ S, (F i : PowerSeries ℝ) := by
    ext j
    simp only [map_sum, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_mul, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_pow, sm, column_poly]
  rw [column_rec n, add_mul, mul_assoc]
  congr 2
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  have h := Finset.mem_antidiagonal.mp hu
  rw [show n+1 = u.2+1+u.1 by omega, pow_add]
  ring

def value (n : ℕ) (b : Bool) (k : ℕ) (c : Bool) (z : ℝ) :=
  (clearedPoly n b k c).eval z / (1-z)^(n+1)

theorem value_rec (n : ℕ) (b : Bool) (k : ℕ) (c : Bool) {z : ℝ} (hz : 1-z ≠ 0) :
    value n b k c z = coeff n (front b k c) +
      z * ∑ u ∈ antidiagonal n, coeff u.1 (ratio ^ size b k) * value u.2 b k c z := by
  unfold value
  rw [clear_rec n]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum]
  rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hz), mul_div_assoc, div_eq_mul_inv, Finset.sum_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro u hu
  have h := Finset.mem_antidiagonal.mp hu
  rw [show n+1 = u.2+1+u.1 by omega, pow_add]
  field_simp

def rational (b : Bool) (k : ℕ) (c : Bool) (z : ℝ) : PowerSeries ℝ :=
  mk fun n => value n b k c z

theorem rational_identity (b : Bool) (k : ℕ) (c : Bool) {z : ℝ} (hz : 1-z ≠ 0) :
    (1-C z * ratio ^ size b k) * rational b k c z = front b k c := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  rw [map_sub, coeff_C_mul, coeff_mul]
  simp only [rational, coeff_mk]
  exact sub_eq_of_eq_add (value_rec n b k c hz)

theorem kernel_eval (m : ℕ) (b : Bool) (k : ℕ) (c : Bool) {z : ℝ} (hz : 1-z ≠ 0) :
    (kernel m b k c).eval z = (1-z)^(m+2) * coeff (m+1) (rational b k c z) := by
  rw [rational, coeff_mk, value]
  simp only [clearedPoly]
  field_simp

end
end GesselZhuang.Joint
