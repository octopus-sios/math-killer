import Conjectures.GesselZhuang.Extraction
import Conjectures.GesselZhuang.Runs

/-!
# The first mixed rows, as finite signed kernel combinations

No pole locations, roots of unity or analytic assumptions are used.
The extraction uses the constant and linear terms after shifting out the
valuation of the horizontal power series. The run rows then follow by
complementation and the bijections for the elementary rows.
-/

namespace GesselZhuang.Joint
noncomputable section

def scalar (b : Bool) : ℝ := if b then 2 else 1

open PowerSeries in
theorem weight_shift (m : ℕ) (b : Bool) (k r : ℕ) :
    weight m b k r = if b.toNat+r ≤ k then
      scalar b * 4^r * coeff (k-(b.toNat+r))
        (geom^(m+2) * (1+X)^(m+1-2*r-b.toNat)) else 0 := by
  let F := geom^(m+2) * (1+X)^(m+1-2*r-b.toNat)
  have he : geom^(m+2) * ((if b then 2*X else 1) * (4*X)^r *
      (1+X)^(m+1-2*r-b.toNat)) = X^(b.toNat+r) * (C (scalar b * 4^r) * F) := by
    unfold F
    cases b <;> simp [scalar, pow_add, mul_pow, map_ofNat] <;> ring
  rw [weight, he, coeff_X_pow_mul', coeff_C_mul]

theorem weight_first (m : ℕ) (b : Bool) (r : ℕ) :
    weight m b b.toNat r = if r = 0 then scalar b else 0 := by
  rw [weight_shift]
  by_cases e : r = 0
  · simp [e, PowerSeries.coeff_zero_eq_constantCoeff_apply, geom]
  · simp [e, show ¬b.toNat+r ≤ b.toNat by omega]

def correction (m : ℕ) (b : Bool) : ℝ := 2 * (m+1 : ℝ) + (if b then 0 else 1)

theorem weight_second (m : ℕ) (b : Bool) (r : ℕ) :
    weight m b (b.toNat+1) r =
      (if r = 0 then scalar b * correction m b else 0) +
      (if r = 1 then scalar b * 4 else 0) := by
  rw [weight_shift]
  rcases r with _ | _ | r
  · cases b <;> simp [scalar, correction, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow,
      PowerSeries.coeff_one, geom] <;> ring
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, geom]
  · simp [show ¬b.toNat+r.succ.succ ≤ b.toNat+1 by omega]

open Polynomial

def slice (m : ℕ) (b L : Bool) (r : ℕ) : Polynomial ℝ :=
  ∑ p : Perm m, if rises b (desc p) = r then Labels.numerator (!L) (desc p.symm) else 0

def K (m : ℕ) (L : Bool) (s : ℕ) : Polynomial ℝ :=
  kernel m (decide (s % 2 = 0)) (s/2) (!L)

theorem base (m : ℕ) (b L : Bool) :
    kernel m b b.toNat (!L) = C (scalar b) * slice m b L 0 := by
  rw [finite_expansion, slice, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [weight_first]
  split <;> simp

theorem second (m : ℕ) (b L : Bool) :
    kernel m b (b.toNat+1) (!L) =
      C (correction m b) * kernel m b b.toNat (!L) +
      C (scalar b * 4) * slice m b L 1 := by
  rw [base, finite_expansion, slice, slice, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [weight_second]
  split_ifs <;> simp [map_add, map_mul] <;> ring

def T (z : ℝ) : ℝ := 4*z/(1+z)^2

def normRow (m : ℕ) (fam : Family) (k : ℕ) (z : ℝ) : ℝ :=
  (1+z)^(m+1+(!left fam).toNat) * (row m fam k).eval (T z)

def peakFamily (b L : Bool) : Family :=
  if b then (if L then .d else .a) else (if L then .b else .c)

theorem norm_peak (m : ℕ) (b L : Bool) (r : ℕ) {z : ℝ} (hz : 1+z ≠ 0) :
    normRow m (peakFamily b L) r z = scalar (!L) * (slice m b L r).eval z := by
  rw [normRow, T, Labels.column_transform _ _ _ hz, slice, eval_finsetSum]
  cases b <;> cases L <;> simp [scalar, peakFamily, stat, left, pk, lpk, apply_ite]

theorem first_peak (m : ℕ) (b L : Bool) {z : ℝ} (hz : 1+z ≠ 0) :
    scalar b * 4 * normRow m (peakFamily b L) 1 z =
      scalar (!L) * ((kernel m b (b.toNat+1) (!L)).eval z -
        correction m b * (kernel m b b.toNat (!L)).eval z) := by
  rw [norm_peak _ _ _ _ hz, second, eval_add, eval_mul, eval_C, eval_mul, eval_C]
  ring

theorem first_left (m : ℕ) (L : Bool) {z : ℝ} (hz : 1+z ≠ 0) :
    4 * normRow m (if L then .b else .c) 1 z =
      scalar (!L) * ((K m L 3).eval z - (2*(m+1:ℝ)+1)*(K m L 1).eval z) := by
  have he := first_peak m false L hz
  simp only [scalar, Bool.false_eq_true, ite_false, correction, one_mul] at he
  exact he

theorem first_interior (m : ℕ) (L : Bool) {z : ℝ} (hz : 1+z ≠ 0) :
    8 * normRow m (if L then .d else .a) 1 z =
      scalar (!L) * ((K m L 4).eval z - 2*(m+1:ℝ)*(K m L 2).eval z) := by
  have he := first_peak m true L hz
  simp only [show scalar true = 2 from rfl, show (2:ℝ)*4 = 8 by norm_num,
    correction, ite_true, add_zero] at he
  exact he

private theorem first_base (m : ℕ) (L : Bool) {z : ℝ} (hz : 1+z ≠ 0) :
    normRow m (if L then .b else .c) 0 z = scalar (!L) * (K m L 1).eval z := by
  change normRow m (peakFamily false L) 0 z =
    scalar (!L) * (kernel m false false.toNat (!L)).eval z
  rw [norm_peak _ _ _ _ hz, base]
  simp [scalar]

private theorem second_base (m : ℕ) (L : Bool) {z : ℝ} (hz : 1+z ≠ 0) :
    2 * normRow m (if L then .d else .a) 0 z = scalar (!L) * (K m L 2).eval z := by
  change 2 * normRow m (peakFamily true L) 0 z =
    scalar (!L) * (kernel m true true.toNat (!L)).eval z
  rw [norm_peak _ _ _ _ hz, base, eval_mul, eval_C]
  simp only [scalar, ite_true]
  ring

private theorem run_relation (m : ℕ) (L : Bool) (z : ℝ) :
    normRow m (if L then .f else .e) 3 z =
    normRow m (if L then .b else .c) 1 z -
    normRow m (if L then .d else .a) 0 z +
    normRow m (if L then .b else .c) 0 z := by
  have hc : row m .c 1 = row m .e 2 + row m .e 3 := row_c_via_runs _ _
  have hb : row m .b 1 = row m .f 2 + row m .f 3 := row_b_via_runs _ _
  cases L <;> simp [normRow, left, hb, hc, row_e_two, row_f_two, row_a,
    row_d, row_c, row_b] <;> ring

theorem first_run (m : ℕ) (L : Bool) {z : ℝ} (hz : 1+z ≠ 0) :
    4 * normRow m (if L then .f else .e) 3 z =
      scalar (!L) * ((K m L 3).eval z - 2*(K m L 2).eval z +
        (3-2*(m+1:ℝ)) * (K m L 1).eval z) := by
  rw [run_relation]
  linear_combination first_left m L hz - 2 * second_base m L hz + 4 * first_base m L hz

private theorem br_relation (m : ℕ) (hm : 0 < m) (z : ℝ) :
    normRow m .g 3 z = 2 * normRow m .e 3 z - 2 * normRow m .a 0 z +
      4 * normRow m .c 0 z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hg := (first_run_rows m).2.2
  simp [normRow, left, hg, row_a, row_c]
  ring

theorem first_birun (m : ℕ) (hm : 0 < m) {z : ℝ} (hz : 1+z ≠ 0) :
    normRow m .g 3 z = (K m false 3).eval z - 4*(K m false 2).eval z +
      (11-2*(m+1:ℝ)) * (K m false 1).eval z := by
  rw [br_relation _ hm]
  have h := first_run m false hz
  have h₂ := second_base m false hz
  have h₁ := first_base m false hz
  simp [scalar] at h h₁ h₂
  linear_combination h/2 - 2*h₂ + 4 * h₁

end
end GesselZhuang.Joint
