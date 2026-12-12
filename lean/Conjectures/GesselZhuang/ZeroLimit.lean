import Conjectures.GesselZhuang.WaveLimit

/-!
# The constant removed by centering
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

private theorem choose_limit (b i : ℕ) :
    Tendsto (fun m : ℕ => (((b+(m+1-i)).choose b:ℕ):ℝ)/(m+1:ℝ)^b) atTop
      (𝓝 (1/(b.factorial:ℝ))) := by
  let f (j m : ℕ) := (((b+(m+1-i)-j:ℕ):ℝ))/(m+1:ℝ)
  have he (j : ℕ) (_ : j ∈ range b) : Tendsto (f j) atTop (𝓝 1) := by
    have hu := (size_top.const_div_atTop ((b:ℝ)-i-j)).const_add 1
    rw [add_zero] at hu
    apply hu.congr'
    filter_upwards [eventually_ge_atTop (i+j)] with m hm
    unfold f
    rw [Nat.cast_sub (by omega : j ≤ b+(m+1-i)), Nat.cast_add, Nat.cast_sub
      (by omega : i ≤ m+1), Nat.cast_add, Nat.cast_one]
    field_simp
    <;> ring
  have hh := (tendsto_finsetProd (range b) he).div_const (b.factorial:ℝ)
  simp only [prod_const_one] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro m
  change (∏ j ∈ range b, f j m) / (b.factorial:ℝ) = _
  unfold f
  rw [prod_div_distrib, prod_const, card_range, ← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hb : (0:ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  field_simp

open PowerSeries in
private theorem numerator_coeff (a b n : ℕ) (hn : a ≤ n) :
    coeff n ((1+X : PowerSeries ℝ)^a * geom^(b+1)) =
      ∑ i ∈ range (a+1), (a.choose i : ℝ) * ((b+(n-i)).choose b:ℝ) := by
  rw [add_comm, add_pow, sum_mul, map_sum]
  apply sum_congr rfl
  intro i hi
  have he : i ≤ n := by have := mem_range.mp hi; omega
  rw [one_pow, mul_one, mul_right_comm, ← map_natCast (PowerSeries.C (R := ℝ)),
    mul_comm, coeff_C_mul, coeff_X_pow_mul', ite_eq_left he, geom,
    mk_one_pow_eq_mk_choose_add, coeff_mk]

open PowerSeries in
private theorem numerator_limit (a b : ℕ) :
    Tendsto (fun m : ℕ => scale m (b+1) *
      coeff (m+1) ((1+X : PowerSeries ℝ)^a * geom^(b+1))) atTop
      (𝓝 ((2:ℝ)^a / b.factorial)) := by
  have hh := tendsto_finsetSum (range (a+1)) (fun i _ =>
    (choose_limit b i).const_mul (a.choose i:ℝ))
  have hs : (∑ i ∈ range (a+1), (a.choose i:ℝ)) = 2^a := by
    exact_mod_cast Nat.sum_range_choose a
  rw [← sum_mul, hs, mul_one_div] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop a] with m hm
  rw [numerator_coeff _ _ _ (by omega), mul_sum]
  apply sum_congr rfl
  intro i _
  unfold scale
  rw [pow_succ]
  field_simp

open PowerSeries in
private theorem front_left (r : ℕ) :
    front (decide (r%2=0)) (r/2) false =
      (1+X : PowerSeries ℝ)^(r/2) * geom^poleRank r true := by
  by_cases h : r%2 = 0
  · simp [front, ratio, h, poleRank, mul_pow, show (r+1)/2 = r/2 by omega]
  simp [front, ratio, h, poleRank, mul_pow, show (r+1)/2 = r/2+1 by omega, pow_succ,
    mul_assoc]

theorem H_zero_limit {r : ℕ} (hr : 3 ≤ r) (L : Bool) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun m => scale m (poleRank r L) * H m L r 0) atTop
      (𝓝 (waveFactor r L y * lowMode (poleRank r L) (2*y))) := by
  cases L
  · simp [peak_zero, poleRank, lowMode]
  let b := (r+1)/2-1
  have hb : poleRank r true = b+1 := by simp [poleRank, b]; omega
  have he (m : ℕ) : H m true r 0 =
      PowerSeries.coeff (m+1) ((1+PowerSeries.X : PowerSeries ℝ)^(r/2) * geom^(b+1)) := by
    rw [← hb, ← front_left]
    have h := value_rec (m+1) (decide (r%2=0)) (r/2) false (z := 0) (by norm_num)
    simpa [H, K, value, clearedPoly] using h
  have hu : unitFactor r true * 2^b = 2^(r/2) := by
    by_cases h : r%2=0
    · simp [unitFactor, h, show r/2 = b+1 by unfold b; omega, pow_succ', b]
    simp [unitFactor, h, show b = r/2 by unfold b; omega]
  have hl : waveFactor r true y * lowMode (poleRank r true) (2*y) =
      (2:ℝ)^(r/2)/b.factorial := by
    rw [waveFactor, hb, lowMode, ite_eq_right (by omega), Nat.add_sub_cancel,
      eTerm, mul_pow, ← hu, pow_succ]
    field_simp
  simp_rw [hl, he, hb]
  exact numerator_limit (r/2) b

end
end GesselZhuang.Joint
