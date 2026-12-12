import Conjectures.GesselZhuang.Inverse

/-!
# Size-independent normalization and the coefficient box

Put the inverse triangular expansions into consecutive alphabet
coordinates. The index of the diagonal is 2k+1 or 2k+2.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

open Polynomial

def linearForm (m r : ℕ) (L : Bool) (a : ℕ → ℝ) (z : ℝ) :=
  (K m L r).eval z + ∑ s ∈ Ico 1 r, a s * (K m L s).eval z

/-- Cleared form of (1). The coefficient box and the positive scalar
are independent of size; the coefficients themselves need not be. -/
def Expansion (r : ℕ) (L : Bool) (F : ℕ → ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 0 ≤ B ∧ ∃ a : ℕ → ℕ → ℝ,
    (∀ m : ℕ, 1 ≤ m → ∀ s ∈ Ico 1 r, |a m s| ≤ B * (m+1:ℝ)^((r-s)/2)) ∧
    ∀ m : ℕ, 1 ≤ m → ∀ z : ℝ, 1+z ≠ 0 → F m z = c * linearForm m r L (a m) z

def alphabetIndex (b : Bool) (i : ℕ) := 2*i+b.toNat+1

private theorem index_eval (m : ℕ) (b L : Bool) (i : ℕ) :
    K m L (alphabetIndex b i) = kernel m b (b.toNat+i) (!L) := by
  unfold K alphabetIndex
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true]
  · rw [decide_eq_false (by omega : ¬ (2*i+0+1)%2=0)]
    congr 1; omega
  rw [decide_eq_true (by omega : (2*i+1+1)%2=0)]
  congr 1; omega

private def spread (b : Bool) (k : ℕ) (a : ℕ → ℝ) (s : ℕ) :=
  ∑ i ∈ range k, if alphabetIndex b i = s then a i else 0

private theorem spread_eq (m : ℕ) (b L : Bool) (k : ℕ) {a : ℕ → ℝ}
    (ha : a k = 1) (z : ℝ) :
    linearForm m (alphabetIndex b k) L (spread b k a) z =
      ∑ i ∈ range (k+1), a i * (kernel m b (b.toNat+i) (!L)).eval z := by
  rw [linearForm, sum_range_succ, ha, one_mul, index_eval, add_comm]
  congr 1
  simp only [spread, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hh : alphabetIndex b i ∈ Ico 1 (alphabetIndex b k) := by
    have := mem_range.mp hi
    rw [mem_Ico]
    unfold alphabetIndex
    omega
  rw [sum_eq_single_of_mem _ hh]
  · rw [ite_eq_left rfl, index_eval]
  intro s _ h
  simp [Ne.symm h]

private theorem spread_bound (m : ℕ) (b : Bool) (k : ℕ) {a : ℕ → ℝ}
    (ha : ∀ i ≤ k, |a i| ≤ ((k+1:ℝ)^2)^k * (m+1+k:ℝ)^(k-i)) (s : ℕ) :
    |spread b k a s| ≤
      (k * (((k+1:ℝ)^2)^k * (k+1:ℝ)^k)) * (m+1:ℝ)^((alphabetIndex b k-s)/2) := by
  have eq (u : ℝ) : (k:ℝ) * u = ∑ _i ∈ range k, u := by simp
  rw [mul_assoc (k:ℝ), eq]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i hi
  split
  · rename_i h
    subst s
    have hu := mem_range.mp hi
    rw [show (alphabetIndex b k-alphabetIndex b i)/2 = k-i by unfold alphabetIndex; omega]
    apply (ha i hu.le).trans
    have hh : (m+1+k:ℝ) ≤ (k+1:ℝ)*(m+1:ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (pow_le_pow_left₀ (by positivity) hh (k-i)).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (by omega)) (by positivity)
  rw [abs_zero]
  positivity

theorem peak_expansion (b L : Bool) (k : ℕ) :
    Expansion (alphabetIndex b k) L (fun m => normRow m (peakFamily b L) k) := by
  choose a ha hb hc using (fun m => inverse_expansion m b k)
  have hs : 0 < scalar (!L) := by cases L <;> norm_num [scalar]
  have hd := diag_pos b k
  refine ⟨scalar (!L)/diag b k, div_pos hs hd, k * (((k+1:ℝ)^2)^k * (k+1:ℝ)^k),
    by positivity, fun m => spread b k (a m),
    fun m _ s _ => spread_bound m b k (hb m) s, ?_⟩
  intro m _ z hz
  have hh := congrArg (eval z) (hc m L)
  simp only [eval_mul, eval_C, eval_finsetSum] at hh
  dsimp only
  rw [norm_peak _ _ _ _ hz, spread_eq m b L k (ha m), ← hh]
  field_simp

end
end GesselZhuang.Joint
