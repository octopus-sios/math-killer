import Conjectures.GesselZhuang.Triangular

/-!
# Inversion with control uniform in the permutation size

For a fixed peak count k, the coefficient k-i places down from the
leading kernel grows at most like n^(k-i), i.e. half the index drop.
The coefficient choice is simultaneous for the two possible columns.
-/
namespace GesselZhuang.Joint
open Polynomial Finset
noncomputable section

def diag (b : Bool) (k : ℕ) := scalar b * 4^k
def down (m : ℕ) (b : Bool) (k j : ℕ) := entry m b j (k-j) / diag b j

theorem diag_pos (b : Bool) (j : ℕ) : 0 < diag b j := by
  have hs : 0 < scalar b := by cases b <;> norm_num [scalar]
  unfold diag
  positivity

theorem down_bound (m : ℕ) (b : Bool) (N k j : ℕ) (hk : k ≤ N) :
    |down m b k j| ≤ (N+1:ℝ)*(m+1+N:ℝ)^(k-j) := by
  obtain ⟨hl,hu⟩ := entry_bound m b j (k-j)
  have hp := diag_pos b j
  rw [down, abs_of_nonneg (div_nonneg hl hp.le), div_le_iff₀ hp, mul_comm _ (diag b j)]
  apply le_trans hu
  apply mul_le_mul_of_nonneg_left _ hp.le
  have he : ((k-j:ℕ):ℝ) ≤ N := by exact_mod_cast (show k-j ≤ N by omega)
  gcongr

private theorem combine (m : ℕ) (b : Bool) (N k : ℕ)
    (a : ℕ → ℕ → ℝ)
    (ha : ∀ j < k, ∀ L,
      C (diag b j) * slice m b L j =
        ∑ i ∈ range (N+1), C (a j i) * kernel m b (b.toNat+i) (!L))
    (hk : k ≤ N) (L : Bool) :
    C (diag b k) * slice m b L k =
    ∑ i ∈ range (N+1), C ((if i = k then 1 else 0) -
      ∑ j ∈ range k, down m b k j * a j i) * kernel m b (b.toNat+i) (!L) := by
  rw [diag, triangular_step]
  simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
    · simp
    · intro i _ h
      simp [h]
  · simp only [map_sum, Finset.sum_mul, map_mul, mul_assoc]
    rw [Finset.sum_comm (s := range (N+1))]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.mul_sum, ← ha j (mem_range.mp hj) L, ← mul_assoc, ← map_mul,
      down, div_mul_cancel₀ _ (diag_pos b j).ne']

private theorem span (m : ℕ) (b : Bool) (N k : ℕ) (hk : k ≤ N) :
    ∃ a : ℕ → ℝ, a k = 1 ∧ (∀ i, k < i → a i = 0) ∧
      (∀ i ≤ k, |a i| ≤ ((N+1:ℝ)^2)^k * (m+1+N:ℝ)^(k-i)) ∧
      ∀ L : Bool, C (diag b k) * slice m b L k =
        ∑ i ∈ range (N+1), C (a i) * kernel m b (b.toNat+i) (!L) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    choose! a ha using (fun j (hj : j < k) => ih j hj (le_trans hj.le hk))
    let error := fun i => ∑ j ∈ range k, down m b k j * a j i
    have zero (i) (hi : k ≤ i) : error i = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [(ha j (mem_range.mp hj)).2.1 i (by have := mem_range.mp hj; omega), mul_zero]
    refine ⟨fun i => (if i = k then 1 else 0) - error i, by simp [zero k le_rfl], ?_, ?_, ?_⟩
    · intro i hi
      simp [zero i hi.le, hi.ne']
    · intro i hi
      let B := (N+1:ℝ)^2
      let M := (m+1+N:ℝ)
      have hb : 1 ≤ B := one_le_pow₀ (by simp)
      have hM : 0 < M := by unfold M; positivity
      have hb' : 0 < B := lt_of_lt_of_le zero_lt_one hb
      rcases hi.eq_or_lt with rfl | hi
      · simp [zero _ le_rfl]; exact one_le_pow₀ hb
      dsimp only
      rw [ite_eq_right hi.ne, zero_sub, abs_neg]
      have hterm (j) (hj : j ∈ range k) :
          |down m b k j * a j i| ≤ (N+1:ℝ)*B^(k-1)*M^(k-i) := by
        have hj' := mem_range.mp hj
        by_cases hij : i ≤ j
        · have hbnd := (ha j hj').2.2.1 i hij
          have hp : B^j ≤ B^(k-1) := pow_le_pow_right₀ hb (by omega)
          rw [abs_mul]
          calc
            _ ≤ ((N+1:ℝ)*M^(k-j)) * (B^j * M^(j-i)) :=
              mul_le_mul (down_bound m b N k j hk) hbnd (abs_nonneg _) (by positivity)
            _ = (N+1:ℝ)*B^j*M^(k-i) := by rw [show k-i = k-j+(j-i) by omega, pow_add]; ring
            _ ≤ _ := by gcongr
        · rw [(ha j hj').2.1 i (by omega), mul_zero, abs_zero]
          positivity
      calc
        |error i| ≤ ∑ j ∈ range k, |down m b k j * a j i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ range k, (N+1:ℝ)*B^(k-1)*M^(k-i) := Finset.sum_le_sum hterm
        _ = (k:ℝ)*((N+1:ℝ)*B^(k-1)*M^(k-i)) := by simp
        _ ≤ (N+1:ℝ)*((N+1:ℝ)*B^(k-1)*M^(k-i)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (show k ≤ N+1 by omega)
        _ = B^k*M^(k-i) := by
          rw [show B^k = B^(k-1)*B by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
          unfold B
          ring
    · exact combine m b N k a (fun j hj => (ha j hj).2.2.2) hk

/-- Finite signed expansion, with simultaneous exact leading coefficient
and lower-coefficient estimates, for every fixed peak/left-peak count. -/
theorem inverse_expansion (m : ℕ) (b : Bool) (k : ℕ) :
    ∃ a : ℕ → ℝ, a k = 1 ∧
      (∀ i ≤ k, |a i| ≤ ((k+1:ℝ)^2)^k * (m+1+k:ℝ)^(k-i)) ∧
      ∀ L : Bool, C (diag b k) * slice m b L k =
        ∑ i ∈ range (k+1), C (a i) * kernel m b (b.toNat+i) (!L) := by
  obtain ⟨a,h,_,he,hf⟩ := span m b k k le_rfl
  exact ⟨a,h,he,hf⟩

end
end GesselZhuang.Joint
