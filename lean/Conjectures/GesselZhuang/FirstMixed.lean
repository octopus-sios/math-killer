import Conjectures.GesselZhuang.MixedGrid

/-!
# Unconditional first mixed rows of Gessel–Zhuang 7.1

The seven values of k are 1 for peak and left-peak conditioning
and 3 for runs and biruns. Use the sign grid from size five on.
-/

namespace GesselZhuang
noncomputable section
open Joint Polynomial

def firstCount : Family → ℕ
  | .a | .b | .c | .d => 1
  | .e | .f | .g => 3

theorem first_index (fam : Family) : 3 ≤ index fam (firstCount fam) := by
  cases fam <;> decide

theorem first_mixed_grid {m : ℕ} (hm : 4 ≤ m) (fam : Family)
    (hne : ∃ p : Perm m, stat fam p = firstCount fam) :
    Alternating (row m fam (firstCount fam)) (degBound m fam) := by
  have hn : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hk := first_index fam
  have hpos : 0 < m := by omega
  cases fam
  · refine mixed_grid (r := 4) (a := 2*(m+1:ℝ)) (b := 0) (c := 1/4) hm hk hne
      (.inr ⟨rfl,rfl,rfl⟩) (by norm_num) ?_
    intro z hz
    have h := first_interior m false hz
    norm_num [scalar, firstCount, left, clearedCombo] at h ⊢
    linarith
  · refine mixed_grid (r := 3) (a := 0) (b := -(2*(m+1:ℝ)+1)) (c := 1/4) hm hk hne
      (.inl ⟨rfl, by norm_num [left, cap], abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      (by norm_num) ?_
    intro z hz
    have h := first_left m true hz
    norm_num [scalar, firstCount, left, clearedCombo] at h ⊢
    linarith
  · refine mixed_grid (r := 3) (a := 0) (b := -(2*(m+1:ℝ)+1)) (c := 1/2) hm hk hne
      (.inl ⟨rfl, by norm_num [left, cap], abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      (by norm_num) ?_
    intro z hz
    have h := first_left m false hz
    norm_num [scalar, firstCount, left, clearedCombo] at h ⊢
    linarith
  · refine mixed_grid (r := 4) (a := 2*(m+1:ℝ)) (b := 0) (c := 1/8) hm hk hne
      (.inr ⟨rfl,rfl,rfl⟩) (by norm_num) ?_
    intro z hz
    have h := first_interior m true hz
    norm_num [scalar, firstCount, left, clearedCombo] at h ⊢
    linarith
  · refine mixed_grid (r := 3) (a := 2) (b := 3-2*(m+1:ℝ)) (c := 1/2) hm hk hne
      (.inl ⟨rfl, by norm_num [left, cap], abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      (by norm_num) ?_
    intro z hz
    have h := first_run m false hz
    norm_num [scalar, firstCount, left, clearedCombo] at h ⊢
    linarith
  · refine mixed_grid (r := 3) (a := 2) (b := 3-2*(m+1:ℝ)) (c := 1/4) hm hk hne
      (.inl ⟨rfl, by norm_num [left, cap], abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      (by norm_num) ?_
    intro z hz
    have h := first_run m true hz
    norm_num [scalar, firstCount, left, clearedCombo] at h ⊢
    linarith
  · refine mixed_grid (r := 3) (a := 4) (b := 11-2*(m+1:ℝ)) (c := 1) hm hk hne
      (.inl ⟨rfl, by norm_num [left, cap], abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      (by norm_num) ?_
    intro z hz
    simpa [firstCount, left, clearedCombo] using first_birun m hpos hz

theorem first_mixed_sharp {m : ℕ} (hm : 4 ≤ m) (fam : Family) :
    Good (row m fam (firstCount fam)) ∧
    ((row m fam (firstCount fam)).map (algebraMap ℝ ℂ)).roots.Nodup ∧
    (row m fam (firstCount fam)).natDegree = degBound m fam := by
  have hh : index fam (firstCount fam) ≤ 4 := by cases fam <;> decide
  have hne := exists_stat fam (firstCount fam) (by have := first_index fam; omega) (hh.trans hm)
  exact row_grid_test _ _ _ (first_index fam) hne (first_mixed_grid hm fam hne)

theorem first_mixed (m : ℕ) (fam : Family)
    (hne : ∃ p : Perm m, stat fam p = firstCount fam) :
    Good (row m fam (firstCount fam)) := by
  by_cases hm : 4 ≤ m
  · exact (first_mixed_sharp hm fam).1
  · exact degree_two m fam _ (by unfold degBound; split <;> omega) hne

private theorem small_simple {P : ℝ[X]} (hn : P ≠ 0) (hd : P.natDegree ≤ 2)
    (hz : P.coeff 0 = 0) (ha : 0 < P.coeff 1) (hb : 0 ≤ P.coeff 2) :
    (P.map (algebraMap ℝ ℂ)).roots.Nodup := by
  let a := P.coeff 1
  let b := P.coeff 2
  have he : P = X * (C a + C b * X) := by
    rw [mul_add, mul_comm X (C a), mul_comm X (C b * X), mul_assoc, ← sq]
    ext i
    rw [coeff_add, coeff_C_mul, coeff_C_mul]
    by_cases h : i ≤ 2
    · interval_cases i <;> simp [a, b, hz, coeff_X, coeff_X_pow]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [coeff_X, coeff_X_pow, show i ≠ 2 by omega, show 1 ≠ i by omega]
  have h0 : P.eval 0 = 0 := by rwa [← coeff_zero_eq_eval_zero]
  change 0 < a at ha
  change 0 ≤ b at hb
  rcases hb.eq_or_lt with h | h
  · have hd1 : P.natDegree ≤ 1 := by
      rw [he, ← h, map_zero, zero_mul, add_zero]
      exact natDegree_mul_le.trans (by simp)
    have hg : Alternating P 1 := by
      refine ⟨fun _ => -1, by norm_num, by intros; omega, ?_⟩
      intro i hi
      have : i = 0 := by omega
      simp [this, he, ← h, ha]
    exact (grid_test hn hd1 h0 hg).2.1
  · have hg : Alternating P 2 := by
      refine ⟨fun i => if i = 0 then -a/(2*b) else -(2*a)/b, ?_, ?_, ?_⟩
      · exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      · intro i hi
        have : i = 0 := by omega
        norm_num [this]
        field_simp
        linarith
      · intro i hi
        interval_cases i <;> norm_num [he] <;> field_simp <;>
          nlinarith [sq_pos_of_pos ha]
    exact (grid_test hn hd h0 hg).2.1

theorem first_mixed_simple (m : ℕ) (fam : Family)
    (hne : ∃ p : Perm m, stat fam p = firstCount fam) :
    ((row m fam (firstCount fam)).map (algebraMap ℝ ℂ)).roots.Nodup := by
  by_cases hm : 4 ≤ m
  · exact (first_mixed_sharp hm fam).2.1
  have hd : degBound m fam ≤ 2 := by unfold degBound; split <;> omega
  exact small_simple (row_nonzero hne) ((degree_bound _ _ _).trans hd)
    (zero_constant _ _ _ (first_index fam)) (first_coefficient _ _ _ (first_index fam) hne)
    (coeff_nonnegative _ _ _ _)

end
end GesselZhuang
