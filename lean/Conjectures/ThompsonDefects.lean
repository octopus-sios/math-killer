import Conjectures.ThompsonPartition

/-! Fourier tests for a small number of defects in a constant background. -/
namespace ThompsonCyclicMatrix
open Finset
variable {ι K : Type*} [Field K] [DecidableEq ι] {u v : ι → K}
  {s : Finset ι}

omit [DecidableEq ι] in
lemma shifted (a : Layout s) (w : ι → K) (c z : K) (hz : z^#s = 1) (hn : z ≠ 1) :
    a.fourier w z = ∑ t ∈ range #s, (w (a.atPos t) - c) * z^t := by
  have he : ∑ t ∈ range #s, z^t = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hn)
    rw [geom_sum_mul, hz, sub_self]
  simp only [Layout.fourier, sub_mul, sum_sub_distrib, ← mul_sum, he, mul_zero, sub_zero]

lemma one_defect (a : Layout s) {i : ι} (hi : i ∈ s) {c : K} (hu : u i ≠ c)
    (hw : ∀ j ∈ s, j ≠ i → u j = c) (z : K) (hz : z^#s = 1) (hn : z ≠ 1) :
    a.fourier u z ≠ 0 := by
  obtain ⟨t, ht, he⟩ := a.covers hi
  have h0 : z ≠ 0 := by
    rintro rfl
    simp [zero_pow (show #s ≠ 0 by omega)] at hz
  rw [shifted a u c z hz hn, sum_eq_single_of_mem t (mem_range.mpr ht), he]
  · exact mul_ne_zero (sub_ne_zero.mpr hu) (pow_ne_zero _ h0)
  · intro j hj h
    have hj' := mem_range.mp hj
    rw [hw _ (a.mem _ hj') (fun hh => h (a.inj _ hj' _ ht (hh.trans he.symm))),
      sub_self, zero_mul]

variable [Fintype ι] [Nonempty ι]

theorem notThin (h : ¬Good u v) (c : K) :
    ∃ i j, i ≠ j ∧ u i ≠ c ∧ u j ≠ c := by
  obtain ⟨i,_,hi⟩ := varies h c
  by_contra! hh
  have hw (j) (hj : j ≠ i) : u j = c := hh i j (Ne.symm hj) hi
  have hc : c ≠ 0 := by
    rintro rfl
    exact h (supported (w := v i) (fun j hj => by
      by_cases e : j = i
      · rw [e]
      · exact False.elim (hj (hw j e)))).flip
  obtain ⟨j,hj,hj'⟩ := varies h (u i)
  have he : j ≠ i := fun e => hj' (by rw [e])
  let s : Finset ι := {j}
  have hmem : i ∈ sᶜ := by simp [s, Ne.symm he]
  apply h
  refine twoFlex u v (Layout.any s) (Layout.any sᶜ) (by simp [s]) (card_pos.mpr ⟨i,hmem⟩)
    ?_ ?_ (.inl (by simpa [s] using hj))
  · intro z hz
    by_cases h1 : z = 1
    · -- The singleton can force the charge at 1 even if the complement sum vanishes.
      subst z
      exact .inr ⟨rfl, by simpa [s, hw j he] using hc⟩
    · exact .inl (one_defect _ hmem hi (fun a _ => hw a) z hz h1)
  · intro z hz hn
    simp [s] at hz
    contradiction

end ThompsonCyclicMatrix
