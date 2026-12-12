import Conjectures.GesselZhuang.General

/-!
# The sign test for an arbitrary non-elementary row

The samples lie on the open negative ray, ordered from right to left,
starting with a negative value. No assertion here that every row admits
such samples. The test automatically proves that the upper bound on the
degree was sharp, there are no other roots, and all roots are simple.
-/

namespace GesselZhuang
open Finset Polynomial
noncomputable section

def Alternating (P : ℝ[X]) (d : ℕ) : Prop :=
  ∃ x : ℕ → ℝ, x 0 < 0 ∧ (∀ i, i+1 < d → x (i+1) < x i) ∧
    ∀ i, i < d → (-1:ℝ)^i * P.eval (x i) < 0

private theorem located {P : ℝ[X]} {d : ℕ} (h0 : P.eval 0 = 0)
    (h : Alternating P d) :
    ∃ r : Fin d → ℝ, Function.Injective r ∧ (∀ i, r i ≤ 0) ∧
      ∀ i, P.eval (r i) = 0 := by
  obtain ⟨x, hx, hm, hs⟩ := h
  have iv (i : ℕ) (hi : i+1 < d) :
      ∃ u ∈ Set.Ioo (x (i+1)) (x i), P.eval u = 0 := by
    have hu := hs i (by omega)
    have hv := hs (i+1) hi
    rw [pow_succ] at hv
    have cont (Q : ℝ[X]) : Continuous (fun t => Q.eval t) := by
      induction Q using Polynomial.induction_on' with
      | add A B hA hB => simp only [eval_add]; exact hA.add hB
      | monomial n a =>
        simp only [eval_monomial]
        exact continuous_const.mul (continuous_id.pow _)
    have hc := cont P
    have hlt : P.eval (x (i+1)) * P.eval (x i) < 0 := by
      have ha := mul_pos_of_neg_of_neg hu hv
      have he : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by
        rw [← sq, ← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      rw [show (-1:ℝ)^i * P.eval (x i) * ((-1:ℝ)^i * -1 * P.eval (x (i+1))) =
        -((-1:ℝ)^i * (-1:ℝ)^i) * (P.eval (x (i+1)) * P.eval (x i)) by ring, he] at ha
      linarith
    rcases mul_neg_iff.mp hlt with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      first
      | exact intermediate_value_Ioo' (hm _ hi).le hc.continuousOn ⟨h₂,h₁⟩
      | exact intermediate_value_Ioo (hm _ hi).le hc.continuousOn ⟨h₁,h₂⟩
  have ex (i : ℕ) : ∃ t, (i = 0 → t = 0) ∧
      (∀ j, i = j+1 → i < d → t ∈ Set.Ioo (x (j+1)) (x j)) ∧ (i < d → P.eval t = 0) := by
    cases i with
    | zero => exact ⟨0, fun _ => rfl, by simp, fun _ => h0⟩
    | succ i =>
      by_cases hi : i+1 < d
      · obtain ⟨t, hmem, he⟩ := iv i hi
        exact ⟨t, by simp, by rintro j h _; cases h; exact hmem, fun _ => he⟩
      · exact ⟨0, by simp, by intro j h h'; omega, fun _ => h0⟩
  choose t ht hl he using ex
  have sep (i : ℕ) (hi : i < d) : x i < t i := by
    cases i with
    | zero => rwa [ht 0 rfl]
    | succ j => exact (hl _ j rfl hi).1
  have step (i : ℕ) (hi : i+1 < d) : t (i+1) < t i :=
    lt_trans (hl _ i rfl hi).2 (sep i (by omega))
  have mono : StrictAnti (fun i : Fin d => t i.val) := by
    cases d with
    | zero => intro i; exact Fin.elim0 i
    | succ d =>
      apply Fin.strictAnti_iff_succ_lt.mpr
      exact fun i => step i.val i.succ.isLt
  refine ⟨_, mono.injective, ?_, fun i => he i i.isLt⟩
  intro i
  have le := mono.antitone (show (⟨0, by have := i.isLt; omega⟩ : Fin d) ≤ i from Nat.zero_le _)
  exact le.trans (ht 0 rfl).le

theorem grid_test {P : ℝ[X]} {d : ℕ} (hn : P ≠ 0) (hd : P.natDegree ≤ d)
    (hz : P.eval 0 = 0) (h : Alternating P d) :
    Good P ∧ (P.map (algebraMap ℝ ℂ)).roots.Nodup ∧ P.natDegree = d := by
  obtain ⟨r, hr, hnn, he⟩ := located hz h
  let Q := P.map (algebraMap ℝ ℂ)
  have hn' : Q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hn
  let f : Fin d → ℂ := fun i => r i
  have hf : Function.Injective f := Complex.ofReal_injective.comp hr
  have hc : (univ.image f).card = d := by
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  have hsub : univ.image f ⊆ Q.roots.toFinset := by
    intro z hmem
    obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
    rw [Multiset.mem_toFinset, mem_roots hn']
    change (P.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) (r i)) = 0
    rw [eval_map_apply, he, map_zero]
  have hd' : d ≤ Q.roots.toFinset.card := hc ▸ card_le_card hsub
  have hu : Q.roots.card ≤ P.natDegree := (card_roots' _).trans natDegree_map_le
  have hc' := Multiset.toFinset_card_le Q.roots
  have hset := eq_of_subset_of_card_le hsub (by omega)
  refine ⟨?_, ?_, by omega⟩
  · intro z hroot
    have hm : z ∈ Q.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hn']
      exact hroot
    rw [← hset] at hm
    obtain ⟨i, _, rfl⟩ := mem_image.mp hm
    exact ⟨r i, hnn i, rfl⟩
  · change Q.roots.Nodup
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)

/-- Application to the literal permutation polynomial, with no analytic
normalization factors or degree assumptions in the input. -/
theorem row_grid_test (m : ℕ) (fam : Family) (k : ℕ) (hk : 3 ≤ index fam k)
    (hne : ∃ p : Perm m, stat fam p = k)
    (grid : Alternating (row m fam k) (degBound m fam)) :
    Good (row m fam k) ∧ ((row m fam k).map (algebraMap ℝ ℂ)).roots.Nodup ∧
    (row m fam k).natDegree = degBound m fam :=
  grid_test (row_nonzero hne) (degree_bound _ _ _) (simple_origin _ _ _ hk hne).1 grid

end
end GesselZhuang
