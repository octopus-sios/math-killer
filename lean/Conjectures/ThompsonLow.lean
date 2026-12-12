import Conjectures.ThompsonPeriod
import Conjectures.ThompsonFive

/-! Low-degree polynomials cannot vanish at the nonidentity roots used
on the short cycle. -/
namespace ThompsonCyclicMatrix
open Finset Polynomial
open scoped IntermediateField

variable {F K ι : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

lemma no_root {r k : ℕ} (h : k ≡ 1 [MOD period (Fintype.card F) r])
    (p : F[X]) (hp : p ≠ 0) (hd : p.natDegree ≤ r) {z : K}
    (hk : z^k = 1) (hk0 : 0 < k) (hn : z ≠ 1) : aeval z p ≠ 0 := by
  intro he
  have hi : IsIntegral F z := (show IsAlgebraic F z from ⟨p,hp,he⟩).isIntegral
  let e := (minpoly F z).natDegree
  have he0 : 0 < e := minpoly.natDegree_pos hi
  have her : e ≤ r := (natDegree_le_of_dvd (minpoly.dvd F z he) hp).trans hd
  have hz : z ≠ 0 := by rintro rfl; simp [zero_pow hk0.ne'] at hk
  let L := F⟮z⟯
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hi
  let : Fintype L := Fintype.ofEquiv (Fin (Module.finrank F L) → F)
    (Module.finBasis F L).equivFun.symm.toEquiv
  have hl : Fintype.card L = Fintype.card F ^ e := by
    rw [Module.card_eq_pow_finrank (K := F)]
    rw [IntermediateField.adjoin.finrank hi]
  let g : L := IntermediateField.AdjoinSimple.gen F z
  have hg : g ≠ 0 := fun h => hz (congrArg (fun x : L => (x : K)) h)
  have heq : z^(Fintype.card F ^ e - 1) = 1 := by
    rw [← hl]
    simpa [g,L] using congrArg (fun x : L => (x : K)) (FiniteField.pow_card_sub_one_eq_one g hg)
  let m := Fintype.card F ^ e - 1
  have hm : k ≡ 1 [MOD m] := h.of_dvd (period_dvd he0 her)
  have reduce (i : ℕ) : z^(i%m) = z^i := by
    conv_rhs => rw [← Nat.mod_add_div i m, pow_add, pow_mul, heq, one_pow, mul_one]
  apply hn
  calc z = z^1 := (pow_one z).symm
       _ = z^(1%m) := (reduce 1).symm
       _ = z^(k%m) := by rw [show 1%m = k%m from hm.symm]
       _ = 1 := (reduce k).trans hk

variable [DecidableEq ι] {s t : Finset ι}

lemma short {r : ℕ} (a : Layout s) (b : Layout t) (hd : Disjoint s t)
    (hs : #s ≤ r+1) (hm : #(s ∪ t) ≡ 1 [MOD period (Fintype.card F) r])
    (u : ι → F) (c : F) (ha : ∃ i ∈ s, u i ≠ c) (hb : ∀ i ∈ t, u i = c)
    (z : K) (hz : z^#(s ∪ t) = 1) (hn : z ≠ 1) :
    (a.append b hd).fourier (algebraMap F K ∘ u) z ≠ 0 := by
  obtain ⟨i,hi,hu⟩ := ha
  obtain ⟨j,hj,hij⟩ := a.covers hi
  let w (l) := u (a.atPos l) - c
  let p : F[X] := ∑ l ∈ range #s, C (w l) * X^l
  have hp : p ≠ 0 := by
    intro he
    have e : p.coeff j = 0 := by rw [he, coeff_zero]
    unfold p at e
    rw [finsetSum_coeff, sum_eq_single_of_mem j (mem_range.mpr hj)] at e
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl] at e
      exact hu (by rw [← hij]; exact sub_eq_zero.mp e)
    · intro l _ hl
      rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hl)]
  have hdeg : p.natDegree ≤ r := by
    apply natDegree_sum_le_of_forall_le
    intro l hl
    have := mem_range.mp hl
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  have hk : 0 < #(s ∪ t) := card_pos.mpr ⟨i,mem_union_left _ hi⟩
  let d (i : ι) := algebraMap F K (u i - c)
  rw [shifted _ _ (algebraMap F K c) z hz hn]
  simp only [Function.comp_apply, ← map_sub]
  change (a.append b hd).fourier d z ≠ 0
  rw [fourier_append, fourier_const b (d := 0) (by intro i hi; simp [d,hb i hi]),
      zero_mul, mul_zero, add_zero]
  have he : a.fourier d z = aeval z p := by
    simp [Layout.fourier,d,p,w,map_sum]
  rw [he]
  exact no_root hm p hp hdeg hz hk hn

end ThompsonCyclicMatrix
