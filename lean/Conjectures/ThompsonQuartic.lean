import Conjectures.ThompsonSpectral

/-! A small polynomial test specific to invertible five by five matrices
over a two-element field. -/
namespace ThompsonCyclicMatrix
open Matrix Polynomial

variable {F : Type*} [Field F] [Fintype F]

lemma bit_cases (hq : Fintype.card F = 2) (a : F) : a = 0 ∨ a = 1 := by
  have he := FiniteField.pow_card a
  rw [hq,sq] at he
  by_cases h : a = 0
  · exact .inl h
  · exact .inr (mul_left_cancel₀ h (he.trans (mul_one a).symm))

private lemma pad (hq : Fintype.card F = 2) (A : Matrix (Fin 5) (Fin 5) F) (hu : IsUnit A)
    (h : minpoly F A ≠ A.charpoly) :
    ∃ p : F[X], p.Monic ∧ p.natDegree = 4 ∧ p.coeff 0 = 1 ∧ aeval A p = 0 := by
  let m := minpoly F A
  have hm : m.Monic := minpoly.monic A.isIntegral
  have hd : m.natDegree ≤ 4 := by
    by_contra! e
    apply h; symm
    apply eq_of_monic_of_dvd_of_natDegree_le hm A.charpoly_monic A.minpoly_dvd_charpoly
    rw [charpoly_natDegree_eq_dim,Fintype.card_fin]; exact e
  have hc : m.coeff 0 = 1 := by
    refine (bit_cases hq _).resolve_left ?_
    intro e
    obtain ⟨q,hq⟩ : m ∣ A.charpoly := A.minpoly_dvd_charpoly
    apply ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero
    rw [A.det_eq_sign_charpoly_coeff,hq,coeff_zero_eq_eval_zero,eval_mul,
      ← coeff_zero_eq_eval_zero,e,zero_mul,mul_zero]
  let r := X + C (1 : F)
  have hr : r.Monic := monic_X_add_C _
  refine ⟨m * r ^ (4-m.natDegree),hm.mul (hr.pow _),?_,?_,?_⟩
  · rw [natDegree_mul hm.ne_zero (pow_ne_zero _ hr.ne_zero),natDegree_pow,
      show r.natDegree = 1 from natDegree_X_add_C _,mul_one]; omega
  · simp [coeff_zero_eq_eval_zero,eval_mul,r,← coeff_zero_eq_eval_zero m,hc]
  · rw [map_mul,show aeval A m = 0 from minpoly.aeval _ _,zero_mul]

def Quartic (A : Matrix (Fin 5) (Fin 5) F) := ∀ a b c : F,
  A ^ 4 + 1 + a • A + b • A ^ 2 + c • A ^ 3 ≠ 0

theorem quartic_iff (hq : Fintype.card F = 2) (A : Matrix (Fin 5) (Fin 5) F) (hu : IsUnit A) :
    Quartic A ↔ minpoly F A = A.charpoly := by
  constructor
  · intro ht
    by_contra e
    obtain ⟨p,hp,hd,hc,he⟩ := pad hq A hu e
    have hl := hp.coeff_natDegree
    rw [hd] at hl
    rw [aeval_eq_sum_range,hd] at he
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc,hl,
      one_smul,pow_zero,pow_one] at he
    apply ht (p.coeff 1) (p.coeff 2) (p.coeff 3)
    rw [← he]; abel
  · intro he a b c h
    let r : F[X] := 1 + C a * X + C b * X^2 + C c * X^3
    have hl : r.natDegree < (X^4 : F[X]).natDegree := by
      rw [natDegree_X_pow]
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      refine max_lt (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
        (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)) ?_)) ?_
      · simp
      all_goals exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
    have hd := natDegree_add_eq_left_of_natDegree_lt hl
    rw [natDegree_X_pow] at hd
    have hm : aeval A (X^4 + r) = 0 := by
      simp only [r,map_add,map_one,map_mul,map_pow,aeval_X,aeval_C,
        Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,← add_assoc]
      exact h
    have hn : X^4 + r ≠ 0 := fun e => by rw [e,natDegree_zero] at hd; contradiction
    have hb := natDegree_le_of_dvd (minpoly.dvd F A hm) hn
    rw [he,charpoly_natDegree_eq_dim,Fintype.card_fin,hd] at hb; omega

end ThompsonCyclicMatrix
