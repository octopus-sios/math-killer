import Conjectures.GesselZhuang.Elementary

/-!
For arbitrary rows we bound the degree directly and identify the initial
zero in non-elementary slices.
-/

namespace GesselZhuang
open Finset Polynomial
variable {m : ℕ}

private theorem internal_nonconsecutive (b : Bool) (a : Word m) :
    2 * rises b a ≤ m + (if b then 0 else 1) := by
  induction m generalizing b with
  | zero => simp [rises]
  | succ m ih =>
    let c := a 0
    let d : Word m := fun i => a i.succ
    have e : a = Fin.cons (α := fun _ => Bool) c d := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [c, d]
    rw [e, rises_cons]
    have h := ih c d
    clear e
    generalize c = x at h ⊢
    cases b <;> cases x <;> norm_num [Bool.lt_iff] at h ⊢ <;> omega

def degBound (m : ℕ) (fam : Family) :=
  if left fam then (m+1)/2 else (m+2)/2

theorem degree_bound (m : ℕ) (fam : Family) (k : ℕ) :
    (row m fam k).natDegree ≤ degBound m fam := by
  apply natDegree_sum_le_of_forall_le
  intro p _
  split
  · have h := internal_nonconsecutive false (desc p.symm)
    have h' := internal_nonconsecutive true (desc p.symm)
    unfold degBound wt
    cases left fam <;> simp at * <;> omega
  · simp

theorem nonidentity {fam : Family} (p : Perm m) (h : 3 ≤ index fam (stat fam p)) :
    p ≠ Equiv.refl _ := by
  rintro rfl
  have hl := (lpk_zero_iff_id (Equiv.refl (Fin (m+1)))).mpr rfl
  have hp := (pk_zero (Equiv.refl (Fin (m+1)))).mpr (by simp [Valley, Antitone])
  have hu := (udr_one (Equiv.refl (Fin (m+1)))).mpr rfl
  have hb := (br_one (Equiv.refl (Fin (m+1)))).mpr (by
    simp [Valley, Mountain, Antitone, Monotone])
  cases fam <;> simp [stat, index, hp, hl, hu, hb] at h

theorem zero_constant (m : ℕ) (fam : Family) (k : ℕ) (h : 3 ≤ index fam k) :
    (row m fam k).coeff 0 = 0 := by
  rw [row, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro p _
  split
  next e =>
    have hne : lpk p.symm ≠ 0 := by
      rw [Ne, lpk_zero_iff_id]
      intro he
      apply nonidentity (fam := fam) p (by rwa [e])
      rw [← p.symm_symm, he]
      rfl
    unfold wt
    unfold lpk at hne
    split <;> simp [coeff_X_pow, hne.symm]
  · simp

theorem first_coefficient (m : ℕ) (fam : Family) (k : ℕ)
    (h : 3 ≤ index fam k) (hne : ∃ p : Perm m, stat fam p = k) :
    0 < (row m fam k).coeff 1 := by
  obtain ⟨p,hp⟩ := hne
  let q := Tuple.sort (key (desc p))
  have hd : desc q.symm = desc p := (codes_sort _).desc_eq
  have he : stat fam q.symm = k := by
    rw [← hp]
    cases fam <;> simp [stat, pk, lpk, br, udr, hd]
  have hpk : pk q = 0 := (pk_zero _).mpr (codes_sort _).valley
  have hlpk : lpk q = 1 := by
    have hne' : lpk q ≠ 0 := by
      rw [Ne, lpk_zero_iff_id]
      intro eq
      exact nonidentity (fam := fam) q.symm (by rwa [he]) (by rw [eq]; rfl)
    have hval : Antitone (desc q) := (codes_sort _).valley
    have hu : rises false (desc q) ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      have atZero : ∀ t : Fin m,
          Fin.cons (α := fun _ => Bool) false (desc q) t.castSucc < desc q t →
          t.val = 0 := by
        intro t ht
        cases m with
        | zero => exact Fin.elim0 t
        | succ m =>
          by_contra ht0
          obtain ⟨u,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show t ≠ 0 from fun e => ht0 (congrArg Fin.val e))
          apply (not_lt_of_ge (hval (show u.castSucc < u.succ from Fin.castSucc_lt_succ).le))
          simpa using ht
      exact Fin.ext ((atZero i (mem_filter.mp hi).2).trans (atZero j (mem_filter.mp hj).2).symm)
    unfold lpk at *
    omega
  rw [row, finsetSum_coeff]
  apply Finset.sum_pos'
  · intro r _
    split
    · unfold wt
      split <;> simp [coeff_X_pow] <;> split <;> simp
    · simp
  · refine ⟨q.symm, mem_univ _, ?_⟩
    unfold pk at hpk
    unfold lpk at hlpk
    simp [he, wt, hpk, hlpk]


theorem row_nonzero {m : ℕ} {fam : Family} {k : ℕ} (hne : ∃ p : Perm m, stat fam p = k) :
    row m fam k ≠ 0 := by
  have he : 0 < (row m fam k).eval 1 := by
    rw [row, eval_finsetSum]
    obtain ⟨p,hp⟩ := hne
    apply Finset.sum_pos'
    · intro q _
      split
      · unfold wt
        split <;> simp
      · simp
    · refine ⟨p, mem_univ _, ?_⟩
      rw [ite_eq_left hp]
      unfold wt
      split <;> simp
  intro h
  simp [h] at he

theorem elementary_nonempty (m : ℕ) (fam : Family) (k : ℕ)
    (hk : index fam k ≤ 2) (hne : ∃ p : Perm m, stat fam p = k) :
    Good (row m fam k) :=
  (elementary m fam k hk).resolve_left (row_nonzero hne)

theorem coeff_nonnegative (m : ℕ) (fam : Family) (k i : ℕ) :
    0 ≤ (row m fam k).coeff i := by
  rw [row, finsetSum_coeff]
  apply Finset.sum_nonneg
  intro p _
  split
  · unfold wt
    split <;> simp [coeff_X_pow] <;> split <;> simp
  · simp

theorem simple_origin (m : ℕ) (fam : Family) (k : ℕ) (h : 3 ≤ index fam k)
    (hne : ∃ p : Perm m, stat fam p = k) :
    (row m fam k).eval 0 = 0 ∧ (row m fam k).derivative.eval 0 ≠ 0 := by
  have hh := first_coefficient m fam k h hne
  rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_derivative]
  simp [zero_constant m fam k h, hh.ne']

private theorem low_degree {P : ℝ[X]} (hd : P.natDegree ≤ 2)
    (hz : P.coeff 0 = 0) (hp : 0 < P.coeff 1) (hq : 0 ≤ P.coeff 2) : Good P := by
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
  rw [he]
  apply good_X.mul
  intro z h
  have heval : (a:ℂ) + (b:ℂ) * z = 0 := by simpa using h
  by_cases hb : b = 0
  · have ha : a = 0 := by simpa [hb] using heval
    exact (hp.ne' ha).elim
  · refine ⟨-a/b, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) hq, ?_⟩
    push_cast
    apply (eq_div_iff (by exact_mod_cast hb : (b:ℂ) ≠ 0)).mpr
    linear_combination heval

/-- All rows through size four, plus every inverse-left column through size five. -/
theorem degree_two (m : ℕ) (fam : Family) (k : ℕ) (hd : degBound m fam ≤ 2)
    (hne : ∃ p : Perm m, stat fam p = k) : Good (row m fam k) := by
  by_cases h : index fam k ≤ 2
  · exact elementary_nonempty m fam k h hne
  have hh : 3 ≤ index fam k := by omega
  exact low_degree ((degree_bound _ _ _).trans hd) (zero_constant _ _ _ hh)
    (first_coefficient _ _ _ hh hne) (coeff_nonnegative _ _ _ _)

end GesselZhuang
