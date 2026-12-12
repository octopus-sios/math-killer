import Conjectures.StanleyJackProduct
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Specialization to actual symmetric polynomials

The power-coordinate model maps multiplicatively to the symmetric
polynomials on any finite alphabet. Newton's identities identify the
cycle-index vector with Mathlib's elementary symmetric polynomial.
-/

namespace StanleyJackNearPieri.Power

open Finset Nat.Partition MvPolynomial

noncomputable section

variable (σ : Type*) [Fintype σ] {R : Type*} [Field R] {n m : ℕ}

def specialize (F : Sym R n) : MvPolynomial σ R :=
  ∑ p, C (F p)*psumPart σ R p

theorem specialize_mul (F : Sym R n) (G : Sym R m) :
    specialize σ (mul F G) = specialize σ F * specialize σ G := by
  unfold specialize mul
  simp only [map_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_eq_single (join p q)]
  · simp only [ite_true, map_mul, psumPart, join, Multiset.map_add, Multiset.prod_add]
    ring
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

theorem specialize_one (F : Sym R n) :
    specialize σ (timesOne F) = specialize σ F * psum σ R 1 := by
  let g (p : Nat.Partition (n+1)) := C (timesOne F p)*psumPart σ R p
  let has (p : Nat.Partition (n+1)) := 1 ∈ p.parts
  have ho : (∑ p : {p : Nat.Partition (n+1) // ¬has p}, g p) = 0 := by
    refine sum_eq_zero fun p _ => ?_
    have ht : 1 ∉ p.val.parts := p.property
    simp [g, timesOne, ht]
  change ∑ p, g p = _
  rw [← Fintype.sum_subtype_add_sum_subtype has g, ho, add_zero]
  let e := partitionWithPartEquiv (a := 1) (by decide) (Nat.succ_pos n)
  rw [← Equiv.sum_comp e.symm (fun p => g p.val), specialize, sum_mul]
  refine sum_congr rfl fun q _ => ?_
  have h : timesOne F (e.symm q).val = F q := by
    rw [timesOne, dite_eq_left (e.symm q).property]
    exact congrArg F (e.apply_symm_apply q)
  unfold g
  rw [h]
  simp only [psumPart, e, partitionWithPartEquiv_symm_apply_parts, Multiset.map_cons,
    Multiset.prod_cons]
  ring

omit [Fintype σ] in
private theorem degrees (p : Nat.Partition n) :
    (n : MvPolynomial σ R) =
      ∑ t ∈ antidiagonal n with t.1 < n, C ((p.parts.count t.2 : R)*t.2) := by
  have hs : p.parts.toFinset ⊆ Icc 1 n := by
    intro i hi
    have h := Multiset.mem_toFinset.mp hi
    exact mem_Icc.mpr ⟨p.parts_pos h, le_of_mem_parts h⟩
  have he := sum_multiset_count_of_subset p.parts _ hs
  rw [p.parts_sum] at he
  simp only [smul_eq_mul] at he
  calc
    _ = ∑ i ∈ Icc 1 n, C ((p.parts.count i : R)*i) := by
      simp only [map_mul, map_natCast]
      simpa only [Nat.cast_sum, Nat.cast_mul] using congrArg (fun i : ℕ => (i : MvPolynomial σ R)) he
    _ = _ := by
      refine sum_bij (fun i _ => (n-i,i)) ?_ ?_ ?_ ?_
      · intro i hi
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
        rw [mem_filter, mem_antidiagonal]
        exact ⟨Nat.sub_add_cancel h₂, by dsimp; omega⟩
      · intro i _ j _ h; exact congrArg Prod.snd h
      · rintro ⟨i,j⟩ h
        rw [mem_filter, mem_antidiagonal] at h
        dsimp at h
        exact ⟨j,mem_Icc.mpr ⟨by omega,by omega⟩,by simp [show n-j=i by omega]⟩
      · intros; rfl

variable [CharZero R]

private theorem marked_coeff (j : ℕ) (hj : 1 ≤ j) (hn : j ≤ n)
    (q : Nat.Partition (n-j)) :
    let p := ((partitionWithPartEquiv hj hn).symm q).val
    (p.parts.count j : R)*j*elem R n p =
      (-1:R)^(n+1)*(-1:R)^(n-j)*elem R (n-j) q := by
  have h₁ : (j : R) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have h₂ : (q.parts.count j : R)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (q.parts.count j)
  have hz : (z q.parts : R) ≠ 0 := z_ne q
  have hs : (-1:R)^(n-j)*(-1:R)^(n-j) = 1 := by rw [← mul_pow]; simp
  simp only [elem, partitionWithPartEquiv_symm_apply_parts, Multiset.count_cons_self,
    Multiset.card_cons, z_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [show n + (q.parts.card+1) = n+1+q.parts.card by omega,
    pow_add (-1:R) (n+1), pow_add (-1:R) (n-j)]
  calc
    _ = (-1:R)^(n+1)*(-1:R)^q.parts.card/(z q.parts : R) := by field_simp
    _ = _ := by
      calc
        _ = ((-1:R)^(n+1)*(-1:R)^q.parts.card/(z q.parts : R)) *
            ((-1:R)^(n-j)*(-1:R)^(n-j)) := by rw [hs, mul_one]
        _ = _ := by ring

private theorem marked_sum (R : Type*) [Field R] [CharZero R]
    (j : ℕ) (hj : 1 ≤ j) (hn : j ≤ n) :
    (∑ p : Nat.Partition n,
      C ((p.parts.count j : R)*j) * (C (elem R n p)*psumPart σ R p)) =
      (-1)^(n+1) * ((-1)^(n-j) * specialize σ (elem R (n-j)) * psum σ R j) := by
  let g (p : Nat.Partition n) :=
    C ((p.parts.count j : R)*j) * (C (elem R n p)*psumPart σ R p)
  let has (p : Nat.Partition n) := j ∈ p.parts
  have ho : (∑ p : {p : Nat.Partition n // ¬has p}, g p) = 0 := by
    refine sum_eq_zero fun p _ => ?_
    have ht : p.val.parts.count j = 0 := Multiset.count_eq_zero.mpr p.property
    simp [g, ht]
  change ∑ p, g p = _
  rw [← Fintype.sum_subtype_add_sum_subtype has g, ho, add_zero]
  let e := partitionWithPartEquiv hj hn
  rw [← Equiv.sum_comp e.symm (fun p => g p.val)]
  simp only [specialize, mul_sum, sum_mul]
  refine sum_congr rfl fun q _ => ?_
  unfold g
  rw [← mul_assoc, ← map_mul, marked_coeff j hj hn q]
  simp only [map_mul, map_pow, map_neg, map_one, psumPart, e,
    partitionWithPartEquiv_symm_apply_parts, Multiset.map_cons, Multiset.prod_cons]
  ring

theorem specialize_elem (R : Type*) [Field R] [CharZero R] (n : ℕ) :
    specialize σ (elem R n) = esymm σ R n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      simp [specialize, elem, psumPart, z, esymm_zero]
    have hn : (n : MvPolynomial σ R) ≠ 0 := by exact_mod_cast hz
    apply mul_left_cancel₀ hn
    rw [mul_esymm_eq_sum, specialize, mul_sum, mul_sum]
    simp_rw [fun p : Nat.Partition n =>
      show (n : MvPolynomial σ R) * (C (elem R n p) * psumPart σ R p) = _ from
        congrArg (· * (C (elem R n p) * psumPart σ R p)) (degrees σ p)]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_filter, mem_antidiagonal] at ht
    rw [marked_sum σ R t.2 (by omega) (by omega), show n-t.2 = t.1 by omega, ih _ ht.2]

theorem specialize_near (a : R) (r : ℕ) :
    specialize σ (near a r) =
      C (lower a r) * (esymm σ R (r+1) * esymm σ R 1) +
        C (-((Nat.factorial r : R)*(r+2)*a)) * esymm σ R (r+2) := by
  rw [esymm_one, ← psum_one, ← specialize_elem σ R (r+1), ← specialize_one,
    ← specialize_elem σ R (r+2)]
  unfold specialize near second
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [map_add, map_mul, map_mul]
  ring

end
end StanleyJackNearPieri.Power
