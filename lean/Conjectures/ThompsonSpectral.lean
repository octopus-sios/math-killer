import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! A geometric-multiplicity certificate, with descent, normalization and transposition
for Thompson's column-ordering problem. -/

namespace ThompsonCyclicMatrix
open Matrix Polynomial Module LinearMap Equiv

variable {ι K F : Type*} [Field F] [Field K] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma ker_bound (f g : Module.End K (ι → K)) :
    finrank K (ker (f.comp g)) ≤ finrank K (ker f) + finrank K (ker g) := by
  let S := ker (f.comp g)
  let r := g.comp S.subtype
  have hr : r.range ≤ ker f := by
    rintro _ ⟨x, rfl⟩
    exact x.property
  have hk : finrank K (ker r) ≤ finrank K (ker g) := by
    let h : ker r →ₗ[K] ker g :=
      (S.subtype.comp (ker r).subtype).codRestrict _ (fun x => x.property)
    exact finrank_le_finrank_of_injective (f := h) (fun x y e =>
      Subtype.ext (Subtype.ext (congrArg (fun t : ker g => t.val) e)))
  exact (r.finrank_range_add_finrank_ker.symm.le.trans
    (Nat.add_le_add (Submodule.finrank_mono hr) hk))

/-- The test at every scalar (over the splitting field). -/
def Simple (A : Matrix ι ι K) : Prop :=
  ∀ z : K, Fintype.card ι ≤ (A - z • (1 : Matrix ι ι K)).rank + 1

omit [DecidableEq ι] in
private lemma dim_iff (A : Matrix ι ι K) :
    Fintype.card ι ≤ A.rank + 1 ↔ finrank K (ker A.mulVecLin) ≤ 1 := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at h
  unfold Matrix.rank
  omega

private lemma degree_bound [IsAlgClosed K] (A : Matrix ι ι K) (h : Simple A)
    (p : K[X]) (hp : p.Monic) (ha : aeval A p = 0) : Fintype.card ι ≤ p.natDegree := by
  have aux (s : Multiset K) :
      finrank K (ker (aeval A ((s.map fun z => X - C z).prod)).mulVecLin) ≤ s.card := by
    induction s using Multiset.induction_on with
    | empty => rw [Multiset.map_zero, Multiset.prod_zero, _root_.map_one, mulVecLin_one]; rw [ker_id, finrank_bot]; simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, mulVecLin_mul,
        map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Multiset.card_cons,
        add_comm]
      exact (ker_bound _ _).trans (Nat.add_le_add ((dim_iff _).mp (h a)) ih)
  have hs := IsAlgClosed.splits p
  have ht := aux p.roots
  rw [← hs.eq_prod_roots_of_monic hp, ha, ← hs.natDegree_eq_card_roots] at ht
  rw [mulVecLin_zero, ker_zero, finrank_top, finrank_pi] at ht; exact ht

theorem cyclic_of_simple [Algebra F K] [IsAlgClosed K] (A : Matrix ι ι F)
    (h : Simple (A.map (algebraMap F K))) : minpoly F A = A.charpoly := by
  symm
  have hm := minpoly.monic A.isIntegral
  apply eq_of_monic_of_dvd_of_natDegree_le hm A.charpoly_monic A.minpoly_dvd_charpoly
  rw [charpoly_natDegree_eq_dim, ← natDegree_map (f := algebraMap F K)]
  apply degree_bound _ h _ (hm.map _)
  let φ : Matrix ι ι F →ₐ[F] Matrix ι ι K := (Algebra.ofId F K).mapMatrix
  rw [aeval_map_algebraMap]
  change aeval (φ A) (minpoly F A) = 0
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

lemma simple_smul (A : Matrix ι ι K) (h : Simple A) {c : K} (hc : c ≠ 0) :
    Simple (c • A) := by
  intro z
  have h' := h (z / c)
  have e : A - (z / c) • (1 : Matrix ι ι K) =
      (c⁻¹ • (1 : Matrix ι ι K)) * (c • A - z • (1 : Matrix ι ι K)) := by
    rw [smul_mul_assoc, one_mul, smul_sub, inv_smul_smul₀ hc, smul_smul, div_eq_mul_inv,
      mul_comm z]
  rw [e] at h'
  exact h'.trans (Nat.add_le_add_right (rank_mul_le_right _ _) _)

def Good (u v : ι → K) : Prop :=
  ∃ σ : Perm ι, Simple ((1 + vecMulVec u v) * σ.permMatrix K)

lemma Good.flip {u v : ι → K} (h : Good u v) : Good v u := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ⁻¹, fun z => ?_⟩
  have h := hσ z
  rw [← rank_transpose, transpose_sub, transpose_smul, transpose_one, transpose_mul,
    transpose_permMatrix, transpose_add, transpose_one, transpose_vecMulVec] at h
  let B := (1 + vecMulVec v u) * σ⁻¹.permMatrix K - z • (1 : Matrix ι ι K)
  have e : σ⁻¹.permMatrix K * (1 + vecMulVec v u) - z • (1 : Matrix ι ι K) =
      σ⁻¹.permMatrix K * B * σ.permMatrix K := by
    unfold B
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc, ← permMatrix_mul,
      mul_inv_cancel, permMatrix_one, mul_one, smul_mul_assoc, one_mul,
      Matrix.mul_sub, mul_smul_comm, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  rw [e] at h
  exact h.trans (Nat.add_le_add_right
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) _)



omit [DecidableEq ι] in
private lemma outer_of_rank (A : Matrix ι ι F) (hr : A.rank ≤ 1) :
    ∃ u v, A = vecMulVec u v := by
  rw [rank_eq_finrank_span_cols] at hr
  obtain ⟨u, hu⟩ := finrank_le_one_iff.mp hr
  have h (i : ι) : ∃ c : F, c • u.val = A.col i := by
    obtain ⟨c, hc⟩ := hu ⟨A.col i, Submodule.subset_span (Set.mem_range_self i)⟩
    exact ⟨c, congrArg (fun t => t.val) hc⟩
  choose v hv using h
  refine ⟨u.val, v, ?_⟩
  ext i j
  exact (congrFun (hv j) i).symm.trans (mul_comm _ _)

/-- It suffices to find orders for the two factors, after embedding in a splitting field. -/
theorem rank_one_reduction [Algebra F K] [IsAlgClosed K]
    (A : Matrix ι ι F) (Q : Perm ι) {c : F} (hc : c ≠ 0)
    (hr : (A - c • Q.permMatrix F).rank ≤ 1)
    (H : ∀ u v : ι → F, Good (algebraMap F K ∘ u) (algebraMap F K ∘ v)) :
    ∃ σ : Perm ι, minpoly F (A * σ.permMatrix F) = (A * σ.permMatrix F).charpoly := by
  let B := A * Q⁻¹.permMatrix F
  have hB : (B - c • (1 : Matrix ι ι F)).rank ≤ 1 := by
    have hh := (rank_mul_le_left _ (Q⁻¹.permMatrix F)).trans hr
    rw [Matrix.sub_mul, smul_mul_assoc, ← permMatrix_mul, inv_mul_cancel, permMatrix_one] at hh
    exact hh
  obtain ⟨u, v, huv⟩ := outer_of_rank _ hB
  have e : B = c • (1 + vecMulVec (c⁻¹ • u) v) := by
    rw [sub_eq_iff_eq_add.mp huv, smul_add, add_comm]
    congr 1
    ext i j
    simp [vecMulVec, ← mul_assoc, hc]
  obtain ⟨σ, hσ⟩ := H (c⁻¹ • u) v
  refine ⟨σ * Q⁻¹, cyclic_of_simple (K := K) _ ?_⟩
  rw [permMatrix_mul, ← Matrix.mul_assoc, show A * _ = B from rfl, e, smul_mul_assoc]
  have h := simple_smul _ hσ ((map_ne_zero (algebraMap F K)).mpr hc)
  convert h using 1
  ext i j
  simp [mul_apply, vecMulVec, one_apply, Perm.permMatrix, PEquiv.toMatrix, apply_ite, map_sum]

/-- Scalar reading of an eigendirection of the perturbed permutation. -/
def charge (v : ι → K) (σ : Perm ι) (x : ι → K) : K := ∑ i, v i * x (σ i)

def Recurs (σ : Perm ι) (u x : ι → K) (z c : K) : Prop :=
  ∀ i, x (σ i) + u i * c = z * x i

theorem good_of_test (u v : ι → K) (σ : Perm ι)
    (h : ∀ z : K, ∃ l : (ι → K) →ₗ[K] K, ∀ x : ι → K,
      Recurs σ u x z (charge v σ x) → l x = 0 → x = 0) : Good u v := by
  refine ⟨σ, fun z => (dim_iff _).mpr ?_⟩
  obtain ⟨l, hl⟩ := h z
  let A := (1 + vecMulVec u v) * σ.permMatrix K - z • (1 : Matrix ι ι K)
  let f := l.comp (ker A.mulVecLin).subtype
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply Subtype.ext
    apply hl _ _ hx
    have he : A *ᵥ x.val = 0 := x.property
    unfold A at he
    rw [sub_mulVec, ← mulVec_mulVec, add_mulVec, permMatrix_mulVec, one_mulVec,
      vecMulVec_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at he
    intro i
    exact congrFun he i
  exact (finrank_le_finrank_of_injective hi).trans_eq (finrank_self K)

end ThompsonCyclicMatrix
