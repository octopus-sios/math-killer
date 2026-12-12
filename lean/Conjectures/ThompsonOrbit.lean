import Conjectures.ThompsonSpectral
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Spectral dimension bookkeeping for binary matrices, over a splitting field. -/
namespace ThompsonCyclicMatrix.Binary
open Matrix Module LinearMap Equiv Finset
noncomputable section
variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι K} {z : K}

def E (A : Matrix ι ι K) (z : K) := Module.End.eigenspace A.mulVecLin z
def d (A : Matrix ι ι K) (z : K) := finrank K (E A z)

omit [DecidableEq ι] in
lemma mem {x : ι → K} : x ∈ E A z ↔ A *ᵥ x = z • x :=
  Module.End.mem_eigenspace_iff

lemma dim (A : Matrix ι ι K) (z : K) :
    (A - z • (1 : Matrix ι ι K)).rank + d A z = Fintype.card ι := by
  have he : E A z = ker (A - z • (1 : Matrix ι ι K)).mulVecLin := by
    ext x; rw [mem, mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  unfold Matrix.rank d
  rw [he, finrank_range_add_finrank_ker, finrank_pi]

lemma dt (A : Matrix ι ι K) (z : K) : d Aᵀ z = d A z := by
  have h := dim Aᵀ z
  rw [← rank_transpose, transpose_sub, transpose_transpose, transpose_smul, transpose_one] at h
  exact Nat.add_left_cancel (h.trans (dim A z).symm)

omit [DecidableEq ι] in
lemma witness (h : 0 < d A z) : ∃ x ∈ E A z, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (fun e => h.ne' (Submodule.finrank_eq_zero.mpr e))

omit [DecidableEq ι] in
lemma le_one (L : (ι → K) →ₗ[K] K) (h : ∀ x ∈ E A z, L x = 0 → x = 0) : d A z ≤ 1 := by
  have hi : Function.Injective (L.comp (E A z).subtype) :=
    (injective_iff_map_eq_zero _).mpr fun x e => Subtype.ext (h _ x.property e)
  exact (finrank_le_finrank_of_injective hi).trans_eq (finrank_self K)

omit [DecidableEq ι] in
lemma orth {x y : ι → K} {w : K} (hx : x ∈ E A z) (hy : y ∈ E Aᵀ w)
    (hne : z ≠ w) : y ⬝ᵥ x = 0 := by
  have h := dotProduct_mulVec y A x
  rw [mem.mp hx, ← mulVec_transpose, mem.mp hy, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left hne

def bin (A : Matrix ι ι K) := ∀ i j, A i j ^ 2 = A i j

omit [Fintype ι] [DecidableEq ι] in
lemma bin.tr (ha : bin A) : bin Aᵀ := fun i j => ha j i

lemma bin.perm (ha : bin A) (σ : Perm ι) : bin (A * σ.permMatrix K) := by
  intro i j
  simpa [mul_apply, Perm.permMatrix, PEquiv.toMatrix, ← Equiv.eq_symm_apply] using ha i (σ.symm j)

def bundle (A : Matrix ι ι K) (s : Finset K) := s.sup (E A)

omit [DecidableEq ι] in
lemma dim_bundle (A : Matrix ι ι K) (s : Finset K) :
    finrank K (bundle A s) = ∑ z ∈ s, d A z := by
  classical
  unfold bundle
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hd : Disjoint (E A a) (s.sup (E A)) := by
      rw [Finset.sup_eq_iSup]
      exact (Module.End.eigenspaces_iSupIndep A.mulVecLin).disjoint_biSup
        (y := (s : Set K)) ha
    have h := Submodule.finrank_sup_add_finrank_inf_eq (E A a) (s.sup (E A))
    rw [hd.eq_bot, finrank_bot, add_zero, ih] at h
    rw [sup_insert, sum_insert ha, h]; rfl

omit [DecidableEq ι] in
lemma budget (A : Matrix ι ι K) (s : Finset K) : ∑ z ∈ s, d A z ≤ Fintype.card ι := by
  rw [← dim_bundle, ← finrank_pi K]; exact Submodule.finrank_le _

variable [CharP K 2] [IsAlgClosed K]

omit [DecidableEq ι] in
lemma bin.sq (ha : bin A) (z : K) :
    1 < d A z → 1 < d A (z^2) := by
  let f := frobeniusEquiv K 2
  have aux (x : ι → K) : x ∈ E A z ↔ (f ∘ x) ∈ E A (z^2) := by
    rw [mem, mem, funext_iff, funext_iff]
    apply forall_congr'
    intro i
    rw [← f.injective.eq_iff, Pi.smul_apply, smul_eq_mul, map_mul]
    have he := f.toRingHom.map_mulVec A x i
    have hm : A.map f.toRingHom = A := by ext a b; exact ha a b
    rw [hm] at he
    exact iff_of_eq (congrArg (fun t => t = f z * f (x i)) he)
  intro h; by_contra! h'
  obtain ⟨y,hy⟩ := finrank_le_one_iff.mp h'
  let u := f.symm ∘ y.val
  have eu : f ∘ u = y.val := by ext; simp [u]
  apply h.not_ge
  refine finrank_le_one_iff.mpr ⟨⟨u, (aux _).mpr (eu.symm ▸ y.property)⟩, ?_⟩
  intro v
  obtain ⟨c,hc⟩ := hy ⟨_, (aux _).mp v.property⟩
  refine ⟨f.symm c, Subtype.ext (funext fun i => f.injective ?_)⟩
  change f (f.symm c * f.symm (y.val i)) = f (v.val i)
  rw [map_mul, f.apply_symm_apply, f.apply_symm_apply]
  exact congrFun (congrArg Subtype.val hc) i

def cuts (A : Matrix ι ι K) (z : K) (i j : ι) := ∃ x ∈ E A z, x i ≠ x j

omit [DecidableEq ι] in
lemma bin.cuts_sq (ha : bin A) {i j : ι} (h : ¬ cuts A z i j) :
    ¬ cuts A (z^2) i j := by
  let f := (frobeniusEquiv K 2).symm
  rintro ⟨x,hx,e⟩
  refine h ⟨f ∘ x, mem.mpr ?_, fun ee => e (f.injective ee)⟩
  ext a
  have he := f.toRingHom.map_mulVec A x a
  have hm : A.map f.toRingHom = A := by
    ext b c
    exact (frobeniusEquiv K 2).symm_apply_eq.mpr (ha b c).symm
  rw [hm, mem.mp hx, Pi.smul_apply, smul_eq_mul, map_mul] at he
  have hf : f.toRingHom (z^2) = z := (frobeniusEquiv K 2).symm_apply_apply z
  rw [hf] at he; exact he.symm

end
end ThompsonCyclicMatrix.Binary
