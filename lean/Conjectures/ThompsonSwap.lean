import Conjectures.ThompsonOrbit

/-! Rank improvement by transpositions. Work with the pencil zP − A before
multiplying on the right, so that the two sides of the test are symmetric. -/
namespace ThompsonCyclicMatrix.Binary
open Matrix Module LinearMap Equiv Finset
noncomputable section
variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι K} {z : K}

def Z (A : Matrix ι ι K) (z : K) (σ : Perm ι) :=
  ker (A - z • σ.permMatrix K).mulVecLin

lemma mz {x : ι → K} {σ : Perm ι} : x ∈ Z A z σ ↔ A *ᵥ x = z • (x ∘ σ) := by
  unfold Z; rw [mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, permMatrix_mulVec, sub_eq_zero]

lemma dz (A : Matrix ι ι K) (z : K) (σ : Perm ι) :
    finrank K (Z A z σ) = d (A * σ⁻¹.permMatrix K) z := by
  have he (σ : Perm ι) (M : Matrix ι ι K) : (M * σ.permMatrix K).rank = M.rank := by
    refine le_antisymm (rank_mul_le_left _ _) ?_
    have h := rank_mul_le_left (M * σ.permMatrix K) (σ⁻¹.permMatrix K)
    rwa [Matrix.mul_assoc, ← permMatrix_mul, inv_mul_cancel, permMatrix_one, mul_one] at h
  have h := dim (A * σ⁻¹.permMatrix K) z
  rw [← he σ, Matrix.sub_mul, Matrix.mul_assoc, ← permMatrix_mul, mul_inv_cancel,
    permMatrix_one, mul_one, smul_mul_assoc, one_mul] at h
  unfold Matrix.rank at h
  exact Nat.add_left_cancel ((finrank_range_add_finrank_ker _).trans ((finrank_pi K).trans h.symm))

lemma zt (A : Matrix ι ι K) (z : K) (σ : Perm ι) :
    finrank K (Z Aᵀ z σ⁻¹) = finrank K (Z A z σ) := by
  have h := (Aᵀ - z • σ⁻¹.permMatrix K).mulVecLin.finrank_range_add_finrank_ker
  have hr : (Aᵀ - z • σ⁻¹.permMatrix K).rank = (A - z • σ.permMatrix K).rank := by
    rw [← rank_transpose, transpose_sub, transpose_transpose, transpose_smul,
      transpose_permMatrix, inv_inv]
  unfold Matrix.rank at hr
  rw [hr] at h
  exact Nat.add_left_cancel (h.trans (finrank_range_add_finrank_ker _).symm)

def edge (A : Matrix ι ι K) (z : K) (i j : ι) := cuts A z i j ∧ cuts Aᵀ z i j

variable {i j k : ι}
omit [DecidableEq ι] in
lemma cuts.rev (h : cuts A z i j) : cuts A z j i := by
  obtain ⟨x,hx,e⟩ := h; exact ⟨x,hx,e.symm⟩

omit [DecidableEq ι] in
lemma edge.rev (h : edge A z i j) : edge A z j i := ⟨h.1.rev,h.2.rev⟩
omit [DecidableEq ι] in
lemma edge.tr (h : edge A z i j) : edge Aᵀ z i j :=
  ⟨h.2, by rw [transpose_transpose]; exact h.1⟩
omit [DecidableEq ι] in
lemma edge.ne (h : edge A z i j) : i ≠ j := by
  obtain ⟨_,_,he⟩ := h.1; exact fun e => he (by rw [e])

lemma edge_exists (hd : 1 < d A z) : ∃ i j, edge A z i j := by
  have aux {M : Matrix ι ι K} (h : 1 < d M z) :
      ∃ x ∈ E M z, ∃ i j, x i ≠ x j := by
    by_contra! hh
    apply h.not_ge
    obtain ⟨u,hu,nu⟩ := witness (by omega : 0 < d M z)
    obtain ⟨i,_⟩ := Function.ne_iff.mp nu
    exact le_one (LinearMap.proj i) (fun x hx he => funext fun j => (hh _ hx j i).trans he)
  obtain ⟨x,hx,i,j,hij⟩ := aux hd
  obtain ⟨y,hy,k,l,hkl⟩ := aux (M := Aᵀ) (by rwa [dt])
  suffices ∃ a b, x a ≠ x b ∧ y a ≠ y b by
    obtain ⟨a,b,h,g⟩ := this; exact ⟨a,b,⟨x,hx,h⟩,y,hy,g⟩
  by_contra! hh
  have ht (a) : y a = y j := by
    by_cases h : x a = x j
    · exact (hh a i (h ▸ Ne.symm hij)).trans (hh _ _ hij)
    · exact hh a j h
  exact hkl ((ht k).trans (ht l).symm)

def D (i j : ι) : ι → K := Pi.single i 1 - Pi.single j 1

lemma dotD (x : ι → K) (i j : ι) : x ⬝ᵥ D i j = x i - x j := by
  simp [D, dotProduct_sub, dotProduct_single]

omit [Fintype ι] in
lemma swap_eq (x : ι → K) (h : i ≠ j) :
    x ∘ swap i j = x - (x i - x j) • D i j := by
  ext a
  by_cases ha : a = i
  · subst a; simp [D, h]
  by_cases hb : a = j
  · subst a; simp [D, h.symm]
  simp [swap_apply_of_ne_of_ne ha hb, D, ha, hb]

lemma swap_sub (hz : z ≠ 0) (hl : cuts Aᵀ z i j) :
    ∀ x ∈ Z A z (swap i j), x ∈ E A z ∧ x i = x j := by
  obtain ⟨y,hy,e⟩ := hl
  have hn : i ≠ j := fun h => e (by rw [h])
  intro x hx
  have hx' := mz.mp hx
  rw [swap_eq x hn] at hx'
  have h := dotProduct_mulVec y A x
  rw [hx', ← mulVec_transpose, mem.mp hy, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotD] at h
  have h' := sub_eq_self.mp (mul_left_cancel₀ hz h)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr e))
  exact ⟨mem.mpr (by simpa [he] using hx'),he⟩

lemma swap_drop (hz : z ≠ 0) (h : edge A z i j) :
    finrank K (Z A z (swap i j)) < d A z := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (fun x hx => (swap_sub hz h.2 x hx).1) ?_
  obtain ⟨x,hx,e⟩ := h.1
  exact fun eq => e (swap_sub hz h.2 x (eq.symm ▸ hx)).2

lemma swap_small (hd : d A z = 0) (i j : ι) :
    finrank K (Z A z (swap i j)) ≤ 1 := by
  let L : (ι → K) →ₗ[K] K := (LinearMap.proj i : (ι → K) →ₗ[K] K) - LinearMap.proj j
  have hi : Function.Injective (L.comp (Z A z (swap i j)).subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    change x.val i - x.val j = 0 at h
    have e : x.val ∘ swap i j = x.val := by
      by_cases he : i = j
      · simp [he]
      rw [swap_eq _ he, h, zero_smul, sub_zero]
    have hm := mz.mp x.property
    rw [e] at hm
    have hx := mem.mpr hm
    rw [Submodule.finrank_eq_zero.mp hd] at hx
    exact Subtype.ext hx
  exact (finrank_le_finrank_of_injective hi).trans_eq (finrank_self K)

def Bad (A : Matrix ι ι K) (i j : ι) := d A 1 < finrank K (Z A 1 (swap i j))

lemma Bad.tr (h : Bad A i j) : Bad Aᵀ i j := by
  unfold Bad; rw [dt, ← swap_inv i j, zt]; exact h

lemma Bad.fixed (h : Bad A i j) {x : ι → K} (hx : x ∈ E A 1) : x i = x j := by
  by_contra he
  apply h.tr.not_ge
  have ht : cuts Aᵀᵀ 1 i j := by rw [transpose_transpose]; exact ⟨x,hx,he⟩
  exact Submodule.finrank_mono (fun x hx => (swap_sub one_ne_zero ht x hx).1)

lemma Bad.lift (h : Bad A i j) (hn : i ≠ j) :
    ∃ x : ι → K, (1 - A) *ᵥ x = D i j ∧ x i - x j = 1 := by
  obtain ⟨x,hx,e⟩ : ∃ x ∈ Z A 1 (swap i j), x i ≠ x j := by
    by_contra! he
    apply h.not_ge
    apply Submodule.finrank_mono
    intro x hx
    have hm := mz.mp hx
    rw [swap_eq x hn, he x hx, sub_self, zero_smul, sub_zero] at hm
    exact mem.mpr hm
  refine ⟨(x i - x j)⁻¹ • x, ?_, ?_⟩
  · rw [mulVec_smul, sub_mulVec, one_mulVec, mz.mp hx, one_smul, swap_eq x hn,
      sub_sub_cancel, inv_smul_smul₀ (sub_ne_zero.mpr e)]
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.mpr e)]

end
end ThompsonCyclicMatrix.Binary
