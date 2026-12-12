import Conjectures.ThompsonTriangle

/-! If every swap enlarges the fixed space and there is a fixed vector,
polarization on preimages of coordinate differences forces orthogonality. -/
namespace ThompsonCyclicMatrix.Binary
open Matrix Module LinearMap Equiv Finset
noncomputable section
variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι K} {z : K}

variable {i j k : ι}

lemma Bad.diff (h : Bad A i j) (hn : i ≠ j) {v : ι → K}
    (hv : (1 - A) *ᵥ v = D i j) : v i - v j = 1 := by
  obtain ⟨u,hu,he⟩ := h.lift hn
  have t := h.fixed (x := v - u) (by rw [fixed_iff,mulVec_sub,hv,hu,sub_self])
  simp only [Pi.sub_apply] at t
  linear_combination t + he

def AllBad (A : Matrix ι ι K) := ∀ i j, i ≠ j → Bad A i j

private lemma sum_zero (h : AllBad A) (ho : 0 < d A 1) (x : ι → K) :
    ∑ i, ((1 - A) *ᵥ x) i = 0 := by
  obtain ⟨y,hy,ny⟩ := witness (A := Aᵀ) (z := 1) (by rwa [dt])
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ny
  have e (j) : y i = y j := by
    by_cases hj : i = j
    · rw [hj]
    exact (h i j hj).tr.fixed hy
  have eq : y ⬝ᵥ (1 - A) *ᵥ x = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_sub, transpose_one, fixed_iff.mp hy,
      zero_dotProduct]
  refine (mul_eq_zero.mp (show y i * ∑ a, ((1 - A) *ᵥ x) a = 0 from ?_)).resolve_left hi
  rw [Finset.mul_sum, ← eq]
  exact sum_congr rfl fun j _ => congrArg (· * _) (e j)

/-- Preimages of the star differences, including the zero difference,
span the domain. -/
private lemma star (h : AllBad A) (ho : 0 < d A 1) (i : ι)
    (P : (ι → K) → Prop) (add : ∀ x y, P x → P y → P (x + y))
    (mul : ∀ (c : K) x, P x → P (c • x))
    (base : ∀ j x, (1 - A) *ᵥ x = D i j → P x) (v) : P v := by
  have aux (j : ι) : ∃ t, (1 - A) *ᵥ t = D i j := by
    by_cases hj : i = j
    · exact ⟨0,by simp [D,hj]⟩
    obtain ⟨x,hx,_⟩ := (h i j hj).lift hj
    exact ⟨x,hx⟩
  choose t ht using aux
  let w := (1 - A) *ᵥ v
  let u := ∑ j, w j • t j
  have pu : P u := by
    have ind (s : Finset ι) : P (∑ j ∈ s, w j • t j) := by
      induction s using Finset.induction_on with
      | empty => rw [sum_empty]; exact base i _ (by simp [D])
      | @insert a s ha ih =>
        rw [sum_insert ha]; exact add _ _ (mul _ _ (base a _ (ht _))) ih
    exact ind _
  have em : (1 - A) *ᵥ (v + u) = D i i := by
    have he : (∑ j, w j • (Pi.single j (1 : K) : ι → K)) = w := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    have ez : ∑ j, w j = 0 := sum_zero h ho v
    rw [mulVec_add]
    change w + (1 - A).mulVecLin (∑ j, w j • t j) = _
    rw [map_sum]
    simp only [map_smul, mulVecLin_apply, ht, D, smul_sub, sum_sub_distrib,
      ← Finset.sum_smul, ez, zero_smul, he]
    abel
  simpa using add _ _ (base i _ em) (mul (-1) _ pu)

def Iso (A : Matrix ι ι K) (x y : ι → K) := (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y

omit [DecidableEq ι] in
lemma Iso.rev {x y : ι → K} (h : Iso A x y) : Iso A y x := by
  unfold Iso at *; rw [dotProduct_comm, h, dotProduct_comm]

private lemma polar (h : AllBad A) (ho : 0 < d A 1) (i : ι) (x : ι → K)
    (hy : ∀ j y, (1 - A) *ᵥ y = D i j → Iso A x y) (y) : Iso A x y := by
  apply star h ho i (Iso A x) _ _ hy y
  · intro a b ha hb; unfold Iso at *
    rw [mulVec_add, dotProduct_add, ha, hb, dotProduct_add]
  · intro c a ha; unfold Iso at *
    rw [mulVec_smul, dotProduct_smul, ha, dotProduct_smul]

private lemma fixed_iso (h : AllBad A) {x y : ι → K}
    (hx : (1 - A) *ᵥ x = D i i) (hy : (1 - A) *ᵥ y = D i j) : Iso A x y := by
  have he : x ∈ E A 1 := fixed_iff.mpr (by simpa [D] using hx)
  have e : x i = x j := by
    by_cases hj : i = j
    · rw [hj]
    exact (h _ _ hj).fixed he
  rw [sub_mulVec, one_mulVec] at hy
  unfold Iso
  rw [mem.mp he, one_smul, (show A *ᵥ y = y - _ by exact (sub_sub_cancel y (A *ᵥ y)).symm.trans (congrArg (y - ·) hy)), dotProduct_sub, dotD, e, sub_self, sub_zero]



private lemma iso_star (h : AllBad A) {x y : ι → K}
    (hx : (1 - A) *ᵥ x = D i j) (hy : (1 - A) *ᵥ y = D i k) : Iso A x y := by
  by_cases a : i = j
  · subst j; exact fixed_iso h hx hy
  by_cases b : i = k
  · subst k; exact (fixed_iso h hy hx).rev
  have hx' := (h _ _ a).diff a hx
  have hy' := (h _ _ b).diff b hy
  have eq : x i - x k + (y i - y j) = D i j ⬝ᵥ (D i k : ι → K) := by
    by_cases c : j = k
    · subst k
      rw [hx',hy',dotD]; simp [D,a,Ne.symm a]
    have ht : (1 - A) *ᵥ (y - x) = D j k := by rw [mulVec_sub,hy,hx]; unfold D; abel
    have e := (h _ _ c).diff c ht
    simp only [Pi.sub_apply] at e
    rw [dotD]
    simp [D,a,Ne.symm b,Ne.symm c]
    linear_combination hx' + hy' - e
  rw [sub_mulVec, one_mulVec] at hx hy
  unfold Iso
  rw [(show A *ᵥ x = x - _ by exact (sub_sub_cancel x (A *ᵥ x)).symm.trans (congrArg (x - ·) hx)), (show A *ᵥ y = y - _ by exact (sub_sub_cancel y (A *ᵥ y)).symm.trans (congrArg (y - ·) hy)), sub_dotProduct, dotProduct_sub,
    dotProduct_sub, dotProduct_comm (D i j) y, dotD x, dotD y]
  linear_combination -eq

theorem all_iso (h : AllBad A) (ho : 0 < d A 1) (i : ι) (x y : ι → K) : Iso A x y := by
  apply polar h ho i
  intro j u hu
  apply Iso.rev
  apply polar h ho i
  intro k v hv
  exact iso_star h hu hv

theorem reciprocal (h : AllBad A) (ho : 0 < d A 1) (i : ι) (hz : z ≠ 0) : d A z ≤ d A z⁻¹ := by
  rw [← dt A z⁻¹]; apply Submodule.finrank_mono
  intro x hx
  apply mem.mpr
  ext j
  have he := all_iso h ho i x (Pi.single j 1)
  unfold Iso at he
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, dotProduct_single,
    mul_one, mul_one, mem.mp hx, mulVec_smul, Pi.smul_apply, smul_eq_mul] at he
  rw [Pi.smul_apply, smul_eq_mul, ← he, inv_mul_cancel_left₀ hz]

end
end ThompsonCyclicMatrix.Binary
