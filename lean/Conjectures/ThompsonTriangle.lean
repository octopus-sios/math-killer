import Conjectures.ThompsonSwap

/-! When three transpositions would all worsen the fixed space, one orientation
of the 3-cycle does not. A two-sided test still improves the other eigenspace. -/
namespace ThompsonCyclicMatrix.Binary
open Matrix Module LinearMap Equiv Finset
noncomputable section
variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι K} {z : K}

variable {i j k : ι}

def turn (i j k : ι) := (swap i k * swap i j : Perm ι)

omit [Fintype ι] in
lemma turn_inv (i j k : ι) : (turn i j k)⁻¹ = turn i k j := by simp [turn]

omit [Fintype ι] in
lemma turn_eq (x : ι → K) (h : i ≠ j) (g : i ≠ k) (f : j ≠ k) :
    x ∘ turn i j k = x - (x i - x k) • D i k - (x k - x j) • D i j := by
  change (x ∘ swap i k) ∘ swap i j = _
  rw [swap_eq _ h, Function.comp_apply, Function.comp_apply, swap_apply_left,
    swap_apply_of_ne_of_ne h.symm f, swap_eq x g]

def Test (A : Matrix ι ι K) (z : K) (i j k : ι) : Prop :=
  ∀ a b : K, (∀ y ∈ E Aᵀ z, a * (y i - y j) + b * (y i - y k) = 0) → a = 0 ∧ b = 0

omit [DecidableEq ι] in
lemma Test.flip (h : Test A z i j k) : Test A z i k j := by
  intro b a e
  exact (h a b (fun y hy => by rw [add_comm]; exact e _ hy)).symm

omit [DecidableEq ι] in
lemma test_of (h : edge A z i j) {y : ι → K} (hy : y ∈ E Aᵀ z)
    (e : y i = y j) (g : y i ≠ y k) : Test A z i j k := by
  intro a b r
  have t := r y hy
  rw [e, sub_self, mul_zero, zero_add, ← e] at t
  have hb := (mul_eq_zero.mp t).resolve_right (sub_ne_zero.mpr g)
  obtain ⟨w,hw,ne⟩ := h.2
  have u := r w hw
  rw [hb, zero_mul, add_zero] at u
  exact ⟨(mul_eq_zero.mp u).resolve_right (sub_ne_zero.mpr ne),hb⟩

lemma turn_drop (hz : z ≠ 0) (h : edge A z i j) (g : edge A z i k)
    (f : edge A z j k) (t : Test A z i j k) :
    finrank K (Z A z (turn i j k)) < d A z := by
  have aux (x) (hx : x ∈ Z A z (turn i j k)) : x ∈ E A z ∧ x i = x j := by
    have hm := mz.mp hx
    rw [turn_eq x h.ne g.ne f.ne] at hm
    have ht : x k - x j = 0 ∧ x i - x k = 0 := by
      apply t
      intro y hy
      have r := dotProduct_mulVec y A x
      rw [hm, ← mulVec_transpose, mem.mp hy, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, dotProduct_sub, dotProduct_sub, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, dotD, dotD] at r
      linear_combination -(mul_left_cancel₀ hz r)
    rw [ht.1, ht.2, zero_smul, zero_smul, sub_zero, sub_zero] at hm
    exact ⟨mem.mpr hm, (sub_eq_zero.mp ht.2).trans (sub_eq_zero.mp ht.1)⟩
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (fun x hx => (aux x hx).1) ?_
  obtain ⟨x,hx,e⟩ := h.1
  exact fun eq => e (aux x (eq.symm ▸ hx)).2

lemma fixed_iff {x : ι → K} : x ∈ E A 1 ↔ (1 - A) *ᵥ x = 0 := by
  rw [mem, one_smul, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]

private lemma orientation (h : Bad A i j) (g : Bad A i k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {u v : ι → K} (hu : (1 - A) *ᵥ u = D i j) (hu' : u i - u j = 1)
    (hv : (1 - A) *ᵥ v = D i k) (hv' : v i - v k = 1)
    (h1 : u i - u k ≠ 0) (h2 : v i - v j ≠ 1) :
    finrank K (Z A 1 (turn i j k)) ≤ d A 1 := by
  apply Submodule.finrank_mono
  intro x hx
  have he : (1 - A) *ᵥ x = (x i - x k) • D i k + (x k - x j) • D i j := by
    rw [sub_mulVec, one_mulVec, mz.mp hx, one_smul, turn_eq _ hij hik hjk,
      sub_sub, sub_sub_cancel]
  have hw : x - ((x i - x k) • v + (x k - x j) • u) ∈ E A 1 := by
    rw [fixed_iff, mulVec_sub, he, mulVec_add, mulVec_smul, mulVec_smul, hu, hv, sub_self]
  have e := h.fixed hw
  have f := g.fixed hw
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e f
  have a : (x k - x j) * (u i - u k) = 0 := by
    linear_combination -f - (x i - x k) * hv'
  have b : (x i - x k) * (v i - v j - 1) = 0 := by
    linear_combination -e - (x k - x j) * hu'
  rw [fixed_iff, he, (mul_eq_zero.mp a).resolve_right h1,
    (mul_eq_zero.mp b).resolve_right (sub_ne_zero.mpr h2), zero_smul, zero_smul, add_zero]

lemma one_turn (h : Bad A i j) (g : Bad A i k) (f : Bad A j k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    finrank K (Z A 1 (turn i j k)) ≤ d A 1 ∨ finrank K (Z A 1 (turn i k j)) ≤ d A 1 := by
  obtain ⟨u,hu,hu'⟩ := h.lift hij
  obtain ⟨v,hv,hv'⟩ := g.lift hik
  obtain ⟨w,hw,hw'⟩ := f.lift hjk
  have e : v - u - w ∈ E A 1 := by
    rw [fixed_iff, mulVec_sub, mulVec_sub, hv, hu, hw]
    unfold D; abel
  have t := f.fixed e
  simp only [Pi.sub_apply] at t
  have r : u i - u k + (v i - v j) = 1 := by linear_combination hu' + hv' - hw' - t
  by_cases a : u i - u k = 0
  · right
    have b : v i - v j = 1 := by rwa [a, zero_add] at r
    exact orientation g h hik hij hjk.symm hv hv' hu hu' (b ▸ one_ne_zero) (a ▸ zero_ne_one)
  · left
    apply orientation h g hij hik hjk hu hu' hv hv' a
    intro b; rw [b] at r; apply a; linear_combination r

/-- A local improvement at z that does not undo the work at 1. -/
def Better (A : Matrix ι ι K) (z : K) :=
  ∃ σ : Perm ι, d (A * σ.permMatrix K) z < d A z ∧ d (A * σ.permMatrix K) 1 ≤ d A 1

lemma Better.tr (h : Better Aᵀ z) : Better A z := by
  obtain ⟨σ,h,g⟩ := h
  refine ⟨σ⁻¹, ?_⟩
  rw [← dz, ← dz]
  rw [← inv_inv σ, ← dz, zt, dt] at h g
  exact ⟨h,g⟩

lemma stuck (hz : z ≠ 0) (hb : ¬ Better A z) (h : edge A z i j) : Bad A i j := by
  by_contra! e
  apply hb; refine ⟨(swap i j)⁻¹, ?_⟩
  rw [← dz, ← dz]; exact ⟨swap_drop hz h, le_of_not_gt e⟩

lemma triangle (hz : z ≠ 0) (h : edge A z i j) (g : edge A z i k)
    (f : edge A z j k) (t : Test A z i j k) : Better A z := by
  by_contra hb
  rcases one_turn (stuck hz hb h) (stuck hz hb g) (stuck hz hb f) h.ne g.ne f.ne with e|e
  · apply hb; refine ⟨(turn i j k)⁻¹, ?_⟩
    rw [← dz, ← dz]; exact ⟨turn_drop hz h g f t, e⟩
  · apply hb; refine ⟨(turn i k j)⁻¹, ?_⟩
    rw [← dz, ← dz]; exact ⟨turn_drop hz g h f.rev t.flip, e⟩

end
end ThompsonCyclicMatrix.Binary
