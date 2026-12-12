import Conjectures.ThompsonPartition
import Conjectures.ThompsonCubic

/-! Unrestricted Thompson ordering for binary matrices through dimension seven. -/
namespace ThompsonCyclicMatrix.Binary
open Matrix Module LinearMap Equiv Finset
noncomputable section
variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι K} {z : K}

private lemma reduceAt (A : Matrix ι ι K) (z : K) (P : Matrix ι ι K → Prop)
    (pa : P A) (step : ∀ B, P B → 1 < d B z →
      ∃ σ : Perm ι, d (B * σ.permMatrix K) z < d B z ∧ P (B * σ.permMatrix K)) :
    ∃ σ : Perm ι, d (A * σ.permMatrix K) z ≤ 1 ∧ P (A * σ.permMatrix K) := by
  classical
  let s := univ.filter (fun σ : Perm ι => P (A * σ.permMatrix K))
  have hs : (1 : Perm ι) ∈ s := mem_filter.mpr ⟨mem_univ _,by rwa [permMatrix_one,mul_one]⟩
  obtain ⟨σ,hσ,hm⟩ := s.exists_min_image (fun σ => d (A * σ.permMatrix K) z) ⟨_,hs⟩
  have p := (mem_filter.mp hσ).2
  refine ⟨σ,?_,p⟩
  by_contra! h
  obtain ⟨τ,ht,q⟩ := step _ p h
  rw [Matrix.mul_assoc,← permMatrix_mul] at ht q
  exact ht.not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,q⟩))

lemma one (A : Matrix ι ι K) : ∃ σ : Perm ι, d (A * σ.permMatrix K) 1 ≤ 1 := by
  obtain ⟨σ,h,_⟩ := reduceAt A 1 (fun _ => True) trivial (by
    intro B _ hd
    obtain ⟨i,j,e⟩ := edge_exists hd
    exact ⟨(swap i j)⁻¹, by rw [← dz]; exact swap_drop one_ne_zero e, trivial⟩)
  exact ⟨σ,h⟩

private lemma poly {x : K} (h : x^2 ≠ x) (g : (x^2)^2 = x) : x^2+x+1 = 0 := by
  apply (mul_eq_zero.mp (show (x^2-x)*(x^2+x+1)=0 by linear_combination g)).resolve_left
  exact sub_ne_zero.mpr h

private lemma pair {w : K} (h : z^2 ≠ z) (g : (z^2)^2 = z)
    (a : w^2 ≠ w) (b : (w^2)^2 = w) : w = z ∨ w = z^2 := by
  have eq : (w-z)*(w-z^2) = 0 := by
    linear_combination poly a b - (w-z+1) * poly h g
  exact (mul_eq_zero.mp eq).imp sub_eq_zero.mp sub_eq_zero.mp

variable [CharP K 2] [IsAlgClosed K]

lemma two (hn : Fintype.card ι ≤ 7) (ha : bin A) (ho : d A 1 ≤ 1) :
    ∃ σ : Perm ι, d (A * σ.permMatrix K) 1 ≤ 1 ∧
      ∀ z, z^2 ≠ z → (z^2)^2 = z → d (A * σ.permMatrix K) z ≤ 1 := by
  by_cases hh : ∀ z, z^2 ≠ z → (z^2)^2 = z → d A z ≤ 1
  · exact ⟨1,by rw [permMatrix_one,mul_one]; exact ⟨ho,hh⟩⟩
  push Not at hh
  obtain ⟨z,hz,hg,_⟩ := hh
  obtain ⟨σ,hs,pa,h1⟩ := reduceAt A z (fun B => bin B ∧ d B 1 ≤ 1) ⟨ha,ho⟩ (by
    rintro B ⟨hb,f⟩ hd
    by_cases h : d B 1 = 0
    · obtain ⟨i,j,e⟩ := edge_exists hd
      refine ⟨(swap i j)⁻¹, ?_, hb.perm _, ?_⟩
      · rw [← dz]; exact swap_drop (fun e => hz (by simp [e])) e
      · rw [← dz]; exact swap_small h _ _
    obtain ⟨σ,he,hf⟩ := improve hn hb hz hd (Nat.pos_of_ne_zero h)
    exact ⟨σ,he,hb.perm _,hf.trans f⟩)
  refine ⟨σ,h1,?_⟩
  intro w a b
  rcases pair hz hg a b with rfl|rfl
  · exact hs
  · by_contra! e
    have := pa.sq _ e
    rw [hg] at this; exact hs.not_gt this

lemma three (hn : Fintype.card ι ≤ 7) (ha : bin A) (ho : d A 1 ≤ 1)
    (ht : ∀ z, z^2 ≠ z → (z^2)^2 = z → d A z ≤ 1) :
    ∃ σ : Perm ι, d (A * σ.permMatrix K) 1 ≤ 1 ∧
      ∀ z, z^2 ≠ z → d (A * σ.permMatrix K) z ≤ 1 := by
  by_cases hh : ∀ z, z^2 ≠ z → d A z ≤ 1
  · exact ⟨1,by rw [permMatrix_one,mul_one]; exact ⟨ho,hh⟩⟩
  push Not at hh
  obtain ⟨z,hz,hd⟩ := hh
  have hg := fun g => hd.not_ge (ht _ hz g)
  have f : Big A z := ⟨hn,ha,hz,hg,hd⟩
  let P (B : Matrix ι ι K) := bin B ∧ d B 1 ≤ 1 ∧ ∀ w ∉ orb z, w^2 ≠ w → d B w ≤ 1
  obtain ⟨σ,hs,pa,h1,hp⟩ := reduceAt A z P ⟨ha,ho,fun _ e _ => f.small e⟩ (by
    rintro B ⟨hb,hf,_⟩ r
    have g : Big B z := ⟨hn,hb,hz,hg,r⟩
    obtain ⟨i,j,e,s⟩ := g.swap hf
    refine ⟨(swap i j)⁻¹, ?_, hb.perm _, ?_, ?_⟩
    · rw [← dz]; exact swap_drop f.nz e
    · rwa [← dz]
    · intro w hw ne; rw [← dz]; exact swap_small (g.other hw ne) i j)
  refine ⟨σ,h1,?_⟩
  intro w a
  by_cases h : w ∈ orb z
  · simp only [orb,mem_insert,mem_singleton] at h
    by_contra! e
    apply hs.not_gt
    rcases h with rfl|rfl|rfl
    · simpa only [f.cube] using pa.sq _ e
    · simpa only [f.cube] using pa.sq _ (pa.sq _ e)
    · exact e
  exact hp _ h a

theorem solve (hn : Fintype.card ι ≤ 7) (ha : bin A) (hu : IsUnit A) :
    ∃ σ : Perm ι, Simple (A * σ.permMatrix K) := by
  obtain ⟨σ,h⟩ := one A
  obtain ⟨τ,f,g⟩ := two hn (ha.perm σ) h
  obtain ⟨υ,u,v⟩ := three hn ((ha.perm σ).perm τ) f g
  refine ⟨υ * (τ * σ),?_⟩
  intro w
  by_cases hw : w = 0
  · rw [hw,zero_smul,sub_zero]
    have hi (ρ : Perm ι) : IsUnit (ρ.permMatrix K) :=
      ⟨⟨ρ.permMatrix K,ρ⁻¹.permMatrix K,by rw [← permMatrix_mul,inv_mul_cancel,permMatrix_one],
        by rw [← permMatrix_mul,mul_inv_cancel,permMatrix_one]⟩,rfl⟩
    rw [rank_of_isUnit _ (hu.mul (hi _))]; omega
  rw [permMatrix_mul,permMatrix_mul,← Matrix.mul_assoc,← Matrix.mul_assoc]
  have e := dim (((A * σ.permMatrix K) * τ.permMatrix K) * υ.permMatrix K) w
  by_cases b : w^2 = w
  · have he : w = 1 := mul_left_cancel₀ hw (by rw [← sq,b,mul_one])
    subst w; omega
  have := v w b; omega

end
end ThompsonCyclicMatrix.Binary

namespace ThompsonCyclicMatrix
open Matrix Equiv

/-- Thompson's polynomial equality without a rank restriction, over any field
of order two and for any index type of cardinality at most seven. -/
theorem unrestricted_binary {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [Fintype F]
    (hq : Fintype.card F = 2) (hn : Fintype.card ι ≤ 7)
    (A : Matrix ι ι F) (hu : IsUnit A) : Ordered A := by
  let K := AlgebraicClosure F
  have : CharP F 2 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    have h := FiniteField.cast_card_eq_zero F
    rwa [hq] at h
  have : CharP K 2 := CharP.of_ringHom_of_ne_zero (algebraMap F K) 2 (by decide)
  let f := algebraMap F K
  have ha : Binary.bin (A.map f) := by
    intro i j
    change f (A i j) ^ 2 = f (A i j)
    rw [← map_pow, ← hq, FiniteField.pow_card]
  obtain ⟨σ,h⟩ := Binary.solve hn ha (hu.map f.mapMatrix)
  refine ⟨σ,cyclic_of_simple (K := K) _ ?_⟩
  convert h using 1
  ext i j
  simp [mul_apply, Perm.permMatrix, PEquiv.toMatrix, apply_ite, map_sum, f]

end ThompsonCyclicMatrix
