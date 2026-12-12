import Conjectures.SolusStableHypersimplex.Polytope
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
The dimension in the Ehrhart denominator. In the strict case consecutive
sites have a common allowed partner, so differences of vertices span all
coordinate differences. At equality the vertices are independent.
-/

noncomputable section
namespace SolusStableHypersimplex
open Finset
open scoped Pointwise

def affineDim {n : ℕ} (p : Set (Space n)) : ℕ := Module.finrank ℝ (vectorSpan ℝ p)

variable {n r : ℕ}

private theorem upper (hn : 0<n) (r : ℕ) :
    Module.finrank ℝ (vectorSpan ℝ (vertices n r)) < n := by
  let L := weight n (range n)
  have incl : vectorSpan ℝ (vertices n r) ≤ LinearMap.ker L := by
    rw [vectorSpan_def,Submodule.span_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change weight n (range n) (x - y) = 0
    rw [map_sub,total_vertex hx,total_vertex hy,sub_self]
  have lt : LinearMap.ker L < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have H : e n 0 ∈ LinearMap.ker L := eq.symm ▸ Submodule.mem_top
    change weight n (range n) (e n 0) = 0 at H
    rw [weight_e _ hn] at H
    simp [hn] at H
  have H := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_lt incl lt)
  simpa [Space,Module.finrank_pi] using H

private theorem adjacent (hn : 2*r < n) (a : ℕ) (ha : a+1<n) :
    e n a - e n (a+1) ∈ vectorSpan ℝ (vertices n r) := by
  let b := if a+r+1<n then a+r+1 else a+r+1-n
  have H (i : ℕ) (hi : i=a ∨ i=a+1) : e n i + e n b ∈ vertices n r := by
    unfold b
    split
    · exact ⟨i,a+r+1,by omega,by omega,by omega,by omega,rfl⟩
    · exact ⟨a+r+1-n,i,by omega,by omega,by omega,by omega,add_comm ..⟩
  have g : (e n a + e n b) - (e n (a+1) + e n b) ∈ vectorSpan ℝ (vertices n r) :=
    vsub_mem_vectorSpan ℝ (H a (Or.inl rfl)) (H (a+1) (Or.inr rfl))
  simpa using g

private theorem lower (hn : 2*r < n) :
    n ≤ Module.finrank ℝ (vectorSpan ℝ (vertices n r)) + 1 := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let p : Fin n → Space n := fun i => e n i
  have indep : LinearIndependent ℝ p := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    have h := congrFun hg j
    simp [sum_apply,p,e,← Fin.ext_iff] at h
    exact h
  have reach (a : ℕ) (ha : a<n) :
      e n 0 - e n a ∈ vectorSpan ℝ (vertices n r) := by
    induction a with
    | zero => simp
    | succ a ih =>
      simpa using Submodule.add_mem _ (ih (by omega)) (adjacent hn a ha)
  have l : vectorSpan ℝ (Set.range p) ≤ vectorSpan ℝ (vertices n r) := by
    rw [vectorSpan_def,Submodule.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    change e n i.val - e n j.val ∈ vectorSpan ℝ (vertices n r)
    simpa using Submodule.sub_mem _ (reach _ j.isLt) (reach _ i.isLt)
  have h := indep.affineIndependent.finrank_vectorSpan_add_one
  rw [Fintype.card_fin] at h
  exact h.ge.trans (Nat.add_le_add_right (Submodule.finrank_mono l) _)

private theorem antipodes (hr : 0<r) :
    Module.finrank ℝ (vectorSpan ℝ (vertices (2*r) r)) + 1 = r := by
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let p : Fin r → Space (2*r) := fun i => e (2*r) i.val + e (2*r) (i.val+r)
  have eq : vertices (2*r) r = Set.range p := by
    ext x; constructor
    · rintro ⟨a,b,ha,hb,c,f,rfl⟩
      have g : b=a+r := by omega
      subst b
      exact ⟨⟨a,by omega⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,i.val+r,by omega,by omega,by omega,by omega,rfl⟩
  have indep : LinearIndependent ℝ p := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    let a : Fin (2*r) := ⟨j,by omega⟩
    have h := congrFun hg a
    have H (i : Fin r) : p i a = if j=i then 1 else 0 := by
      simp [p,a,e,show j.val ≠ i.val+r by omega,Fin.ext_iff]
    simp only [sum_apply,Pi.smul_apply,H,Pi.zero_apply] at h
    simpa [smul_eq_mul] using h
  rw [eq,indep.affineIndependent.finrank_vectorSpan_add_one,Fintype.card_fin]

theorem stable_dimension (hr : 0<r) (hn : 2*r ≤ n) :
    affineDim (stable n r) + 1 = if n=2*r then r else n := by
  rw [affineDim,stable,← direction_affineSpan,affineSpan_convexHull,direction_affineSpan]
  split
  next h => subst n; exact antipodes hr
  next h => exact le_antisymm (upper (by omega) r) (lower (by omega))

end SolusStableHypersimplex
