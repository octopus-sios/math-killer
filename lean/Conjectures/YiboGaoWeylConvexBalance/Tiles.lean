import Conjectures.YiboGaoWeylConvexBalance.Align
import Conjectures.YiboGaoWeylConvexBalance.Moment
import Mathlib.Analysis.Convex.Basic

namespace YiboGaoWeylConvexBalance.Gaps.Model

/-! Real chamber simplices. An inactive test at y is exactly
a wall on whose nonnegative side all of C lies. Inside the
intersection of these half-spaces, maximize a linear objective
over C to recover a chamber containing the given point. -/

open Finset Cuts
noncomputable section
open Classical

variable {B W : Type} [Group W] [Fintype B] {M : CoxeterMatrix B}
    {e : ℤ} (m : Model M e) (cs : CoxeterSystem M W)

def load (x : B → ℝ) : ℝ := ∑ i, (m.d i : ℝ) * x i

def base (c : ℝ) : Set (B → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ m.load x ≤ c}

def coords (o y : W) (x : B → ℝ) := m.toSystem.turn cs (o*y⁻¹) x

def tile (c : ℝ) (o y : W) := {x | m.coords cs o y x ∈ m.base c}

def body (c : ℝ) (o : W) (C : Finset W) := {x | ∃ y ∈ C, x ∈ m.tile cs c o y}

lemma load_le (w : W) {x : B → ℝ} (p : ∀ i, 0 ≤ x i) :
    m.load (m.toSystem.turn cs w x) ≤ m.load x := by
  induction n : cs.length w using Nat.strong_induction_on generalizing w with
  | h k ih =>
    by_cases hw : w = 1
    · simp [hw]
    obtain ⟨i,d⟩ := cs.exists_rightDescent_of_ne_one hw
    let u := w * cs.simple i
    have hu : cs.length u + 1 = cs.length w := cs.isRightDescent_iff.mp d
    have g : u * cs.simple i = w := cs.simple_mul_simple_cancel_right i
    have pos := m.toSystem.turn_pos cs p
      (show ¬cs.IsRightDescent u i by unfold CoxeterSystem.IsRightDescent; rw [g]; omega)
    have row : ∑ j, (m.d j : ℝ) * m.t i j ≤ 0 := by exact_mod_cast m.row i
    have le := ih (cs.length u) (by omega) u rfl
    rw [← g]
    have upd (j : B) : (m.d j : ℝ) * m.toSystem.turn cs (u * cs.simple i) x j =
        m.d j * m.toSystem.turn cs u x j + (m.d j * (m.t i j : ℝ)) * m.toSystem.turn cs u x i := by
      rw [System.turn_step,mul_add,mul_assoc]
    simp only [load,upd,sum_add_distrib,← sum_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg row pos)).trans le

lemma transfer_coords (o y z : W) (x : B → ℝ) :
    m.coords cs o z x = m.toSystem.turn cs (y*z⁻¹) (m.coords cs o y x) := by
  unfold coords
  rw [← System.turn_mul,← mul_assoc,inv_mul_cancel_right]

lemma tile_image (c : ℝ) (o y : W) :
    m.tile cs c o y = m.toSystem.turn cs (y*o⁻¹) '' m.base c := by
  ext x
  constructor
  · intro hx
    refine ⟨m.coords cs o y x,hx,?_⟩
    rw [← m.transfer_coords]
    simp [coords]
  · rintro ⟨z,hz,rfl⟩
    change m.coords cs o y _ ∈ m.base c
    simpa [coords,← System.turn_mul,← mul_assoc] using hz

variable {C : Finset W} {c : ℝ} {o : W}

def tests (c : ℝ) (o : W) (C : Finset W) (x : B → ℝ) :=
  ∀ y ∈ C, m.load (m.coords cs o y x) ≤ c ∧
    ∀ i, ¬(sector cs C y i).Nonempty → 0 ≤ m.coords cs o y x i

lemma satisfy {x : B → ℝ} (h : x ∈ m.body cs c o C) : m.tests cs c o C x := by
  obtain ⟨z,hz,p,l⟩ := h
  intro y _
  rw [m.transfer_coords cs o z y]
  refine ⟨(m.load_le cs _ p).trans l,fun i off => m.toSystem.turn_pos cs p ?_⟩
  exact fun d => off ⟨z,mem_filter.mpr ⟨hz,d⟩⟩

lemma realize [Finite W] (cv : Cuts.Convex cs C) (hC : C.Nonempty)
    {x : B → ℝ} (h : m.tests cs c o C x) : x ∈ m.body cs c o C := by
  let _ := Fintype.ofFinite W
  let obj (y : W) := m.toSystem.dot cs (m.coords cs o y x) 1
  obtain ⟨y,hy,best⟩ := C.exists_max_image obj hC
  refine ⟨y,hy,fun i => ?_,(h y hy).1⟩
  by_cases a : (sector cs C y i).Nonempty
  · have l := best _ (sector_neighbour cs cv hy i a)
    unfold obj at l
    rw [m.transfer_coords cs o y (cs.simple i * y),mul_inv_rev,← mul_assoc,
      mul_inv_cancel,one_mul,cs.inv_simple] at l
    exact m.toSystem.local_sign cs l
  exact (h y hy).2 i a

theorem convex_body [Finite W] (cv : Cuts.Convex cs C) (hC : C.Nonempty) (o : W) (c : ℝ) :
    _root_.Convex ℝ (m.body cs c o C) := by
  intro x hx z hz a b ha hb ab
  apply m.realize cs cv hC
  intro y hy
  obtain ⟨lx,px⟩ := m.satisfy cs hx y hy
  obtain ⟨lz,pz⟩ := m.satisfy cs hz y hy
  constructor
  · have t : m.load (m.coords cs o y (a • x + b • z)) =
        a * m.load (m.coords cs o y x) + b * m.load (m.coords cs o y z) := by
      simp only [load,coords,System.turn_mix,mul_add,sum_add_distrib,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
    rw [t]
    exact (add_le_add (mul_le_mul_of_nonneg_left lx ha)
      (mul_le_mul_of_nonneg_left lz hb)).trans (by rw [← add_mul,ab,one_mul])
  · intro i hi
    rw [coords,System.turn_mix]
    exact add_nonneg (mul_nonneg ha (px i hi)) (mul_nonneg hb (pz i hi))

end

end YiboGaoWeylConvexBalance.Gaps.Model
