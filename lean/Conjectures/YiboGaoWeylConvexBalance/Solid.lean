import Conjectures.YiboGaoWeylConvexBalance.Tiles
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace YiboGaoWeylConvexBalance.Gaps.Model

/-! Compactness and supporting walls of the union. The relative
coordinate o plays the role of the standard chamber. -/

open Finset Cuts
noncomputable section
open Classical

variable {B W : Type} [Group W] [Fintype B] {M : CoxeterMatrix B}
    {e : ℤ} (m : Model M e) (cs : CoxeterSystem M W)

lemma continuous_load : Continuous m.load := by
  unfold load
  fun_prop

lemma compact_base (c : ℝ) : IsCompact (m.base c) := by
  have closed : IsClosed (m.base c) := by
    have low : IsClosed {x : B → ℝ | ∀ i, 0 ≤ x i} :=
      by rw [Set.ofPred_forall]; exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    exact low.inter (isClosed_le m.continuous_load continuous_const)
  apply (isCompact_Icc (a := (0 : B → ℝ)) (b := fun _ => c)).of_isClosed_subset closed
  rintro x ⟨p,h⟩
  have d (i : B) : (1:ℝ) ≤ m.d i := by exact_mod_cast m.pos i
  exact ⟨p,fun i => le_trans (le_mul_of_one_le_left (p i) (d i))
    ((single_le_sum (f := fun i => (m.d i : ℝ) * x i)
      (fun j _ => mul_nonneg (zero_le_one.trans (d j)) (p j)) (mem_univ i)).trans h)⟩

lemma interior_base {c : ℝ} (p : 0 < c) : (interior (m.base c)).Nonempty := by
  let V := {x : B → ℝ | ∀ i, 0 < x i} ∩ {x | m.load x < c}
  have op : IsOpen V := by
    have low : IsOpen {x : B → ℝ | ∀ i, 0 < x i} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
    exact low.inter (isOpen_lt m.continuous_load continuous_const)
  have incl : V ⊆ m.base c := fun x h => ⟨fun i => (h.1 i).le,h.2.le⟩
  let D := ∑ i, (m.d i : ℝ)
  let t := c/(D+1)
  have hp : 0 ≤ D := sum_nonneg fun i _ => by exact_mod_cast (zero_le_one.trans (m.pos i))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨fun _ => t,interior_maximal incl op ⟨fun _ => ht,?_⟩⟩
  change m.load _ < c
  rw [load,← sum_mul]
  change D*t < c
  have : (D+1)*t = c := by unfold t; field_simp
  linarith

lemma compact_tile (c : ℝ) (o y : W) : IsCompact (m.tile cs c o y) := by
  rw [tile_image]
  exact (m.compact_base c).image (by unfold System.turn; fun_prop)

lemma union_eq (c : ℝ) (o : W) (C : Finset W) :
    m.body cs c o C = ⋃ y ∈ C, m.tile cs c o y := by
  ext; simp [body]

lemma compact_body (c : ℝ) (o : W) (C : Finset W) :
    IsCompact (m.body cs c o C) := by
  rw [union_eq]
  exact C.finite_toSet.isCompact_biUnion (fun y _ => m.compact_tile cs c o y)

variable {c : ℝ} {o y z : W} {x : B → ℝ}

lemma side_neg (h : x ∈ m.tile cs c o y) {i : B} (d : away cs o i y) : x i ≤ 0 := by
  have a := m.toSystem.turn_neg cs h.1 d
  rw [← m.transfer_coords] at a
  simpa [coords] using a

lemma side_pos (h : x ∈ m.tile cs c o y) {i : B} (d : ¬away cs o i y) : 0 ≤ x i := by
  have a := m.toSystem.turn_pos cs h.1 d
  rw [← m.transfer_coords] at a
  simpa [coords] using a

lemma boundary (ne : y ≠ z) (c : ℝ) (o : W) :
    ∃ i, m.tile cs c o y ∩ m.tile cs c o z ⊆ {x | m.coords cs o z x i = 0} := by
  obtain ⟨i,h⟩ := covers cs ne
  refine ⟨i,fun x p => le_antisymm ?_ (p.2.1 i)⟩
  rw [m.transfer_coords cs o y z]
  exact m.toSystem.turn_neg cs p.1.1 h

lemma extent {C : Finset W} (h : o ∈ C) (i : B) (a : cs.simple i * o ∈ C)
    (b : (m.d i : ℝ) ≤ c) :
    (∃ x ∈ m.body cs c o C, x i = -1) ∧ (∃ x ∈ m.body cs c o C, x i = 1) := by
  let v (k : B) : ℝ := if k = i then 1 else 0
  have g : v ∈ m.base c := by
    refine ⟨fun k => by unfold v; split <;> norm_num,?_⟩
    simpa [load,v] using b
  refine ⟨⟨m.toSystem.turn cs (cs.simple i) v,⟨_,a,?_⟩,?_⟩,v,⟨_,h,?_⟩,by simp [v]⟩
  · rw [tile_image,mul_inv_cancel_right]
    exact ⟨v,g,rfl⟩
  · norm_num [System.turn_simple,System.diag,v]
  · rw [tile_image,mul_inv_cancel]
    exact ⟨v,g,m.toSystem.turn_one cs _⟩

end

end YiboGaoWeylConvexBalance.Gaps.Model
