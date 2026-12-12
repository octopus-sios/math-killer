import Conjectures.YiboGaoWeylConvexBalance.Sign
import Conjectures.YiboGaoWeylConvexBalance.Loads
import Conjectures.YiboGaoWeylConvexBalance.Obstruction

namespace YiboGaoWeylConvexBalance.Gaps.Model

/-! Each reduced extension fires a positive entry of the gap
vector. Consequently the weighted sum never increases. At a
minimizer of total distance the inactive walls have integral gap
at least one on the whole set. Charging them first leaves an
active wall of small mean gap. -/

open Finset Cuts CoxeterSystem

variable {B W : Type} [Group W] [Fintype B] {M : CoxeterMatrix B}
  {e : ℤ} (m : Model M e) (cs : CoxeterSystem M W)

noncomputable section
open Classical

def value (w : W) (i : B) : ℤ := m.toSystem.gap cs m.start w i

lemma sum_le (w : W) :
    ∑ i, m.d i * m.value cs w i ≤ (∑ i, m.d i) + e := by
  induction n : cs.length w using Nat.strong_induction_on generalizing w with
  | h k ih =>
    by_cases hw : w = 1
    · simpa only [hw,value,System.gap_one] using m.excess
    obtain ⟨i,d⟩ := cs.exists_rightDescent_of_ne_one hw
    let u := w * cs.simple i
    have hu : cs.length u + 1 = cs.length w := cs.isRightDescent_iff.mp d
    have g : u * cs.simple i = w := cs.simple_mul_simple_cancel_right i
    have pos : 0 ≤ m.value cs u i := le_trans zero_le_one
      (m.toSystem.positive cs m.unit u i (by rw [g,hu]))
    have upd (j : B) : m.d j * m.value cs w j =
        m.d j * m.value cs u j + (m.d j * m.t i j) * m.value cs u i := by
      conv_lhs => rw [← g]
      unfold value
      rw [System.update,mul_add,mul_assoc]
    simp only [upd,sum_add_distrib,← sum_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (m.row i) pos)).trans
      (ih (cs.length u) (by omega) u rfl)

def moment (C : Finset W) (x : W) (i : B) : ℤ := ∑ y ∈ C, m.value cs (y*x⁻¹) i

lemma total (C : Finset W) (x : W) :
    ∑ i, m.d i * (m.moment cs C x i - C.card) ≤ e * C.card := by
  have h := Finset.sum_le_sum (s := C) (fun y _ => m.sum_le cs (y*x⁻¹))
  rw [sum_comm,sum_const,nsmul_eq_mul] at h
  simp only [moment,mul_sub,sum_sub_distrib,← sum_mul,Finset.mul_sum]
  linarith

lemma inactive {C : Finset W} {x : W} {i : B} (h : i ∉ active cs C x) :
    (C.card : ℤ) ≤ m.moment cs C x i := by
  have pos (y) (hy : y ∈ C) : 1 ≤ m.value cs (y*x⁻¹) i := by
    have no : ¬cs.IsRightDescent (y*x⁻¹) i := fun d =>
      h (mem_filter.mpr ⟨mem_univ _,y,mem_filter.mpr ⟨hy,d⟩⟩)
    exact m.toSystem.positive cs m.unit _ _
      ((cs.length_mul_simple _ i).resolve_right (fun v => no (cs.isRightDescent_iff.mpr v)))
  simpa [moment] using sum_le_sum pos

lemma budget (C : Finset W) (x : W) :
    ∑ i ∈ active cs C x, m.d i * (m.moment cs C x i - C.card) ≤ e * C.card := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_) (m.total cs C x)
  intro i _ h
  exact mul_nonneg (le_trans zero_le_one (m.pos i)) (sub_nonneg.mpr (m.inactive cs h))

lemma light {C : Finset W} {x : W} (s : active cs C x) (t : ℤ)
    (ht : 0 < t) (b : t * e ≤ ∑ i ∈ active cs C x, m.d i) :
    ∃ i ∈ active cs C x, t * (m.moment cs C x i - C.card) ≤ C.card := by
  by_contra! no
  have l := sum_lt_sum_of_nonempty (show (active cs C x).Nonempty from ⟨s,s.property⟩)
    (fun i hi => mul_lt_mul_of_pos_left (no i hi) (show 0 < m.d i from m.pos i))
  have g : (∑ i ∈ active cs C x, m.d i) * (C.card : ℤ) <
      t * ∑ i ∈ active cs C x, m.d i * (m.moment cs C x i - C.card) := by
    simp only [sum_mul,mul_sum]
    simpa only [mul_left_comm t] using l
  have p := mul_le_mul_of_nonneg_right b (Int.natCast_nonneg C.card)
  rw [mul_assoc] at p
  exact g.not_ge ((mul_le_mul_of_nonneg_left (m.budget cs C x) ht.le).trans p)

lemma light_zero (z : e = 0) {C : Finset W} {x : W} (s : (active cs C x).Nonempty) :
    ∃ i ∈ active cs C x, m.moment cs C x i ≤ C.card := by
  by_contra! no
  have p : 0 < ∑ i ∈ active cs C x, m.d i * (m.moment cs C x i - C.card) :=
    sum_pos (fun i hi => mul_pos (show 0 < m.d i from m.pos i)
      (sub_pos.mpr (no i hi))) s
  have := m.budget cs C x
  subst e
  rw [zero_mul] at this
  exact p.not_ge this

end

end YiboGaoWeylConvexBalance.Gaps.Model
