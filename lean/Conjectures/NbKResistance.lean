import Conjectures.NbKHit

/-! Resistance via Thomson's principle and the commute identity for sink potentials. -/

noncomputable section
namespace NbK
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Net
set_option linter.unusedSectionVars false
variable (G : Net V)

/-- Supply one unit at s and withdraw one at t. -/
def unitSupply (s t x : V) : ℝ := (if x = s then 1 else 0) - (if x = t then 1 else 0)

/-- Minimum energy for the specified terminals, obtained below.
This definition makes sense even in the presence of zero resistances. -/
def R (s t : V) := sInf {c : ℝ | ∃ F, G.Skew F ∧
  (∀ x, G.div F x = unitSupply s t x) ∧ c = G.energy F}

variable {G}
theorem sum_unit (s t : V) (v : V → ℝ) :
    (∑ x, v x * unitSupply s t x) = v s - v t := by
  simp [unitSupply, mul_sub, sum_sub_distrib]

theorem unit_abs (s t : V) : (∑ x, |unitSupply s t x|) ≤ 2 := by
  calc
    _ ≤ ∑ x : V, ((if x = s then 1 else 0 : ℝ) + if x = t then 1 else 0) := by
      refine sum_le_sum fun x _ => ?_
      unfold unitSupply
      split_ifs <;> norm_num
    _ = _ := by simp [sum_add_distrib]; norm_num

theorem sink_abs (h : G.Admissible) (t : V) : (∑ x, |G.sink t x|) ≤ 2 * G.D := by
  calc
    _ ≤ ∑ x, (G.d x + if x = t then G.D else 0) := by
      refine sum_le_sum fun x _ => ?_
      rw [sink]
      split
      · exact (abs_sub _ _).trans (by rw [abs_of_pos (dp h x), abs_of_pos (Dp h)])
      · simp [abs_of_pos (dp h x)]
    _ = _ := by simp [sum_add_distrib, D, two_mul]

theorem Electrical.resistance (h : G.Admissible) {s t : V} {F : V → V → ℝ} {v : V → ℝ}
    (e : G.Electrical F v (unitSupply s t)) : G.R s t = G.energy F := by
  exact IsLeast.csInf_eq ⟨⟨F, e.skew, e.balance, rfl⟩, by
    rintro c ⟨J, hj, hd, rfl⟩
    exact e.minimal h hj hd⟩

theorem Electrical.drop (h : G.Admissible) {s t : V} {F : V → V → ℝ} {v : V → ℝ}
    (e : G.Electrical F v (unitSupply s t)) : G.R s t = v s - v t := by
  rw [e.resistance h, e.cost, sum_unit]

theorem solveUnit (h : G.Admissible) (s t : V) : ∃ F v, G.Electrical F v (unitSupply s t) :=
  solve h _ (by simp [unitSupply, sum_sub_distrib])

theorem R_nn (h : G.Admissible) (s t : V) : 0 ≤ G.R s t := by
  obtain ⟨F, v, e⟩ := solveUnit h s t
  rw [e.resistance h]
  exact energy_nn h F

theorem R_le (h : G.Admissible) {s t : V} {F : V → V → ℝ}
    (sk : G.Skew F) (bal : ∀ x, G.div F x = unitSupply s t x) :
    G.R s t ≤ G.energy F := by
  obtain ⟨J, v, e⟩ := solveUnit h s t
  rw [e.resistance h]
  exact e.minimal h sk bal

/-- Potential relative to t when every vertex supplies its degree to t. -/
def H (h : G.Admissible) (x t : V) :=
  let v := (solve h (G.sink t) (G.sink_sum t)).choose_spec.choose
  v x - v t

theorem H_spec (h : G.Admissible) (t : V) :
    ∃ J v, G.Electrical J v (G.sink t) ∧ ∀ x, H h x t = v x - v t :=
  ⟨_, _, (solve h (G.sink t) (G.sink_sum t)).choose_spec.choose_spec, fun _ => rfl⟩

theorem H_diag (h : G.Admissible) (t : V) : H h t t = 0 := by simp [H]

theorem H_commute (h : G.Admissible) (s t : V) : H h s t + H h t s = G.D * G.R s t := by
  obtain ⟨J, v, ej, hv⟩ := H_spec h t
  obtain ⟨I, u, ei, hu⟩ := H_spec h s
  have he : G.Electrical (fun x y => (J x y - I x y) / G.D) (fun x => (v x - u x) / G.D)
      (unitSupply s t) := by
    refine ⟨fun x y hy => ?_, fun x => ?_, fun x y hy => ?_⟩
    · rw [ej.skew x y hy, ei.skew x y hy]
      ring
    · unfold div
      simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib]
      change (G.div J x - G.div I x) * G.D⁻¹ = _
      rw [ej.balance, ei.balance, ← div_eq_mul_inv, div_eq_iff (Dp h).ne']
      unfold sink unitSupply
      split_ifs <;> ring
    · rw [← mul_div_assoc, mul_sub, ej.ohm x y hy, ei.ohm x y hy]
      ring
  rw [hv, hu, he.drop h]
  field_simp [(Dp h).ne']
  ring

theorem R_comm (h : G.Admissible) (s t : V) : G.R s t = G.R t s := by
  apply mul_left_cancel₀ (Dp h).ne'
  rw [← H_commute h, ← H_commute h, add_comm]

theorem R_diag (h : G.Admissible) (s : V) : G.R s s = 0 := by
  apply mul_left_cancel₀ (Dp h).ne'
  rw [← H_commute h, H_diag h, zero_add, mul_zero]

end Net
end NbK

