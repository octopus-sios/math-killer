import Conjectures.NbKFlat

/-! Compare the potential of an original unit electrical flow with
*any* unit flow on the simple quotient. No Dirichlet solve or admissibility
is needed on the quotient, which may have leaves. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V W ι : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype ι]
variable {G : Net V} {r : G.Regions ι}


def halfCost (G : Net V) (x : V) := max 0 ((1:ℝ)/2 - 1/G.d x)
def tariff (G : Net V) (x y : V) := G.halfCost x + G.halfCost y
def budget (G : Net V) (F : V → V → ℝ) :=
  11 * G.arcs (fun x y => G.tariff x y * F x y ^ 2) / 2

theorem tariff_eq (h : G.Admissible) (x y : V) : G.tariff x y = G.r x y := by
  unfold tariff halfCost r
  rw [max_eq_right (sub_nonneg.mpr (inv_bounds h x).2),
    max_eq_right (sub_nonneg.mpr (inv_bounds h y).2)]
  ring

theorem budget_eq (h : G.Admissible) (F : V → V → ℝ) : G.budget F = 11*G.energy F := by
  simp only [budget, tariff_eq h, energy, mul_div_assoc]

namespace Collapse
variable (f : Collapse r W)

theorem tariff_match (h : G.Admissible) {a b : W} (ha : f.Clean a) (hb : f.Clean b) :
    f.Q.tariff a b = G.r (f.ρ a) (f.ρ b) := by
  rw [← tariff_eq h]
  simp only [tariff, halfCost, f.degree ha, f.degree hb]

def bill {G : Net V} (F : V → V → ℝ) (x y : V) :=
  if y ∈ G.N x then G.r x y * F x y ^ 2 else 0

theorem bill_cost (h : G.Admissible) (F : V → V → ℝ) :
    f.Q.arcs (fun a b => bill (G := G) F (f.ρ a) (f.ρ b)) ≤ 2 * G.energy F := by
  let d := bill (G := G) F
  have hn (x y : V) : 0 ≤ d x y := by
    unfold d bill
    split
    · exact mul_nonneg (rn h _ _) (sq_nonneg _)
    · exact le_rfl
  have row (x : V) (S : Finset W) :
      ∑ b ∈ S, d x (f.ρ b) ≤ ∑ y, d x y := by
    rw [← sum_image (f := d x) (f.inj.injOn)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hn x y)
  calc
    _ ≤ ∑ a, ∑ y, d (f.ρ a) y := sum_le_sum fun a _ => row _ _
    _ ≤ ∑ x, ∑ y, d x y := by
      rw [← sum_image (f := fun x => ∑ y, d x y) (f.inj.injOn)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => sum_nonneg fun y _ => hn x y)
    _ = _ := by
      rw [energy, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      refine sum_congr rfl fun x _ => ?_
      unfold d bill
      have hh : univ.filter (fun y => y ∈ G.N x) = G.N x := by ext; simp
      rw [← sum_filter, hh]

private theorem young {v r i j : ℝ} (h : |v| ≤ |r*i|) (hr : 0 ≤ r) :
    2*(v*j) ≤ r*j^2 + r*i^2 := by
  have q : v*j ≤ r * |i| * |j| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    rw [abs_mul, abs_of_nonneg hr] at h
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have he := mul_nonneg hr (sq_nonneg (|i| - |j|))
  rw [sub_sq, sq_abs, sq_abs] at he
  linarith only [q,he]

theorem compare (h : G.Admissible) {s t : V} {v : V → ℝ} {w : W → ℝ} {E : ℝ}
    {F : V → V → ℝ} (e : G.Electrical F v (unitSupply s t))
    (flat : f.Flat v w E) {J : W → W → ℝ} (sk : f.Q.Skew J)
    (bal : ∀ a, f.Q.div J a = unitSupply (f.π s) (f.π t) a) :
    11 * G.R s t ≤ f.Q.budget J + 22*E := by
  have pt (a b : W) (hab : b ∈ f.Q.N a) :
      2*((w a-w b)*J a b) ≤ f.Q.tariff a b * J a b ^ 2 + bill (G := G) F (f.ρ a) (f.ρ b) := by
    by_cases hc : f.Clean a ∧ f.Clean b
    · have he := f.back hc.1.1 hc.2.1 hab
      rw [f.tariff_match h hc.1 hc.2,bill,if_pos he]
      exact young (by rw [e.ohm _ _ he]; exact flat.decrease _ _) (rn h _ _)
    have hw : w a = w b := by
      by_cases ha : f.Clean a
      · exact (flat.fixed b a (f.Q.sym hab) (fun hb => hc ⟨ha,hb⟩)).symm
      · exact flat.fixed a b hab ha
    have hr : 0 ≤ f.Q.tariff a b := add_nonneg (le_max_left _ _) (le_max_left _ _)
    rw [hw, sub_self, zero_mul, mul_zero]
    refine add_nonneg (mul_nonneg hr (sq_nonneg _)) ?_
    unfold bill
    split
    · exact mul_nonneg (rn h _ _) (sq_nonneg _)
    · exact le_rfl
  have sum := arcs_le (G := f.Q)
    (f := fun a b => 2*((w a-w b)*J a b))
    (g := fun a b => f.Q.tariff a b * J a b ^ 2 + bill (G := G) F (f.ρ a) (f.ρ b)) pt
  have lhs : f.Q.arcs (fun a b => 2*((w a-w b)*J a b)) =
      2*f.Q.arcs (fun a b => (w a-w b)*J a b) := by simp only [arcs,mul_sum]
  rw [lhs, ibp sk w] at sum
  simp only [bal,sum_unit,arcs,sum_add_distrib] at sum
  have hc := f.bill_cost h F
  rw [← e.resistance h] at hc
  unfold arcs at hc
  unfold budget arcs
  linarith only [sum,hc,e.drop h,(flat.error s).2,(flat.error t).1]

end Collapse
end Net
end NbK
