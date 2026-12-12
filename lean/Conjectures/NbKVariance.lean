import Conjectures.NbKReduction

/-! A weighted variance lower bound. No hypotheses on the volume outside the sets. -/

noncomputable section
namespace NbK
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Net
set_option linter.unusedSectionVars false
variable (G : Net V)

/-- Energy about the degree-weighted center. -/
def radius (h : G.Admissible) (t : V) := (∑ x, G.d x * H h x t) / G.D ^ 2

variable {G}
theorem radius_eq (h : G.Admissible) (t : V) :
    ∃ J, G.Skew J ∧ (∀ x, G.div J x = G.sink t x) ∧
      G.radius h t = G.energy J / G.D ^ 2 := by
  obtain ⟨J, v, e, hv⟩ := H_spec h t
  refine ⟨J, e.skew, e.balance, ?_⟩
  rw [radius, e.cost]
  congr 1
  simp only [hv, sink, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, if_true]
  rw [← sum_mul, show ∑ x, G.d x = G.D from rfl, mul_comm G.D]
  exact congrArg (· - v t * G.D) (sum_congr rfl fun _ _ => mul_comm _ _)

theorem radius_nn (h : G.Admissible) (t : V) : 0 ≤ G.radius h t := by
  obtain ⟨J, _, _, he⟩ := radius_eq h t
  rw [he]
  exact div_nonneg (energy_nn h J) (sq_nonneg _)

theorem radius_total (h : G.Admissible) : (∑ x, G.d x * G.radius h x) = G.mainTerm := by
  rw [← H_average h]
  simp only [radius, total, div_eq_mul_inv, sum_mul, mul_assoc]

private theorem weighted_square {A B : ℝ} (_ha : 0 ≤ A) (_hb : 0 ≤ B) (x y : ℝ) :
    A * B * (y - x)^2 ≤ (A+B) * (A * x^2 + B * y^2) := by
  linarith only [sq_nonneg (A*x + B*y)]

theorem radius_pair (h : G.Admissible) (s t : V) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    A * B * G.R s t ≤ (A+B) * (A * G.radius h s + B * G.radius h t) := by
  obtain ⟨I, si, bi, ei⟩ := radius_eq h s
  obtain ⟨J, sj, bj, ej⟩ := radius_eq h t
  let F (x y : V) := (J x y - I x y) / G.D
  have sk : G.Skew F := by
    intro x y hy
    unfold F
    rw [si x y hy, sj x y hy]
    ring
  have bal (x : V) : G.div F x = unitSupply s t x := by
    simp only [F, div, div_eq_mul_inv, ← sum_mul, sum_sub_distrib]
    change (G.div J x - G.div I x) * G.D⁻¹ = _
    rw [bj, bi, ← div_eq_mul_inv, div_eq_iff (Dp h).ne']
    unfold sink unitSupply
    split_ifs <;> ring
  rw [ei, ej]
  apply (mul_le_mul_of_nonneg_left (R_le h sk bal) (mul_nonneg ha hb)).trans
  unfold energy arcs
  simp only [div_eq_mul_inv, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have hq := mul_le_mul_of_nonneg_left (weighted_square ha hb (I x y) (J x y))
    (mul_nonneg (rn h x y) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (inv_nonneg.mpr (sq_nonneg G.D))))
  unfold F
  simp only [div_eq_mul_inv, mul_pow, inv_pow]
  linarith only [hq]

def vol (G : Net V) (S : Finset V) := ∑ x ∈ S, G.d x

theorem vol_nn (h : G.Admissible) (S : Finset V) : 0 ≤ G.vol S :=
  sum_nonneg fun x _ => (dp h x).le

theorem main_nn (h : G.Admissible) : 0 ≤ G.mainTerm := by
  rw [← radius_total h]
  exact sum_nonneg fun x _ => mul_nonneg (dp h x).le (radius_nn h x)

/-- Keep just the mass of two separated sets and forget the rest.
The bound uses harmonic combination of their volumes (no total volume loss). -/
theorem separated (h : G.Admissible) {S T : Finset V} (hd : Disjoint S T)
    {L : ℝ} (hl : ∀ s ∈ S, ∀ t ∈ T, L ≤ G.R s t) :
    G.vol S * G.vol T * L ≤ (G.vol S + G.vol T) * G.mainTerm := by
  have hn := mul_nonneg (add_nonneg (vol_nn h S) (vol_nn h T)) (main_nn h)
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simpa [vol] using hn
  rcases T.eq_empty_or_nonempty with rfl | ht
  · simpa [vol] using hn
  obtain ⟨s, hss, ms⟩ := S.exists_min_image (G.radius h) hs
  obtain ⟨t, htt, mt⟩ := T.exists_min_image (G.radius h) ht
  have small : G.vol S * G.radius h s + G.vol T * G.radius h t ≤ G.mainTerm := by
    rw [← radius_total h]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (S ∪ T))
      (fun x _ _ => mul_nonneg (dp h x).le (radius_nn h x)))
    rw [sum_union hd, vol, vol, sum_mul, sum_mul]
    exact add_le_add (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (ms x hx) (dp h x).le)
      (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (mt x hx) (dp h x).le)
  exact (mul_le_mul_of_nonneg_left (hl s hss t htt) (mul_nonneg (vol_nn h S) (vol_nn h T))).trans
    ((radius_pair h s t (vol_nn h S) (vol_nn h T)).trans
      (mul_le_mul_of_nonneg_left small (add_nonneg (vol_nn h S) (vol_nn h T))))

end Net
end NbK

