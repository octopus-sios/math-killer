import Conjectures.PetrGradientTokens
import Conjectures.PetrGradientIncidence

namespace PetrTemperateIntersecting.Gradient
open Finset
open PetrTemperateIntersecting.Slice

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {k : ℕ} {F : Finset (Finset α)}

theorem linear_loss (hk : 10^18 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) (ht : Temperate F) (hf : Filled F)
    {τ : Finset α → ℚ} (hτ : ∀ T, 0 ≤ τ T ∧ τ T ≤ 1) :
    (∑ T ∈ level F (k+2), (1-τ T) * (2 * shadowCount (virtualLayer F k) T)) ≤
      (∑ X ∈ univ.powersetCard (k+1), ((k:ℚ)-1-load τ Xᶜ)*faceBill F k X) +
      (47/100 * V k (virtualLayer F k) + ∑ Z ∈ freeHit F k, capacity F k Z) := by
  obtain ⟨M,hm⟩ := choose_missing hf ht k
  let D := virtualLayer F k
  have he := sum_le_sum (s := level F (k+2)) fun T hT =>
    one_top (by omega) hn hi hf hm hT (hτ T).1 (hτ T).2
  rw [sum_add_distrib] at he
  refine he.trans (add_le_add ?_ ?_)
  · rw [← bill_incidence (by omega) hn τ (faceBill F k)]
    refine sum_le_sum_of_subset_of_nonneg (level_sub (fun X _ => subset_univ X) _) ?_
    intro T _ _
    exact sum_nonneg fun _ _ => mul_nonneg (sub_nonneg.mpr (hτ T).2) (faceBill_nonneg _ _ _)
  · have hs := selected_endpoints hk hn hf ht hi (M := M) (fun T hT => (hm T hT).2.2.le)
    have hu := free_endpoints hi hn M
    have hz : (∑ T ∈ level F (k+2), ∑ K ∈ D with K ⊆ T,
        (selectedRaw F k M K T + freeRaw F k M K T) / shadowCount D T) =
        (∑ K ∈ D, ∑ T ∈ tops F k K, selectedRaw F k M K T / shadowCount D T) +
        (∑ K ∈ D, ∑ T ∈ tops F k K, freeRaw F k M K T / shadowCount D T) := by
      simp only [tops,sum_filter,add_div]
      rw [sum_comm,← sum_add_distrib]
      apply sum_congr rfl
      intro K _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro T _
      by_cases h : K ⊆ T <;> simp [h]
    unfold D at hz
    rw [hz]
    exact add_le_add (by linarith only [hs]) hu

end PetrTemperateIntersecting.Gradient
