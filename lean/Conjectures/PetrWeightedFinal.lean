import Conjectures.PetrGradientFinal
import Conjectures.PetrWeighted
import Conjectures.PetrWeightedFace
import Conjectures.PetrWeightedEnds

/-! Closing the weighted endpoint argument. -/
namespace PetrTemperateIntersecting.Gradient
open Finset
open PetrTemperateIntersecting.Slice

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {k : ℕ} {F : Finset (Finset α)}
theorem linear_loss_w (hk : 65536 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) (ht : Temperate F) (hf : Filled F)
    {τ : Finset α → ℚ} (hτ : ∀ T, 0 ≤ τ T ∧ τ T ≤ 1) :
    (∑ T ∈ level F (k+2), (1-τ T) * (2 * shadowCount (virtualLayer F k) T)) ≤
      (∑ X ∈ univ.powersetCard (k+1), ((k:ℚ)-1-load τ Xᶜ)*faceBill F k X) +
      (481/1000 * V k (virtualLayer F k) + ∑ Z ∈ freeHit F k, capacity F k Z) := by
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
  · have hs := Weighted.selected_endpoints hk hn hf ht hi (M := M) (fun T hT => (hm T hT).2.2.le)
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

theorem scaled_low_w (hk : 65536 ≤ k) (hn : Fintype.card α = 2*k)
    (ht : Temperate F) (hf : Filled F) :
    240*(L₂ F k / (k:ℚ)^2) ≤ V k (virtualLayer F k) / (k:ℚ)^2 := by
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  apply Weighted.many_low_of_closure hk hn (virtual_sub F k) ht
  · intro R hR A hA hs
    exact mem_virtualLayer.mpr ⟨(mem_powersetCard.mp hA).2,R,(mem_filter.mp hR).1,hs⟩
  · intro Y hY A hA hs
    exact middle_inside hf (mem_filter.mp hY).1 hA hs

/- The selected, empty and forced complementary faces can be charged
simultaneously. The unused virtual k-sets are paid for later. -/
set_option maxHeartbeats 1000000 in
theorem total_budget_w (hk : 65536 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) (ht : Temperate F) (hf : Filled F)
    {g : Finset α → ℚ} (hτ : ∀ T, 0 ≤ tau k g T ∧ tau k g T ≤ 1)
    (hs : ∀ A, 0 < g A → ∃ B ∈ F, k+3 ≤ B.card ∧ A ⊆ B) :
    lam k*highU k g - 2*highW k F g + linearPrice F k (tau k g) / H k +
      Q F k + 962/1000*(V k (virtualLayer F k)/(k:ℚ)^2) + lam k*deepL F k +
      21/10*(1/(k:ℚ))*(freeHit F k).card + 4*(L₂ F k / (k:ℚ)^2) ≤
        (freeFaces F k).card + 99/100*(V k (virtualLayer F k)/(k:ℚ)^2) := by
  have hk' : 100 ≤ k := by omega
  have hkp : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hx : 1/(k:ℚ) ≤ 1/1000 := by
    field_simp
    linarith only [show (1000:ℚ) ≤ k by exact_mod_cast (show 1000 ≤ k by omega)]
  have he : ((freeHit F k).card:ℚ) + (emptyFaces F k).card = (freeFaces F k).card := by
    rw [← Nat.cast_add,emptyFaces_card]
  have hw := high_load_W (by omega : 3 ≤ k) F g
  have hu := high_load_U (by omega : 3 ≤ k) g
  have hs' := tau_supported hk' hf hs
  have hm := witness_est hk' hn hi hτ hs' hw
  have hp := price_total_bound hk' hn hi hτ hs' hu hw
  have hb := Weighted.static_account (x := 1/(k:ℚ)) (f := lam k * (emptyFaces F k).card)
    (by positivity) hx
    (div_nonneg (V_nonneg _ _) (sq_nonneg _))
    (div_nonneg (show 0 ≤ L₂ F k from deepL₂_nonneg F k) (sq_nonneg _))
    (scaled_low_w hk hn ht hf)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (highW_nonneg hk' F hτ)
    (capacity_budget hk' hi) le_rfl hm le_rfl (capacity_budget' hk' F)
  unfold lam at hp ⊢
  simp only [lam] at hb
  linarith only [he,hp,hb]

theorem paid_linear_w (hk : 65536 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) (ht : Temperate F) (hf : Filled F)
    {g : Finset α → ℚ} (hτ : ∀ T, 0 ≤ tau k g T ∧ tau k g T ≤ 1) :
    (∑ T ∈ level F (k+2), (1 - highTau k g T) * (rate k * shadowCount (virtualLayer F k) T)) ≤
      linearPrice F k (tau k g)/H k + Q F k + 962/1000*(V k (virtualLayer F k)/(k:ℚ)^2) := by
  have hk' : 100 ≤ k := by omega
  have h := div_le_div_of_nonneg_right (linear_loss_w hk hn hi ht hf hτ) (Hp hk').le
  have he :
      (∑ T ∈ level F (k+2), (1 - highTau k g T) * (rate k * shadowCount (virtualLayer F k) T)) =
      (∑ T ∈ level F (k+2), (1 - tau k g T) * (2 * shadowCount (virtualLayer F k) T)) / H k := by
    rw [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro T hT
    rw [tau,ite_eq_left (mem_filter.mp hT).2,rate_eq hk']
    ring
  rw [he]
  refine h.trans ?_
  have hd := Hdiv hk' (V_nonneg k (virtualLayer F k))
  unfold linearPrice Q r
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [hd]

set_option maxHeartbeats 1000000 in
theorem filled_bound_w (hk : 65536 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) (ht : Temperate F) (hf : Filled F) :
    F.card ≤ target k := by
  have hk' : 100 ≤ k := by omega
  have hd := virtual_sub F k
  obtain ⟨g,hg,hs,hC⟩ := high_layer hn (by omega) ht hd
    (fun A hA _ K hK hKA => middle_inside hf hA hK hKA)
  have hτ := tau_bounds hn (by omega) hg
  have hb := total_budget_w hk hn hi ht hf hτ hs
  have hc := paid_linear_w hk hn hi ht hf hτ
  have hlu := mul_le_mul_of_nonneg_right (ratio_upper hk') (highU_nonneg hk' hτ)
  have hl := paid_low hk' hn hi ht hf
  have ha := gradient_bound (by omega) hn hd (virtual_cap hi hn)
  have ht' := family_account hk' hn hi
  change ((virtualLayer F k).card : ℚ) +
      (∑ T ∈ univ.powersetCard (k+2), (1 - rate k / 2 * shadowCount (virtualLayer F k) T)^2)
      ≤ (target k:ℚ) - N k (k+1) - 99/100 * V k (virtualLayer F k) / k^2 at ha
  rw [mul_div_assoc] at ha
  apply (Nat.cast_le (α := ℚ)).mp
  linarith only [ha,hb,hc,hC,hlu,hl,ht']

end PetrTemperateIntersecting.Gradient

namespace PetrTemperateIntersecting

/-- Petr–Turek Conjecture 1.7 for all sufficiently large k. There is no
restriction on the ranks of the members. -/
theorem unrestricted_weighted {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}
    (hk : 65536 ≤ k) (hn : Fintype.card α = 2*k)
    {F : Finset (Finset α)} (hi : Intersecting F) (ht : Temperate F) :
    F.card ≤ target k := by
  obtain ⟨G,he,hgi,hgt,hgf⟩ := exists_filled hi ht
  rw [← he]
  exact Gradient.filled_bound_w hk hn hgi hgt hgf

/-- The unrestricted maximum, including attainment. -/
theorem unrestricted_weighted_exact (k : ℕ) (hk : 65536 ≤ k) :
    (∀ F : Finset (Finset (Fin (2*k))), Intersecting F → Temperate F →
      F.card ≤ (2*k).choose k / 2 + (2*k).choose (k+1) + (2*k-1).choose (k+2)) ∧
    (∃ F : Finset (Finset (Fin (2*k))), Intersecting F ∧ Temperate F ∧
      F.card = (2*k).choose k / 2 + (2*k).choose (k+1) + (2*k-1).choose (k+2)) := by
  exact ⟨fun _ hi ht => unrestricted_weighted hk (by simp) hi ht,
    lightning_lower_bound k (by omega)⟩

end PetrTemperateIntersecting
