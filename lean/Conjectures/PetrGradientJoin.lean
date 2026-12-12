import Conjectures.PetrGradientCost
import Conjectures.PetrTemperateGradient

/-! Payment of selected-face charges by the residual gradient reserve.
Here U K is the family of selected t-sets containing K; cost K T
counts the endpoints before dividing by the shadow size. -/
namespace PetrTemperateIntersecting.Gradient
open Finset
open PetrTemperateIntersecting.Slice

variable {α : Type*} [DecidableEq α] [Fintype α]

theorem selected_cost {k : ℕ} {D : Finset (Finset α)}
    (hk : 10^18 ≤ k) (hn : Fintype.card α = 2*k)
    (hd : D ⊆ Slice.layer α k) (hi : Intersecting D)
    {U : Finset α → Finset (Finset α)}
    {cost : Finset α → Finset α → ℚ}
    (h : ∀ K ∈ D, ∀ T ∈ U K, K ⊆ T ∧ T.card = k+2 ∧ T \ K ⊆ qRows k D K)
    (hc : ∀ K ∈ D, ∀ T ∈ U K, 0 ≤ cost K T)
    (hw : ∀ K ∈ D, ∀ T ∈ U K, cost K T ≤ 2*shadowCount D T)
    (hraw : ∀ K ∈ D, ∑ T ∈ U K, cost K T ≤ 67/100*(k:ℚ)^2)
    (hmir : ∀ K ∈ D, ∑ T ∈ U K with shadowCount D T ≤ 10^9, cost K T ≤
      (mirrorCount D K : ℚ)) :
    2 * ∑ K ∈ D, ∑ T ∈ U K, cost K T / shadowCount D T ≤ 94/100 * V k D := by
  have hrow := q_bound (k := k) (by omega) hn hd
  have hmark := marks_large_q (k := k) (by omega) hn hd hi
  apply aggregate_cost (V_nonneg _ _) hrow hmark
  have sumdiv (S : Finset (Finset α)) (f : Finset α → ℚ) (v : ℚ) :
      (∑ x ∈ S, f x) / v = ∑ x ∈ S, f x / v := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [mul_sum, sum_filter, sum_filter, mul_sum, sumdiv D, ← sum_add_distrib]
  apply sum_le_sum
  intro K hK
  have hkK : K.card = k := (mem_powersetCard.mp (hd hK)).2
  have hrow' : ∀ T ∈ U K, K ⊆ T ∧ T.card = K.card+2 ∧ T \ K ⊆ qRows k D K := by
    rw [hkK]
    exact h K hK
  have ht : ∀ T ∈ U K, shadowCount D T ≤ 10^9 → T \ K ⊆ tinyRows D K := by
    intro T hT hl a ha
    obtain ⟨hat,hak⟩ := mem_sdiff.mp ha
    have hu := insert_subset hat (h K hK T hT).1
    refine mem_filter.mpr ⟨mem_compl.mpr hak, le_trans ?_ hl⟩
    unfold shadowCount
    apply Nat.cast_le.mpr
    apply card_le_card
    intro A hA
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨h₁,h₂.trans hu⟩
  have hd' : ∀ T ∈ U K, 1 ≤ shadowCount D T := by
    intro T hT
    have hne : (D.filter (· ⊆ T)).Nonempty :=
      ⟨K, mem_filter.mpr ⟨hK,(h K hK T hT).1⟩⟩
    unfold shadowCount
    exact_mod_cast (show 1 ≤ (D.filter (· ⊆ T)).card from card_pos.mpr hne)
  have hk' : (10:ℚ)^18 ≤ K.card := by rw [hkK]; exact_mod_cast hk
  have hb := row_payment (cost K) (shadowCount D) (mirrorCount D K) hk'
    hrow' ht hd' (hc K hK) (hw K hK) (by rw [hkK]; exact hraw K hK) (hmir K hK)
  rw [hkK] at hb
  unfold q marks
  by_cases h₁ : k ≤ 10000*(qRows k D K).card <;>
    by_cases h₂ : 2 ≤ (qRows k D K).card <;>
    simp only [h₁,h₂,↓reduceIte,mul_zero,zero_div] at hb ⊢ <;> exact hb

end PetrTemperateIntersecting.Gradient
