import Conjectures.PetrGradientEnds
import Conjectures.PetrWeightedGradient

/-! Selected-face endpoint costs paid by the weighted gradient allocation. -/
namespace PetrTemperateIntersecting.Weighted
open Finset
open PetrTemperateIntersecting.Slice
open PetrTemperateIntersecting.Gradient

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {k : ℕ} {F : Finset (Finset α)} {K : Finset α} {M : Finset α → Finset α}

omit [Fintype α] in
/-- At small divisors pay two extra copies of the discounted cost.
At every other divisor the raw cost already pays for three copies. -/
private theorem divisor_split (U D : Finset (Finset α)) (c : Finset α → ℚ)
    (hc : ∀ T ∈ U, 0 ≤ c T) (hd : ∀ T ∈ U, 1 ≤ shadowCount D T) :
    3 * (∑ T ∈ U, c T / shadowCount D T) ≤
      2 * (∑ T ∈ U with shadowCount D T ≤ 2, c T / shadowCount D T) + ∑ T ∈ U, c T := by
  rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro T hT
  split
  · linarith only [div_le_self (hc T hT) (hd T hT)]
  · rename_i h
    have h3 : 3 ≤ shadowCount D T := by
      unfold shadowCount at h ⊢
      have hh : 2 < (D.filter (· ⊆ T)).card := by exact_mod_cast not_le.mp h
      exact_mod_cast (show 3 ≤ (D.filter (· ⊆ T)).card from Nat.succ_le_of_lt hh)
    rw [mul_zero, zero_add, ← mul_div_assoc]
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hd T hT))).mpr
      ((mul_le_mul_of_nonneg_right h3 (hc T hT)).trans_eq (mul_comm _ _))

/-- For fixed i in K each endpoint label a gives a present middle set on
the opposite face, and the label determines the top. No divisor cutoff
is needed here. -/
private theorem raw_mirrors (hn : Fintype.card α = 2*k) (hK : K ∈ virtualLayer F k) :
    ∑ T ∈ tops F k K, selectedRaw F k M K T ≤ mirrors (virtualLayer F k) K := by
  have row (i : α) (hi : i ∈ K) :
      ∑ T ∈ tops F k K, ((ends F k M K T i).card : ℚ) ≤
        (present (virtualLayer F k) (insert i Kᶜ)).card := by
    apply count_labels _ (fun T => ends F k M K T i)
    · intro T hT a ha
      exact mem_filter.mpr ⟨(end_data ha).2.2.2.1, end_virtual hn hK (mem_filter.mp hT).2 hi ha⟩
    · intro T hT T' hT' a ha ha'
      exact end_unique (mem_filter.mp hT).2 (mem_filter.mp hT').2 hi ha ha'
  unfold selectedRaw mirrors
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun i hh => row i (mem_filter.mp hh).1)) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)

private theorem raw_cap (hk : 200 ≤ k) (hn : Fintype.card α = 2*k)
    (hf : Filled F) (ht : Temperate F) (hK : K ∈ virtualLayer F k) :
    ∑ T ∈ tops F k K, selectedRaw F k M K T ≤ 67/100*(k:ℚ)^2 := by
  unfold selectedRaw
  rw [sum_comm]
  have hb := sum_le_card_nsmul (K.filter fun i => insert i Kᶜ ∈ F)
    (fun i => ∑ T ∈ tops F k K, ((ends F k M K T i).card : ℚ))
    (67/100*(k:ℚ)) fun i hh =>
      ends_raw_row hk hn hf ht hK (mem_filter.mp hh).1 (mem_filter.mp hh).2
  rw [nsmul_eq_mul] at hb
  have hs : ((K.filter fun i => insert i Kᶜ ∈ F).card : ℚ) ≤ k :=
    Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (mem_virtualLayer.mp hK).1)
  exact hb.trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by ring))

private theorem endpoint_cost (hk : 65536 ≤ k) (hn : Fintype.card α = 2*k)
    (hf : Filled F) (ht : Temperate F) (hi : Intersecting F)
    (hm : ∀ T ∈ level F (k+2), ((M T).card : ℚ) ≤ shadowCount (virtualLayer F k) T)
    (hK : K ∈ virtualLayer F k) :
    2 * ∑ T ∈ tops F k K, selectedRaw F k M K T / shadowCount (virtualLayer F k) T ≤
      962/1000 * spent k (virtualLayer F k) K := by
  let D := virtualLayer F k
  let U := tops F k K
  let L := U.filter fun T => shadowCount D T ≤ 2
  let c := selectedRaw F k M K
  let w := fun T => c T / shadowCount D T
  have hu : ∀ T ∈ U, K ⊆ T ∧ T.card = K.card+2 ∧ T \ K ⊆ qRows k D K := by
    rw [(mem_virtualLayer.mp hK).1]
    exact fun _ hT => top_rows hf ht hK hT
  have hc : ∀ T ∈ U, 0 ≤ c T := fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hd : ∀ T ∈ U, 1 ≤ shadowCount D T := by
    intro T hT
    have hne : (D.filter (· ⊆ T)).Nonempty :=
      ⟨K, mem_filter.mpr ⟨hK,(hu T hT).1⟩⟩
    unfold shadowCount
    exact_mod_cast (show 1 ≤ (D.filter (· ⊆ T)).card from card_pos.mpr hne)
  have hw : ∀ T ∈ U, w T ≤ 2 := fun T hT =>
    (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hd T hT))).mpr
      (selectedRaw_two hK hT (hm T (mem_filter.mp hT).1))
  have hp := by_pairs w hu hw
  have hz : (q k D K : ℚ) < 2 → ∑ T ∈ U, w T ≤ 0 := by
    intro hq
    unfold q at hq
    exact hp.2 (by exact_mod_cast hq)
  -- A top of divisor at most two uses two distinct small rows.
  have ha : L ⊆ U := filter_subset _ _
  have hl : ∀ T ∈ L, K ⊆ T ∧ T.card = K.card+2 ∧ T \ K ⊆ small D K := by
    intro T hT
    obtain ⟨hu₁,hu₂,_⟩ := hu T (ha hT)
    refine ⟨hu₁,hu₂,?_⟩
    intro a ha'
    obtain ⟨hat,hak⟩ := mem_sdiff.mp ha'
    exact mem_filter.mpr ⟨mem_compl.mpr hak,
      (shadow_mono (insert_subset hat hu₁)).trans (mem_filter.mp hT).2⟩
  have hs := (by_pairs w hl (fun T hT => hw T (ha hT))).1
  have hraw : ∑ T ∈ L, w T ≤ ∑ T ∈ U, c T := by
    have h : ∑ T ∈ L, w T ≤ ∑ T ∈ L, c T :=
      sum_le_sum fun T hT => div_le_self (hc T (ha hT)) (hd T (ha hT))
    exact h.trans (sum_le_sum_of_subset_of_nonneg ha fun T hT _ => hc T hT)
  have hr := raw_mirrors (M := M) hn hK
  exact local_energy hk hn (virtual_sub F k) (virtual_intersecting hi k) hK
    hz hp.1 hs (hraw.trans (raw_cap (by omega) hn hf ht hK)) (hraw.trans hr)
    ((divisor_split U D c hc hd).trans (add_le_add (le_refl _) hr))

/-- The selected-face endpoint charges before division by H consume
at most .481 of the residual gradient. -/
theorem selected_endpoints (hk : 65536 ≤ k) (hn : Fintype.card α = 2*k)
    (hf : Filled F) (ht : Temperate F) (hi : Intersecting F)
    (hm : ∀ T ∈ level F (k+2), ((M T).card : ℚ) ≤ shadowCount (virtualLayer F k) T) :
    2 * ∑ K ∈ virtualLayer F k, ∑ T ∈ tops F k K,
      selectedRaw F k M K T / shadowCount (virtualLayer F k) T ≤
      962/1000 * V k (virtualLayer F k) := by
  have he := spent_bound hn (virtual_sub F k) (virtual_intersecting hi k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℚ) ≤ 962/1000))
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun _ hK => endpoint_cost hk hn hf ht hi hm hK

end PetrTemperateIntersecting.Weighted
