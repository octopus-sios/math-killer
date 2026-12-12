import Conjectures.PetrGradientBalance

namespace PetrTemperateIntersecting.Gradient
open Finset


variable {α : Type*} [DecidableEq α]

/-- Charge-count bound from pairs of rows. A common upper bound by
the number of such pairs is independent of how each T distributes its
missing-face payments. -/
theorem by_pairs {U : Finset (Finset α)} {K A : Finset α}
    (wt : Finset α → ℚ)
    (h : ∀ T ∈ U, K ⊆ T ∧ T.card = K.card+2 ∧ T \ K ⊆ A)
    (hw : ∀ T ∈ U, wt T ≤ 2) :
    ∑ T ∈ U, wt T ≤ (A.card : ℚ)^2 ∧
    (A.card < 2 → ∑ T ∈ U, wt T ≤ 0) := by
  have hc : U.card ≤ A.card.choose 2 := by
    rw [← card_powersetCard]
    apply card_le_card_of_injOn (fun T => T \ K)
    · intro T hT
      obtain ⟨h₁,h₂,h₃⟩ := h T hT
      exact mem_powersetCard.mpr ⟨h₃, by rw [card_sdiff_of_subset h₁,h₂]; omega⟩
    · intro T hT W hW he
      change T \ K = W \ K at he
      exact (sdiff_union_of_subset (h T hT).1).symm.trans
        ((congrArg (· ∪ K) he).trans (sdiff_union_of_subset (h W hW).1))
  have hsum : ∑ T ∈ U, wt T ≤ (A.card.choose 2 : ℚ)*2 := by
    have hu := sum_le_card_nsmul U wt 2 hw
    rw [nsmul_eq_mul] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by norm_num))
  constructor
  · have hb := Nat.choose_succ_right_eq A.card 1
    rw [Nat.choose_one_right] at hb
    have hj : A.card.choose 2 * 2 ≤ A.card^2 := by
      rw [hb, sq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact hsum.trans (by exact_mod_cast hj)
  · intro hm
    simpa [Nat.choose_eq_zero_of_lt hm] using hsum

/-- Discount the rows excluded by the tiny-row threshold.
The sum of raw cost counts may exceed the sum of charged tokens
because of the divisor d. -/
theorem discount_rows {β : Type*} [DecidableEq β] {U A : Finset β} (ha : A ⊆ U)
    (cost d : β → ℚ) (k : ℚ)
    (hc : ∀ T ∈ U, 0 ≤ cost T)
    (hb : ∑ T ∈ U, cost T ≤ k^2)
    (hd : ∀ T ∈ U, T ∉ A → 10^9 ≤ d T) :
    ∑ T ∈ U, cost T / d T ≤ (∑ T ∈ A, cost T / d T) + k^2/10^9 := by
  have hs : ∑ T ∈ U \ A, cost T ≤ k^2 :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun x hx _ => hc x hx)).trans hb
  rw [← sum_sdiff ha, add_comm]
  apply add_le_add_right
  refine le_trans ?_ (div_le_div_of_nonneg_right hs (by norm_num : (0:ℚ) ≤ 10^9))
  have he : (∑ T ∈ U \ A, cost T) / 10^9 = ∑ T ∈ U \ A, cost T / 10^9 := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [he]
  apply sum_le_sum
  intro T hT
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hT
  exact div_le_div_of_nonneg_left (hc T ht) (by norm_num) (hd T ht hn)

/-- Local accounting with abstract row sets. On the paid family U,
every t-set extends K by two eligible rows. A t-set with divisor ≤10⁹
extends K by two tiny rows. The last two hypotheses bound raw endpoint
counts, not the discounted counts. -/
theorem row_payment {U : Finset (Finset α)} {K R A : Finset α}
    (cost d : Finset α → ℚ) (m : ℚ)
    (hk : (10:ℚ)^18 ≤ K.card)
    (h : ∀ T ∈ U, K ⊆ T ∧ T.card = K.card+2 ∧ T \ K ⊆ R)
    (ht : ∀ T ∈ U, d T ≤ 10^9 → T \ K ⊆ A)
    (hd : ∀ T ∈ U, 1 ≤ d T)
    (hc : ∀ T ∈ U, 0 ≤ cost T)
    (hw : ∀ T ∈ U, cost T ≤ 2*d T)
    (hraw : ∑ T ∈ U, cost T ≤ 67/100*(K.card:ℚ)^2)
    (hmir : ∑ T ∈ U with d T ≤ 10^9, cost T ≤ m) :
    2 * ∑ T ∈ U, cost T / d T ≤
      (if K.card ≤ 10000*R.card then
        922/1000 * (999/1000*((K.card:ℚ)*A.card+m) - (2*10^9+4000)*K.card) else 0)
      + (if 2 ≤ R.card then (K.card:ℚ)*R.card/5000 else 0) := by
  let V := U.filter fun T => d T ≤ 10^9
  have ha : V ⊆ U := filter_subset _ _
  have hw' : ∀ T ∈ U, cost T / d T ≤ 2 := fun T hT =>
    (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hd T hT))).mpr (hw T hT)
  have he := by_pairs (fun T => cost T / d T) h hw'
  by_cases hr : 2 ≤ R.card
  · have hh : ∀ T ∈ V, K ⊆ T ∧ T.card = K.card+2 ∧ T \ K ⊆ A := by
      intro T hT
      exact ⟨(h T (ha hT)).1, (h T (ha hT)).2.1, ht T (ha hT) (mem_filter.mp hT).2⟩
    have hp := by_pairs (fun T => cost T / d T) hh (fun T hT => hw' T (ha hT))
    have hm : ∑ T ∈ V, cost T / d T ≤ ∑ T ∈ V, cost T :=
      sum_le_sum fun T hT => div_le_self (hc T (ha hT)) (hd T (ha hT))
    have hcap := hm.trans ((sum_le_sum_of_subset_of_nonneg ha
      (fun x hx _ => hc x hx)).trans hraw)
    have hrest := discount_rows ha cost d K.card hc
      (by linarith only [hraw,sq_nonneg (K.card:ℚ)]) (by
        intro T hT hnot
        exact (lt_of_not_ge (fun h => hnot (mem_filter.mpr ⟨hT,h⟩))).le)
    have hl := local_cost hk (Nat.cast_nonneg R.card) (Nat.cast_nonneg A.card)
      he.1 hp.1 (hm.trans hmir) hcap hrest
    have hi : (K.card : ℚ)/10000 ≤ R.card ↔ K.card ≤ 10000*R.card := by
      rw [div_le_iff₀ (by norm_num : (0:ℚ) < 10000), mul_comm]
      exact_mod_cast Iff.rfl
    rw [ite_eq_left hr]
    simp only [hi] at hl
    exact hl
  · have hl : ¬ K.card ≤ 10000*R.card := by
      have hk' : 10^18 ≤ K.card := by exact_mod_cast hk
      omega
    rw [ite_eq_right hl, ite_eq_right hr]
    linarith only [he.2 (not_le.mp hr)]

/-- Distinct labels cannot be charged twice at the same endpoint. -/
theorem count_labels {β : Type*} [DecidableEq β] (U : Finset β)
    (ends : β → Finset α) (R : Finset α) (hsub : ∀ T ∈ U, ends T ⊆ R)
    (huniq : ∀ T ∈ U, ∀ T' ∈ U, ∀ a ∈ ends T, a ∈ ends T' → T = T') :
    ∑ T ∈ U, ((ends T).card : ℚ) ≤ R.card := by
  have he : (U.biUnion ends).card = ∑ T ∈ U, (ends T).card := by
    apply card_biUnion
    intro T ht T' ht' hn
    exact disjoint_left.mpr fun a ha hb => hn (huniq T ht T' ht' a ha hb)
  have hh : U.biUnion ends ⊆ R := by
    intro a ha
    obtain ⟨T,ht,h⟩ := mem_biUnion.mp ha
    exact hsub T ht h
  have hb := card_le_card hh
  rw [he] at hb
  exact_mod_cast hb

/-- Two bounds on the sum of endpoint weights: at most two per
participating low set, and at most one per incident vertex. -/
theorem endpoint_bound {β : Type*} [DecidableEq β] {U : Finset β}
    (ends : β → Finset α) {R : Finset α} (z l k : ℕ)
    (hs : ∀ T ∈ U, ends T ⊆ R)
    (huniq : ∀ T ∈ U, ∀ T' ∈ U, ∀ a ∈ ends T, a ∈ ends T' → T = T')
    (hp : ∀ T ∈ U, (ends T).card ≤ 2)
    (hl : (U.filter fun T => (ends T).Nonempty).card ≤ l)
    (hz : R.card ≤ z)
    (hcap : z+l ≤ k+1) (hk : 200 ≤ k) :
    ∑ T ∈ U, ((ends T).card : ℚ) ≤ 67/100*(k:ℚ) := by
  have hb : ∑ T ∈ U, ((ends T).card : ℚ) ≤ z :=
    (count_labels U ends R hs huniq).trans (by exact_mod_cast hz)
  have hc : ∑ T ∈ U, ((ends T).card : ℚ) ≤ (l:ℚ)*2 := by
    let B := U.filter fun T => (ends T).Nonempty
    have he : ∑ T ∈ U, ((ends T).card : ℚ) = ∑ T ∈ B, ((ends T).card : ℚ) := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro T hT hn
      have hh : ¬ (ends T).Nonempty := fun h => hn (mem_filter.mpr ⟨hT,h⟩)
      simp [not_nonempty_iff_eq_empty.mp hh]
    rw [he]
    have h := sum_le_card_nsmul B (fun T => ((ends T).card : ℚ)) 2
      (fun T hT => by exact_mod_cast hp T (mem_filter.mp hT).1)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by norm_num))
  linarith only [hb,hc,show (z:ℚ)+l ≤ k+1 by exact_mod_cast hcap,
    show (200:ℚ) ≤ k by exact_mod_cast hk]

end PetrTemperateIntersecting.Gradient
