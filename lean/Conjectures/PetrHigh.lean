import Conjectures.PetrTemperateIntersecting

/-!
# High layers in a temperate family

This proves the upper-tail estimate with a virtual middle layer, a double
penalty for selected faces and a linear charge on selected `(k+2)`-sets.
The dependence on the high-layer weight is affine. We take its pointwise
maximizer on `(k+3)`-sets under high members, using zero elsewhere,
rather than constructing a space of chains.
-/

namespace PetrTemperateIntersecting

open Finset

variable {α : Type*} [DecidableEq α] {k : ℕ}

section
variable [Fintype α]

/-- Neighbor average of the high-layer weight above a `(k+2)`-set. -/
def highTau (k : ℕ) (g : Finset α → ℚ) (T : Finset α) : ℚ :=
  dropSum univ (k+2) g T / ((k : ℚ)-2)

/-- Total high-layer weight, scaled to the size of the face layer. -/
def highU (k : ℕ) (g : Finset α → ℚ) : ℚ :=
  N k (k+1) / N k (k+3) * ∑ A ∈ univ.powersetCard (k+3), g A

/-- Weight over selected faces, on the same scale as `highU`. -/
def highW (k : ℕ) (F : Finset (Finset α)) (g : Finset α → ℚ) : ℚ :=
  N k (k+1) / N k (k+3) * ∑ A ∈ univ.powersetCard (k+3),
    g A * shadowCount (level F (k+1)) A / (k+3).choose 2

theorem highTau_bounds (hn : Fintype.card α = 2*k) (hk : 3 ≤ k)
    {g : Finset α → ℚ} (hg : ∀ A ∈ univ.powersetCard (k+3), 0 ≤ g A ∧ g A ≤ 1)
    {T : Finset α} (hT : T.card = k+2) :
    0 ≤ highTau k g T ∧ highTau k g T ≤ 1 := by
  have hp : (0 : ℚ) < k-2 := by linarith [show (3:ℚ) ≤ k by exact_mod_cast hk]
  unfold highTau dropSum
  constructor
  · exact div_nonneg (sum_nonneg fun A h => (hg A (mem_filter.mp h).1).1) hp.le
  · rw [div_le_iff₀ hp, one_mul]
    refine le_trans (sum_le_card_nsmul _ _ 1 (fun A h => (hg A (mem_filter.mp h).1).2)) ?_
    rw [nsmul_eq_mul, mul_one, above_count (subset_univ T) (by omega), hT, card_univ, hn,
      show 2*k-(k+2) = k-2 by omega, show k+2+1-(k+2) = 1 by omega, Nat.choose_one_right,
      Nat.cast_sub (by omega)]
    norm_num

/-- Positive incidence weight forces a high member above the lower set. -/
theorem highTau_support (hk : 3 ≤ k)
    {F : Finset (Finset α)} {g : Finset α → ℚ}
    (hs : ∀ A, 0 < g A → ∃ B ∈ F, k+3 ≤ B.card ∧ A ⊆ B)
    {T : Finset α} (h : 0 < highTau k g T) :
    ∃ B ∈ F, k+3 ≤ B.card ∧ T ⊆ B := by
  by_contra hm
  have hp : (0 : ℚ) < k-2 := by linarith [show (3:ℚ) ≤ k by exact_mod_cast hk]
  unfold highTau dropSum at h
  apply h.not_ge
  apply div_nonpos_of_nonpos_of_nonneg _ hp.le
  apply sum_nonpos
  intro A hA
  apply le_of_not_gt
  intro ha
  obtain ⟨B,hB,hc,hsub⟩ := hs A ha
  exact hm ⟨B,hB,hc,(mem_filter.mp hA).2.trans hsub⟩

end

namespace High

/-! ### Conditioning on an intermediate level -/

private theorem avg_rank {M : Finset (Finset α)} {j : ℕ}
    (hm : ∀ B ∈ M, B.card = j) (w : ℕ → ℚ) (A : Finset α) :
    avgCost M (fun B => w B.card) A = shadowCount M A * (w j / A.card.choose j) := by
  unfold avgCost shadowCount
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun B hB => by simp only [hm B (mem_filter.mp hB).1]

private theorem avg_union {L R : Finset (Finset α)} (hd : Disjoint L R)
    (w : Finset α → ℚ) (A : Finset α) :
    avgCost (L ∪ R) w A = avgCost L w A + avgCost R w A := by
  unfold avgCost
  rw [filter_union, sum_union (disjoint_filter_filter hd)]

private theorem avg_add (M : Finset (Finset α)) (f g : Finset α → ℚ) (A : Finset α) :
    avgCost M (fun B => f B + g B) A = avgCost M f A + avgCost M g A := by
  simp only [avgCost, add_div, sum_add_distrib]

private theorem avg_sub (M : Finset (Finset α)) (f g : Finset α → ℚ) (A : Finset α) :
    avgCost M (fun B => f B - g B) A = avgCost M f A - avgCost M g A := by
  simp only [avgCost, sub_div, sum_sub_distrib]

private theorem avg_self {A U : Finset α} {j : ℕ} (hu : A ⊆ U) (ha : A.card = j)
    (w : Finset α → ℚ) : avgCost (U.powersetCard j) w A = w A := by
  unfold avgCost
  rw [below_eq hu, ← ha, powersetCard_self, sum_singleton, Nat.choose_self,
    Nat.cast_one, div_one]

private theorem avg_lower {A U : Finset α} {j : ℕ} (hu : A ⊆ U) (ha : j ≤ A.card)
    {w : Finset α → ℚ} {r : ℚ} (h : ∀ B ∈ U.powersetCard j, B ⊆ A → r ≤ w B) :
    r ≤ avgCost (U.powersetCard j) w A := by
  have hp := Nat.choose_pos ha
  unfold avgCost
  rw [below_eq hu]
  calc
    r = ∑ _B ∈ A.powersetCard j, r / A.card.choose j := by
      rw [sum_const, nsmul_eq_mul, card_powersetCard, mul_div_cancel₀ _ (by positivity)]
    _ ≤ _ := by
      apply sum_le_sum
      intro B hB
      obtain ⟨hb,he⟩ := mem_powersetCard.mp hB
      rw [he]
      exact div_le_div_of_nonneg_right (h B (mem_powersetCard.mpr ⟨hb.trans hu,he⟩) hb)
        (by positivity)

/-- A chain cost supported in ranks at most `j` is unchanged by first
averaging over the `j`-sets. -/
private theorem avg_tower {M : Finset (Finset α)} {j : ℕ}
    (hm : ∀ B ∈ M, B.card ≤ j) (w : Finset α → ℚ)
    {A U : Finset α} (hu : A ⊆ U) (ha : j ≤ A.card) :
    avgCost (U.powersetCard j) (avgCost M w) A = avgCost M w A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases ha.eq_or_lt with he|hl
    · exact avg_self hu he.symm _
    have h1 : A ∉ U.powersetCard j := fun h => hl.ne (mem_powersetCard.mp h).2.symm
    have h2 : A ∉ M := fun h => hl.not_ge (hm _ h)
    have hp : (0 : ℚ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
    apply mul_left_cancel₀ hp.ne'
    rw [← avg_step _ _ h1, ← avg_step _ _ h2]
    exact sum_congr rfl fun x hx =>
      ih _ (erase_ssubset hx) ((erase_subset x A).trans hu) (by rw [card_erase_of_mem hx]; omega)

/-! ### High hits and strict members -/

private theorem tail_price {d : ℕ} (hd : k+2 ≤ d) : price k 2 d = N k d := by
  simp [price, coeff, show ¬ d < k by omega, show d ≠ k by omega, show d ≠ k+1 by omega]

/-- The extra factor two on faces is affordable as soon as `4 ≤ k-1`. -/
private theorem strict_price (hk : 5 ≤ k) {d a : ℕ}
    (hd : d < a) (ha : k+3 ≤ a) (hu : a ≤ 2*k) :
    price k 2 d / a.choose d ≤ N k (k+2) / a := by
  have hp := N_pos (k := k) (j := k+2) (by omega)
  have hk' : (5:ℚ) ≤ k := by exact_mod_cast hk
  by_cases h : d = k+1
  · subst d
    apply charge_later (by omega) (by omega) (show k+2 < a by omega)
    · have h1 := N_pos (k := k) (j := k+1) (by omega)
      simp [price, coeff]
      positivity
    rw [price_face (by omega), show k+2+1-(k+1) = 2 by omega, div_mul_eq_mul_div,
      div_le_iff₀ (by linarith : 0 < (k:ℚ)-1), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    norm_num
    linarith
  rw [show price k 2 d = price k 1 d by simp [price, coeff, h]]
  exact late_charge (by omega) zero_le_one le_rfl hd (by omega) hu

private def front (k : ℕ) (F D : Finset (Finset α)) :=
  D ∪ level F (k+1)

private def tail (k : ℕ) (F : Finset (Finset α)) :=
  F.filter fun A => k+2 ≤ A.card

variable {F D : Finset (Finset α)}

private theorem front_card (hD : ∀ B ∈ D, B.card = k) {B : Finset α}
    (hB : B ∈ front k F D) : B.card ≤ k+1 := by
  rcases mem_union.mp hB with h|h
  · rw [hD B h]; omega
  · exact (mem_filter.mp h).2.le

private theorem disjoint_front_tail (hD : ∀ B ∈ D, B.card = k) :
    Disjoint (front k F D) (tail k F) := by
  apply disjoint_left.mpr
  intro B hB h
  have := front_card hD hB
  have : k+2 ≤ B.card := (mem_filter.mp h).2
  omega

variable [Fintype α]

private theorem hit_bound (hn : Fintype.card α = 2*k) (hk : 5 ≤ k)
    (ht : Temperate F) (hD : ∀ B ∈ D, B.card = k)
    (hf : ∀ A ∈ F, k+3 ≤ A.card → ∀ K ∈ D, K ⊆ A → K ∈ F)
    {A : Finset α} (ha : k+3 ≤ A.card) (hA : A ∈ front k F D ∪ tail k F) :
    avgCost (front k F D ∪ tail k F) (fun B => price k 2 B.card) A ≤
      N k (k+3) + N k (k+2) := by
  have hm : A ∈ F := by
    rcases mem_union.mp hA with h|h
    · have := front_card hD h
      omega
    · exact (mem_filter.mp h).1
  have hsub : ((front k F D ∪ tail k F).filter (· ⊆ A)) ⊆ F.filter (· ⊆ A) := by
    intro B hB
    obtain ⟨hb,hs⟩ := mem_filter.mp hB
    refine mem_filter.mpr ⟨?_,hs⟩
    rcases mem_union.mp hb with h|h
    · rcases mem_union.mp h with h|h
      · exact hf A hm ha B h hs
      · exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1
  have hu : A.card ≤ 2*k := (card_le_univ A).trans_eq hn
  have hp := N_pos (k := k) (j := k+2) (by omega)
  have ha' : 0 < A.card := by omega
  refine le_trans (avg_hit hA ((card_le_card hsub).trans (ht A hm))
    (show 0 ≤ N k (k+2)/A.card by positivity) ?_) ?_
  · intro B _ hB
    exact strict_price hk (card_lt_card hB) ha hu
  · rw [tail_price (by omega : k+2 ≤ A.card), mul_div_cancel₀ _ (by positivity : (A.card : ℚ) ≠ 0)]
    exact add_le_add_left (N_decr (by omega) ha hu) _

/-! ### The two alternatives at rank `k+3` -/

private def square (k : ℕ) (D : Finset (Finset α)) (T : Finset α) : ℚ :=
  (1 - rate k / 2 * shadowCount D T)^2

private def token (k : ℕ) (F D : Finset (Finset α)) (T : Finset α) : ℚ :=
  if T ∈ level F (k+2) then rate k * shadowCount D T else 0

private def credit (k : ℕ) (F D : Finset (Finset α)) (T : Finset α) : ℚ :=
  N k (k+2) * (square k D T + token k F D T)

private def gain (k : ℕ) (F D : Finset (Finset α)) (A : Finset α) : ℚ :=
  N k (k+3) - avgCost (level F (k+1)) (fun B => price k 2 B.card) A -
    avgCost (univ.powersetCard (k+2)) (fun T => N k (k+2) * token k F D T) A

private def pick (k : ℕ) (F D : Finset (Finset α)) (A : Finset α) : ℚ :=
  if 0 ≤ gain k F D A ∧ (∃ B ∈ F, k+3 ≤ B.card ∧ A ⊆ B) then 1 else 0

private def budget (k : ℕ) (F D : Finset (Finset α)) (A : Finset α) : ℚ :=
  avgCost (front k F D) (fun B => price k 2 B.card) A +
  avgCost (univ.powersetCard (k+2)) (credit k F D) A +
  pick k F D A * gain k F D A

/-- At each high hit we may spend the entire high-hit bound. Its face
charge cancels, and the middle charge plus the square is at least one. -/
private theorem budget_lower (hk : 5 ≤ k) (hD : ∀ B ∈ D, B.card = k)
    {A : Finset α} (ha : k+2 ≤ A.card)
    (hsup : ∃ B ∈ F, k+3 ≤ B.card ∧ A ⊆ B) :
    N k (k+3) + N k (k+2) ≤ budget k F D A := by
  have hp := N_pos (k := k) (j := k+2) (by omega)
  have hd : Disjoint D (level F (k+1)) := by
    refine disjoint_left.mpr fun B hB hb => ?_
    have := hD B hB
    have : B.card = k+1 := (mem_filter.mp hb).2
    omega
  have hs : N k (k+2) ≤
      avgCost D (fun B => price k 2 B.card) A +
      avgCost (univ.powersetCard (k+2)) (credit k F D) A -
      avgCost (univ.powersetCard (k+2)) (fun T => N k (k+2) * token k F D T) A := by
    rw [← avg_tower (fun B hB => (hD B hB).trans_le (by omega : k ≤ k+2)) _
      (subset_univ A) ha, ← avg_add, ← avg_sub]
    apply avg_lower (subset_univ _) ha
    intro T hT _
    have hcard := (mem_powersetCard.mp hT).2
    rw [avg_rank hD (price k 2), hcard, price_mid (by omega)]
    unfold credit square
    linarith only [mul_nonneg hp.le (sq_nonneg (rate k / 2 * shadowCount D T))]
  have hg : gain k F D A ≤ pick k F D A * gain k F D A := by
    by_cases h : 0 ≤ gain k F D A
    · simp [pick,h,hsup]
    · simp [pick,h,le_of_not_ge h]
  unfold budget front
  rw [avg_union hd]
  unfold gain at hg ⊢
  linarith only [hs,hg]

/-- If a `(k+3)`-set itself is not a hit, only its selected `(k+2)`-subsets
contribute to the tail. Each gets the square plus its token. -/
private theorem miss_bound (hk : 5 ≤ k) (hD : ∀ B ∈ D, B.card = k)
    {A : Finset α} (ha : A.card = k+3) (hm : A ∉ front k F D ∪ tail k F) :
    avgCost (front k F D ∪ tail k F) (fun B => price k 2 B.card) A ≤ budget k F D A := by
  have hp := N_pos (k := k) (j := k+2) (by omega)
  have ht : ∀ B ∈ (tail k F).filter (· ⊆ A), B ∈ level F (k+2) := by
    intro B hB
    obtain ⟨hb,hs⟩ := mem_filter.mp hB
    have hc := card_lt_card (lt_of_le_of_ne hs (by
      rintro rfl
      exact hm (mem_union.mpr (Or.inr hb))))
    obtain ⟨hf,hr⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hf,by omega⟩
  have hs : ((tail k F).filter (· ⊆ A)) ⊆
      ((univ.powersetCard (k+2)).filter (· ⊆ A)) := by
    intro B hB
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ B,(mem_filter.mp (ht B hB)).2⟩,
      (mem_filter.mp hB).2⟩
  unfold budget
  rw [avg_union (disjoint_front_tail hD)]
  apply le_trans _ (le_add_of_nonneg_right (show 0 ≤ pick k F D A * gain k F D A by
    unfold pick
    split
    · rename_i h
      rw [one_mul]
      exact h.1
    · rw [zero_mul]))
  apply add_le_add_right
  unfold avgCost
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hs ?_)
  · intro T hT
    have h := ht T hT
    have hc : T.card = k+2 := (mem_filter.mp h).2
    apply div_le_div_of_nonneg_right _ (by positivity)
    change price k 2 T.card ≤ credit k F D T
    rw [tail_price hc.ge, hc, credit, token, ite_eq_left h]
    apply le_mul_of_one_le_right hp.le
    unfold square
    linarith only [sq_nonneg (rate k / 2 * shadowCount D T)]
  · intro T _ _
    have hr : 0 ≤ rate k := by unfold rate; positivity
    unfold credit square token shadowCount
    split <;> positivity

private theorem weighted (hn : Fintype.card α = 2*k) (hk : 5 ≤ k)
    (ht : Temperate F) (hD : ∀ B ∈ D, B.card = k)
    (hf : ∀ A ∈ F, k+3 ≤ A.card → ∀ K ∈ D, K ⊆ A → K ∈ F) :
    ((tail k F).card : ℚ) ≤
      (∑ T ∈ univ.powersetCard (k+2), (square k D T + token k F D T)) +
      avgCost (univ.powersetCard (k+3)) (fun A => pick k F D A * gain k F D A) univ := by
  have hu : (univ : Finset α).card = 2*k := card_univ.trans hn
  have hq : k+3 ≤ (univ : Finset α).card := by omega
  have hhit : ∀ A ∈ front k F D ∪ tail k F, k+3 ≤ A.card →
      avgCost (front k F D ∪ tail k F) (fun B => price k 2 B.card) A ≤
      avgCost (univ.powersetCard (k+3)) (budget k F D) A := by
    intro A hA ha
    refine le_trans (hit_bound hn hk ht hD hf ha hA) (avg_lower (subset_univ A) ha ?_)
    intro B hB hb
    have hc := (mem_powersetCard.mp hB).2
    refine budget_lower hk hD (by omega) ?_
    have hF : A ∈ F := by
      rcases mem_union.mp hA with h|h
      · have := front_card hD h
        omega
      · exact (mem_filter.mp h).1
    exact ⟨A,hF,ha,hb⟩
  have he : avgCost (front k F D ∪ tail k F) (fun B => price k 2 B.card) univ ≤
      avgCost (univ.powersetCard (k+3)) (budget k F D) univ := by
    rw [← zero_add (avgCost _ (budget _ _ _) _)]
    apply avg_bound _ _ _ _ _ (k+3) _ _ _ (fun B hB => (mem_powersetCard.mp hB).2.le) hq
    · intro A hU ha
      rw [zero_add]
      by_cases h : A ∈ front k F D ∪ tail k F
      · exact hhit A h ha.ge
      · rw [avg_self hU ha]
        exact miss_bound hk hD ha h
    · intro A _ ha h
      rw [zero_add]
      exact hhit A h ha.le
  have htail : avgCost (tail k F) (fun B => price k 2 B.card) univ =
      ((tail k F).card : ℚ) := by
    unfold avgCost
    rw [filter_true_of_mem (fun B _ => subset_univ B), hu]
    calc
      _ = ∑ _B ∈ tail k F, (1:ℚ) := by
        apply sum_congr rfl
        intro B hB
        have h := N_pos (k := k) (j := B.card) ((card_le_univ B).trans_eq hn)
        dsimp only
        rw [tail_price (show k+2 ≤ B.card from (mem_filter.mp hB).2)]
        exact div_self h.ne'
      _ = _ := by simp
  have hc : avgCost (univ.powersetCard (k+2)) (credit k F D) univ =
      ∑ T ∈ univ.powersetCard (k+2), (square k D T + token k F D T) := by
    unfold avgCost
    rw [filter_true_of_mem (fun B _ => subset_univ B), hu]
    apply sum_congr rfl
    intro T hT
    have hp := N_pos (k := k) (j := k+2) (by omega)
    rw [credit, (mem_powersetCard.mp hT).2]
    exact mul_div_cancel_left₀ _ hp.ne'
  unfold budget at he
  rw [avg_union (disjoint_front_tail hD), htail, avg_add, avg_add,
    avg_tower (fun B hB => (front_card hD hB).trans (by omega : k+1 ≤ k+3)) _
      (Subset.refl _) hq,
    avg_tower (fun B hB => (mem_powersetCard.mp hB).2.trans_le (by omega : k+2 ≤ k+3)) _
      (Subset.refl _) hq, hc] at he
  linarith only [he]

/-! ### Reindex the gain by the lower set of each incidence -/

private theorem token_average (hk : 5 ≤ k) {A : Finset α} (ha : A.card = k+3) :
    avgCost (univ.powersetCard (k+2)) (fun T => N k (k+2) * token k F D T) A =
      N k (k+3) * (liftSum univ (k+2) (token k F D) A / ((k:ℚ)-2)) := by
  have hp : (0 : ℚ) < k-2 := by linarith [show (5:ℚ) ≤ k by exact_mod_cast hk]
  have hs := N_step (k := k) (j := k+2) (by omega)
  push_cast at hs
  unfold avgCost liftSum
  rw [div_eq_mul_inv _ ((k:ℚ)-2), sum_mul, mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [ha, (mem_powersetCard.mp (mem_filter.mp hT).1).2, Nat.choose_succ_self_right]
  push_cast
  field_simp
  linear_combination -token k F D T * hs

private theorem gain_total (hn : Fintype.card α = 2*k) (hk : 5 ≤ k) (g : Finset α → ℚ) :
    avgCost (univ.powersetCard (k+3)) (fun A => g A * gain k F D A) univ =
      N k (k+3) / N k (k+1) * highU k g - 2 * highW k F g -
      ∑ T ∈ univ.powersetCard (k+2), token k F D T * highTau k g T := by
  have hp := N_pos (k := k) (j := k+3) (by omega)
  have hn' := N_pos (k := k) (j := k+1) (by omega)
  have hu : N k (k+3) / N k (k+1) * highU k g = ∑ A ∈ univ.powersetCard (k+3), g A := by
    unfold highU
    field_simp
  have he : (∑ T ∈ univ.powersetCard (k+2), token k F D T * highTau k g T) =
      (∑ A ∈ univ.powersetCard (k+3), liftSum univ (k+2) (token k F D) A * g A) *
        ((k:ℚ)-2)⁻¹ := by
    rw [lift_adj univ (k+2), sum_mul]
    exact sum_congr rfl fun T _ => by rw [highTau, div_eq_mul_inv, mul_assoc]
  have hc : ∀ X ∈ level F (k+1), X.card = k+1 := fun X hX => (mem_filter.mp hX).2
  have hw : price k 2 (k+1) = N k (k+1) * 2 := by simp [price, coeff]
  rw [hu, he, highW, mul_sum (univ.powersetCard (k+3)) _ (N k (k+1) / N k (k+3)),
    mul_sum, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
  unfold avgCost
  rw [filter_true_of_mem (fun B _ => subset_univ B), card_univ, hn]
  apply sum_congr rfl
  intro A hA
  have ha := (mem_powersetCard.mp hA).2
  dsimp only
  rw [gain, avg_rank hc (price k 2), token_average hk ha, ha, hw,
    Nat.choose_symm_of_eq_add (show k+3 = (k+1)+2 by omega)]
  change g A * _ / N k (k+3) = _
  field_simp <;> ring

end High

open High in
/-- Upper-tail inequality (C). The middle family need not be the actual
middle layer; only its subsets of high members have to belong to `F`.
The witness is supported under members of rank at least `k+3`. It need
not equal a conditional probability of hitting `F`. -/
theorem high_layer [Fintype α] (hn : Fintype.card α = 2*k) (hk : 5 ≤ k)
    {F D : Finset (Finset α)} (ht : Temperate F)
    (hd : D ⊆ univ.powersetCard k)
    (hf : ∀ A ∈ F, k+3 ≤ A.card → ∀ K ∈ D, K ⊆ A → K ∈ F) :
    ∃ g : Finset α → ℚ,
      (∀ A ∈ univ.powersetCard (k+3), 0 ≤ g A ∧ g A ≤ 1) ∧
      (∀ A, 0 < g A → ∃ B ∈ F, k+3 ≤ B.card ∧ A ⊆ B) ∧
      ((F.filter fun A => k+2 ≤ A.card).card : ℚ) -
          (∑ T ∈ univ.powersetCard (k+2), (1 - rate k / 2 * shadowCount D T)^2) ≤
        N k (k+3) / N k (k+1) * highU k g - 2 * highW k F g +
          ∑ T ∈ level F (k+2), (1 - highTau k g T) * (rate k * shadowCount D T) := by
  let g := fun A => pick k F D A
  refine ⟨g, ?_, ?_, ?_⟩
  · intro A _
    unfold g pick
    split <;> norm_num
  · intro A h
    unfold g pick at h
    split at h
    · rename_i hs
      exact hs.2
    · exact False.elim (lt_irrefl _ h)
  have he := weighted hn hk ht (fun B hB => (mem_powersetCard.mp (hd hB)).2) hf
  have hg := gain_total (F := F) (D := D) hn hk g
  have hs : (∑ T ∈ univ.powersetCard (k+2), token k F D T) -
      (∑ T ∈ univ.powersetCard (k+2), token k F D T * highTau k g T) =
      ∑ T ∈ level F (k+2), (1 - highTau k g T) * (rate k * shadowCount D T) := by
    have hl : level F (k+2) ⊆ univ.powersetCard (k+2) :=
      level_sub (fun B _ => subset_univ B) _
    rw [← sum_sub_distrib, ← inter_eq_right.mpr hl, ← sum_ite_mem]
    apply sum_congr rfl
    intro T _
    unfold token
    split <;> ring
  rw [sum_add_distrib] at he
  unfold square tail at he
  rw [← hs]
  linarith only [he,hg]

end PetrTemperateIntersecting
