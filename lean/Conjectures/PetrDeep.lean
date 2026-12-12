import Conjectures.PetrTemperateIntersecting

/-!
Interval filling, virtual layers, and the deep-rank inequality in the
unrestricted Petr–Turek problem. All chain averages are finite rational sums.
-/

namespace PetrTemperateIntersecting

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {F : Finset (Finset α)} {A B C : Finset α} {k : ℕ}

/-! ### Filling intervals by maximizing total rank at fixed cardinality -/

def Filled (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ C ∈ F, ∀ B, C ⊆ B → B ⊆ A → B ∈ F

omit [Fintype α] in
/-- Moving a member up cannot increase the number of members below any set. -/
private theorem bubble_count (hC : C ∈ F) (hCB : C ⊆ B) (X : Finset α) :
    ((insert B (F.erase C)).filter (· ⊆ X)).card ≤ (F.filter (· ⊆ X)).card := by
  by_cases h : B ⊆ X
  · have hc : C ∈ F.filter (· ⊆ X) := mem_filter.mpr ⟨hC,hCB.trans h⟩
    rw [filter_insert, ite_eq_left h, filter_erase]
    exact (card_insert_le _ _).trans_eq (card_erase_add_one hc)
  · rw [filter_insert, ite_eq_right h, filter_erase]
    exact card_le_card (erase_subset _ _)

omit [Fintype α] in
private theorem bubble_intersect (hi : Intersecting F) (hC : C ∈ F) (hCB : C ⊆ B) :
    Intersecting (insert B (F.erase C)) := by
  have hs : ∀ X ∈ insert B (F.erase C), ∃ D ∈ F, D ⊆ X := by
    intro X hX
    rcases mem_insert.mp hX with rfl | h
    · exact ⟨C,hC,hCB⟩
    · exact ⟨X,(mem_erase.mp h).2,Subset.refl _⟩
  intro X hx Y hy hd
  obtain ⟨D,hD,hx'⟩ := hs X hx
  obtain ⟨E,hE,hy'⟩ := hs Y hy
  exact hi D hD E hE (hd.mono hx' hy')

omit [Fintype α] in
private theorem bubble_temperate (ht : Temperate F) (hA : A ∈ F) (hC : C ∈ F)
    (hCB : C ⊆ B) (hBA : B ⊆ A) (he : B.card + 1 = A.card) :
    Temperate (insert B (F.erase C)) := by
  intro X hx
  refine (bubble_count hC hCB X).trans ?_
  rcases mem_insert.mp hx with rfl | h
  · have hs : insert A (F.filter (· ⊆ X)) ⊆ F.filter (· ⊆ A) := by
      intro D hD
      rcases mem_insert.mp hD with rfl | h
      · exact mem_filter.mpr ⟨hA,Subset.refl _⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans hBA⟩
    have hh := (card_le_card hs).trans (ht A hA)
    have hne : A ∉ F.filter (· ⊆ X) := fun h => by
      have := card_le_card (mem_filter.mp h).2
      omega
    rw [card_insert_of_notMem hne] at hh
    omega
  · exact ht X (mem_erase.mp h).2

/-- The reduction does not change size or impose any support restrictions. -/
theorem exists_filled (hi : Intersecting F) (ht : Temperate F) :
    ∃ G : Finset (Finset α), G.card = F.card ∧ Intersecting G ∧ Temperate G ∧ Filled G := by
  classical
  let S := univ.filter fun G : Finset (Finset α) =>
    G.card = F.card ∧ Intersecting G ∧ Temperate G
  have hf : F ∈ S := mem_filter.mpr ⟨mem_univ _,rfl,hi,ht⟩
  obtain ⟨G,hG,hmax⟩ := exists_max_image S (fun G => ∑ X ∈ G, X.card) ⟨F,hf⟩
  obtain ⟨he,hgi,hgt⟩ := (mem_filter.mp hG).2
  refine ⟨G,he,hgi,hgt,?_⟩
  have step : ∀ A ∈ G, ∀ C ∈ G, ∀ B, C ⊆ B → B ⊆ A → B.card + 1 = A.card → B ∈ G := by
    intro A hA C hC B hCB hBA hb
    by_contra hn
    have hlt := card_lt_card (lt_of_le_of_ne hCB (show C ≠ B by rintro rfl; contradiction))
    have hm : B ∉ G.erase C := fun h => hn (mem_erase.mp h).2
    have hx : insert B (G.erase C) ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _,?_,bubble_intersect hgi hC hCB,
        bubble_temperate hgt hA hC hCB hBA hb⟩
      rw [card_insert_of_notMem hm,card_erase_add_one hC,he]
    have hle := hmax _ hx
    rw [sum_insert hm, ← sum_erase_add G (fun X => X.card) hC] at hle
    omega
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro hA C hC B hCB hBA
    by_cases h : B = A
    · exact h ▸ hA
    have hlt := card_lt_card (lt_of_le_of_ne hBA h)
    obtain ⟨Z,hBZ,hZA,hz⟩ := exists_subsuperset_card_eq hBA
      (show B.card ≤ A.card - 1 by omega) (by omega)
    have hne : Z ≠ A := by rintro rfl; omega
    exact ih Z (lt_of_le_of_ne hZA hne)
      (step A hA C hC Z (hCB.trans hBZ) hZA (by omega)) C hC B hCB hBZ

/-! ### Virtual layers -/

def ContainsMember (F : Finset (Finset α)) (A : Finset α) : Prop :=
  ∃ D ∈ F, D ⊆ A

instance (F : Finset (Finset α)) (A : Finset α) : Decidable (ContainsMember F A) := by
  unfold ContainsMember
  infer_instance

def virtualLayer (F : Finset (Finset α)) (j : ℕ) :=
  (univ.powersetCard j).filter (ContainsMember F)

theorem mem_virtualLayer : A ∈ virtualLayer F k ↔ A.card = k ∧ ContainsMember F A := by
  simp [virtualLayer,mem_powersetCard]

theorem level_subset_virtual (F : Finset (Finset α)) (k : ℕ) :
    level F k ⊆ virtualLayer F k := by
  intro X h
  obtain ⟨hm,hc⟩ := mem_filter.mp h
  exact mem_virtualLayer.mpr ⟨hc,X,hm,Subset.refl _⟩

theorem virtual_intersecting (hi : Intersecting F) (k : ℕ) :
    Intersecting (virtualLayer F k) := by
  intro X hx Y hy hd
  obtain ⟨D,hD,hs⟩ := (mem_virtualLayer.mp hx).2
  obtain ⟨E,hE,hr⟩ := (mem_virtualLayer.mp hy).2
  exact hi D hD E hE (hd.mono hs hr)

theorem virtual_cap (hi : Intersecting F) (hn : Fintype.card α = 2*k) :
    2 * (virtualLayer F k).card ≤ (2*k).choose k := by
  have h := middle_cap (virtual_intersecting hi k) hn
  unfold level at h
  rwa [filter_true_of_mem (fun _ hx => (mem_virtualLayer.mp hx).1)] at h

theorem Filled.virtual_filter (hf : Filled F) (hA : A ∈ F) (j : ℕ) :
    (virtualLayer F j).filter (· ⊆ A) = (level F j).filter (· ⊆ A) := by
  ext X
  simp only [mem_filter,mem_virtualLayer,level]
  constructor
  · rintro ⟨⟨hc,D,hD,hs⟩,hr⟩
    exact ⟨⟨hf A hA D hD X hs hr,hc⟩,hr⟩
  · rintro ⟨⟨hX,hc⟩,hr⟩
    exact ⟨⟨hc,X,hX,Subset.refl _⟩,hr⟩

theorem Filled.virtual_shadow (hf : Filled F) (hA : A ∈ F) (j : ℕ) :
    shadowCount (virtualLayer F j) A = shadowCount (level F j) A := by
  rw [shadowCount, hf.virtual_filter hA, shadowCount]

def freeFaces (F : Finset (Finset α)) (k : ℕ) :=
  (univ.powersetCard (k+1)).filter fun Y => Y ∉ F ∧ Yᶜ ∉ F

def freeHit (F : Finset (Finset α)) (k : ℕ) :=
  (freeFaces F k).filter (ContainsMember F)

theorem mem_freeFaces : A ∈ freeFaces F k ↔ A.card = k+1 ∧ A ∉ F ∧ Aᶜ ∉ F := by
  simp [freeFaces,mem_powersetCard]

theorem mem_freeHit : A ∈ freeHit F k ↔
    A.card = k+1 ∧ A ∉ F ∧ Aᶜ ∉ F ∧ ContainsMember F A := by
  simp only [freeHit,mem_filter,mem_freeFaces,and_assoc]

theorem ContainsMember.compl_notMem (h : ContainsMember F A) (hi : Intersecting F) :
    Aᶜ ∉ F := by
  obtain ⟨C,hC,hs⟩ := h
  exact fun hc => hi C hC _ hc (Disjoint.mono_left hs disjoint_compl_right)

/-- Missing sets at a given level which contain a member. -/
def virtualGap (F : Finset (Finset α)) (j : ℕ) := virtualLayer F j \ level F j

theorem mem_virtualGap : A ∈ virtualGap F k ↔
    A.card = k ∧ A ∉ F ∧ ContainsMember F A := by
  simp only [virtualGap,mem_sdiff,mem_virtualLayer,level,mem_filter]
  tauto

/-- Relaxed charge on free faces: no condition on the intervening middle set. -/
def deepL (F : Finset (Finset α)) (k : ℕ) : ℚ :=
  (∑ Y ∈ freeFaces F k, shadowCount (virtualGap F (k-1)) Y) / (k+1).choose 2

def deepL₂ (F : Finset (Finset α)) (k : ℕ) : ℚ :=
  ∑ Y ∈ level F (k+1) with 2 ≤ shadowCount (level F (k-1)) Y,
    shadowCount (level F (k-1)) Y

/-! ### Averaging through an intermediate rank -/

omit [Fintype α] in
/-- Condition a chain below U on its j-set and average the resulting costs. -/
theorem sum_avg_at (G : Finset (Finset α)) (w : Finset α → ℚ) (U : Finset α)
    {j : ℕ} (hj : j ≤ U.card) (hg : ∀ D ∈ G, D.card ≤ j) :
    ∑ Y ∈ U.powersetCard j, avgCost G w Y =
      (U.card.choose j : ℚ) * avgCost G w U := by
  simp only [avgCost, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro D hD
  by_cases hd : D ⊆ U
  · rw [ite_eq_left hd, ← sum_filter]
    have h := hg D hD
    calc
      _ = ∑ _Y ∈ U.powersetCard j with D ⊆ _Y, w D / j.choose D.card := by
        refine sum_congr rfl ?_
        intro Y hY
        rw [(mem_powersetCard.mp (mem_filter.mp hY).1).2]
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,above_count hd h]
        have h1 := Nat.choose_pos h
        have h2 := Nat.choose_pos (h.trans hj)
        have he : (U.card.choose j : ℚ) * j.choose D.card =
            (U.card.choose D.card : ℚ) * (U.card - D.card).choose (j-D.card) := by
          exact_mod_cast Nat.choose_mul h
        field_simp
        linear_combination -w D * he
  · rw [ite_eq_right hd,mul_zero]
    apply sum_eq_zero
    intro Y hY
    exact ite_eq_right fun h => hd (h.trans (mem_powersetCard.mp hY).1)

omit [Fintype α] in
private theorem avg_layer (G : Finset (Finset α)) (c : ℚ) (A : Finset α)
    {j : ℕ} (h : ∀ D ∈ G, D.card = j) :
    avgCost G (fun _ => c) A = shadowCount G A * (c / A.card.choose j) := by
  unfold avgCost shadowCount
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro D hD
  rw [h _ (mem_filter.mp hD).1]

private theorem avg_gap_self (F : Finset (Finset α)) (c : ℚ) (ha : A.card = k) :
    avgCost (virtualGap F k) (fun _ => c) A =
      if A ∈ virtualGap F k then c else 0 := by
  have he : (virtualGap F k).filter (· ⊆ A) = {A} ∩ virtualGap F k := by
    ext D
    simp only [mem_filter,mem_inter,mem_singleton]
    exact ⟨fun h => ⟨eq_of_subset_of_card_le h.2 (by
      rw [ha,(mem_virtualGap.mp h.1).1]),h.1⟩,
      by rintro ⟨rfl,h⟩; exact ⟨h,Subset.refl _⟩⟩
  unfold avgCost
  rw [he]
  by_cases h : A ∈ virtualGap F k <;> simp [h]

private theorem gap_rank (F : Finset (Finset α)) (k : ℕ) :
    ∀ D ∈ virtualGap F k, D.card = k := fun _ h => (mem_virtualGap.mp h).1

omit [Fintype α] in
private theorem avgCost_zero_of_not_contains (h : ¬ContainsMember F A)
    (j : ℕ) (w : Finset α → ℚ) : avgCost (low F j) w A = 0 := by
  apply sum_eq_zero
  intro D hd
  exact False.elim (h ⟨D,(mem_filter.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩)

/-! ### Numerical estimates for the deep costs -/

/-- Below a fixed set of size a, the expected cost of an individual
member of rank d is increasing with d. -/
theorem charge_mono {n a d j : ℕ} (hd : d ≤ j) (hj : j ≤ a) (ha : a ≤ n) :
    (n.choose d : ℚ) / a.choose d ≤ (n.choose j : ℚ) / a.choose j := by
  have hp := Nat.choose_pos (hd.trans hj)
  have hq := Nat.choose_pos hj
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  suffices n.choose d * a.choose j ≤ n.choose j * a.choose d by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (Nat.choose_pos hd)
  rw [mul_assoc, Nat.choose_mul hd,mul_comm (n.choose j),mul_assoc,Nat.choose_mul hd]
  rw [← mul_assoc,← mul_assoc,mul_comm (a.choose d)]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le_sub_right ha d))

private theorem small_N {j : ℕ} (hj : j ≤ k-2) (hk : 100 ≤ k) :
    N k j ≤ N k (k+2) := by
  have he : N k j = N k (2*k-j) := by
    unfold N
    rw [Nat.choose_symm (show j ≤ 2*k by omega)]
  rw [he]
  exact N_decr (by omega) (by omega) (by omega)

theorem deep_coeff_nonneg (hk : 100 ≤ k) : 0 ≤ 2 * N k (k+2) - N k k := by
  have h : (100 : ℚ) ≤ k := by exact_mod_cast hk
  have h0 := N_pos (k := k) (j := k+2) (by omega)
  have h1 := N_pos (k := k) (j := k+1) (by omega)
  have he := N_step (k := k) (j := k+1) (by omega)
  push_cast at he
  have h2 : 4 * N k (k+1) ≤ 5 * N k (k+2) := by
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < k-1 by linarith)
    linarith only [he,mul_nonneg h0.le (show (0:ℚ) ≤ k-13 by linarith)]
  have he' := N_step (k := k) (j := k) (by omega)
  have h3 : 4 * N k k ≤ 5 * N k (k+1) := by
    apply le_of_mul_le_mul_right _ (show (0:ℚ) < k by positivity)
    linarith only [he',mul_nonneg h1.le (show (0:ℚ) ≤ k-4 by linarith)]
  linarith only [h0,h2,h3]

private theorem middle_price (hk : 100 ≤ k) :
    (k : ℚ) * (N k (k+2) / k.choose 2) ≤ 21 / 10 * N k (k+1) / k := by
  have hp := Nat.choose_pos (show 2 ≤ k by omega)
  have hk' : (100:ℚ) ≤ k := by exact_mod_cast hk
  have h := Nat.choose_succ_right_eq k 1
  rw [Nat.choose_one_right] at h
  have he : (k.choose 2 : ℚ) * 2 = (k:ℚ) * (k-1) := by
    have he' : (k.choose 2 : ℚ) * 2 = (k:ℚ) * ↑(k-1) := by exact_mod_cast h
    rwa [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] at he'
  have hq := N_pos (k := k) (j := k+1) (by omega)
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (N_decr (k := k) (by omega) (show k+1 ≤ k+2 by omega) (by omega))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg k)).trans ?_
  have hnum : (10:ℚ) * k * k ≤ 21 * k.choose 2 := by
    linarith only [he,mul_nonneg (Nat.cast_nonneg (α := ℚ) k)
      (show (0:ℚ) ≤ k-21 by linarith)]
  field_simp
  linarith only [hnum,mul_le_mul_of_nonneg_right hnum hq.le]

private theorem face_price (hk : 100 ≤ k) :
    ((k:ℚ)+1) * (N k (k+2) / (k+1).choose 3) ≤ 4 * N k (k+1) / (k+1).choose 2 := by
  have hp := Nat.choose_pos (show 2 ≤ k+1 by omega)
  have hq := Nat.choose_pos (show 3 ≤ k+1 by omega)
  have hk' : (100:ℚ) ≤ k := by exact_mod_cast hk
  have h := Nat.choose_succ_right_eq (k+1) 2
  rw [show k+1-2 = k-1 by omega] at h
  have he : ((k+1).choose 3 : ℚ) * 3 = ((k+1).choose 2 : ℚ) * ↑(k-1) := by
    exact_mod_cast h
  rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] at he
  have hnum : ((k:ℚ)+1) * (k+1).choose 2 ≤ 4 * (k+1).choose 3 := by
    linarith only [he,mul_nonneg (Nat.cast_nonneg (α := ℚ) ((k+1).choose 2))
      (show (0:ℚ) ≤ k-7 by linarith)]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hn := N_pos (k := k) (j := k+1) (by omega)
  have hh := N_decr (k := k) (by omega) (show k+1 ≤ k+2 by omega) (by omega)
  linarith only [mul_le_mul_of_nonneg_right hnum hn.le,mul_le_mul_of_nonneg_left hh
    (show (0:ℚ) ≤ ((k:ℚ)+1) * (k+1).choose 2 by positivity)]

/-! ### Conditional bounds at ranks up through k -/

private def deepAvg (F : Finset (Finset α)) (k : ℕ) (A : Finset α) :=
  avgCost (low F (k-1)) (fun D => N k D.card) A

omit [Fintype α] [DecidableEq α] in
private theorem deep_rank (F : Finset (Finset α)) (k : ℕ) :
    ∀ D ∈ low F (k-1), D.card ≤ k-2 := by
  intro D hD
  have hd : D.card < k-1 := (mem_filter.mp hD).2
  omega

omit [Fintype α] in
/-- At a selected set above the deep ranks, use its slots only for strict members. -/
private theorem deep_slots (ht : Temperate F) (hA : A ∈ F) (hc : k-1 ≤ A.card)
    (r : ℚ) (hr : 0 ≤ r)
    (price_le : ∀ D ∈ low F (k-1), D ⊆ A → N k D.card / A.card.choose D.card ≤ r) :
    deepAvg F k A ≤ A.card * r := by
  let T := (low F (k-1)).filter (· ⊆ A)
  have he : A ∉ T := fun h => not_lt.mpr hc (mem_filter.mp (mem_filter.mp h).1).2
  have hs : insert A T ⊆ F.filter (· ⊆ A) := by
    intro D hD
    rcases mem_insert.mp hD with rfl | h
    · exact mem_filter.mpr ⟨hA,Subset.refl _⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have hb := (card_le_card hs).trans (ht A hA)
  rw [card_insert_of_notMem he] at hb
  have hb' : T.card ≤ A.card := by omega
  unfold deepAvg avgCost
  refine le_trans (sum_le_card_nsmul _ _ r ?_) ?_
  · intro D hD
    exact price_le D (mem_filter.mp hD).1 (mem_filter.mp hD).2
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb') hr

omit [Fintype α] in
private theorem deep_below_low (hk : 100 ≤ k) (ht : Temperate F)
    (ha : A.card = k-1) (hA : A ∈ F) :
    deepAvg F k A ≤ N k (k+2) := by
  have h := N_pos (k := k) (j := k+2) (by omega)
  have hp : (0:ℚ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  refine (deep_slots ht hA ha.ge (N k (k+2) / A.card) (by positivity) ?_).trans_eq
    (mul_div_cancel₀ _ hp.ne')
  intro D hd _
  have hx := deep_rank F k D hd
  refine (last_charge (show A.card ≤ 2*k by omega)
    (show D.card < A.card by omega)).trans ?_
  exact div_le_div_of_nonneg_right (small_N (by omega) hk) hp.le

omit [Fintype α] in
/-- Below an arbitrary (k-1)-set, condition on the highest deep member. -/
private theorem deep_two (hk : 100 ≤ k) (ht : Temperate F) (hi : Intersecting F) :
    deepAvg F k A ≤ 2 * N k (k+2) := by
  have hn := N_pos (k := k) (j := k+2) (by omega)
  have nz : ∀ D ∈ F, 0 < D.card := by
    intro D hD
    by_contra! h
    have hz : D = ∅ := card_eq_zero.mp (by omega)
    exact hi D hD D hD (by simp [hz])
  have he : ∀ X : Finset α, avgCost ∅ (fun _ => 0) X = 0 := by
    intro X
    simp [avgCost]
  unfold deepAvg
  rw [← add_zero (2 * _), ← he A]
  apply avg_bound _ _ _ _ _ 0 _ _ _ (by simp) (Nat.zero_le _)
  · intro X _ hx
    have hh : ¬ ContainsMember F X := by
      rintro ⟨D,hD,hs⟩
      have := (nz D hD).trans_le (card_le_card hs)
      omega
    rw [avgCost_zero_of_not_contains hh,he]
    positivity
  · intro X _ hp hX
    have hx := deep_rank F k X hX
    have h : ((low F (k-1)).filter (· ⊆ X)).card ≤ 1 + X.card := by
      apply le_trans _ (ht X (mem_filter.mp hX).1)
      apply card_le_card
      exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    have hp' : (0:ℚ) < X.card := by exact_mod_cast hp
    refine le_trans (avg_hit hX h (show 0 ≤ N k (k+2) / X.card by positivity) ?_) ?_
    · intro D _ hd
      refine (last_charge (show X.card ≤ 2*k by omega) (card_lt_card hd)).trans ?_
      exact div_le_div_of_nonneg_right (small_N (by omega) hk) hp'.le
    · rw [he,mul_div_cancel₀ _ hp'.ne']
      linarith only [small_N hx hk]

private theorem avg_gap_nonneg (F : Finset (Finset α)) (j : ℕ) (A : Finset α)
    {c : ℚ} (hc : 0 ≤ c) :
    0 ≤ avgCost (virtualGap F j) (fun _ => c) A := by
  apply sum_nonneg
  intro D _
  exact div_nonneg hc (Nat.cast_nonneg _)

/-- If a missing middle set contains a member, pay N at that set.
Only its predecessors which are also gaps can incur any excess. -/
private theorem deep_at_gap (hk : 100 ≤ k) (ht : Temperate F) (hi : Intersecting F)
    (ha : A.card = k) :
    deepAvg F k A ≤ N k k +
      avgCost (virtualGap F (k-1)) (fun _ => 2 * N k (k+2) - N k k) A := by
  unfold deepAvg
  apply avg_bound _ _ _ _ _ (k-1) _ _ _ (fun D h => (gap_rank _ _ D h).le) (by omega)
  · intro X _ hx
    rw [avg_gap_self F _ hx]
    by_cases h : X ∈ virtualGap F (k-1)
    · rw [ite_eq_left h]
      refine (deep_two (A := X) hk ht hi).trans_eq ?_
      ring
    rw [ite_eq_right h,add_zero]
    by_cases hf : X ∈ F
    · exact (deep_below_low hk ht hx hf).trans (N_decr (by omega) (by omega) (by omega))
    · have he : ¬ ContainsMember F X := fun hh => h (mem_virtualGap.mpr ⟨hx,hf,hh⟩)
      rw [avgCost_zero_of_not_contains he]
      exact (N_pos (by omega)).le
  · intro X _ hx hX
    exact False.elim (not_lt.mpr hx.le (mem_filter.mp hX).2)

private theorem deep_middle (hk : 100 ≤ k) (ht : Temperate F) (hi : Intersecting F)
    (ha : A.card = k) :
    deepAvg F k A ≤ 21 / 10 * N k (k+1) / k +
      avgCost (virtualGap F k) (fun _ => N k k) A +
      avgCost (virtualGap F (k-1)) (fun _ => 2 * N k (k+2) - N k k) A := by
  have h0 := N_pos (k := k) (j := k+1) (by omega)
  have hc : 0 ≤ 21 / 10 * N k (k+1) / k := by positivity
  have h1 := avg_gap_nonneg F k A (N_pos (k := k) (j := k) (by omega)).le
  have h2 := avg_gap_nonneg F (k-1) A (deep_coeff_nonneg hk)
  by_cases hm : ContainsMember F A
  · by_cases hf : A ∈ F
    · have hn := N_pos (k := k) (j := k+2) (by omega)
      refine le_trans (deep_slots ht hf (by omega) (N k (k+2) / k.choose 2) (by positivity) ?_) ?_
      · intro D hd _
        rw [ha]
        refine (charge_mono (deep_rank F k D hd) (show k-2 ≤ k by omega)
          (show k ≤ 2*k by omega)).trans ?_
        rw [Nat.choose_symm (show 2 ≤ k by omega)]
        exact div_le_div_of_nonneg_right (small_N (by omega) hk) (Nat.cast_nonneg _)
      · rw [ha]
        exact (middle_price hk).trans ((le_add_of_nonneg_right h1).trans
          (le_add_of_nonneg_right h2))
    · rw [avg_gap_self F _ ha, ite_eq_left (mem_virtualGap.mpr ⟨ha,hf,hm⟩)]
      exact (deep_at_gap hk ht hi ha).trans
        (add_le_add_left (le_add_of_nonneg_left hc) _)
  · unfold deepAvg
    rw [avgCost_zero_of_not_contains hm]
    exact add_nonneg (add_nonneg hc h1) h2

/-- Cost conditional on a free face containing a member. -/
private theorem deep_free (hk : 100 ≤ k) (ht : Temperate F) (hi : Intersecting F)
    (ha : A.card = k+1) :
    deepAvg F k A ≤ 21 / 10 * N k (k+1) / k +
      avgCost (virtualGap F k) (fun _ => N k k) A +
      shadowCount (virtualGap F (k-1)) A *
        ((2 * N k (k+2) - N k k) / (k+1).choose 2) := by
  have hkA : k ≤ A.card := by omega
  have hh : ∀ X ∈ A.powersetCard k, X.card = k := fun _ h => (mem_powersetCard.mp h).2
  have h := sum_le_sum (s := A.powersetCard k) (fun X hX => deep_middle hk ht hi (hh X hX))
  unfold deepAvg at *
  rw [sum_add_distrib, sum_add_distrib,sum_const,nsmul_eq_mul,card_powersetCard,
    sum_avg_at _ _ _ hkA (fun D hd => (deep_rank F k D hd).trans (by omega)),
    sum_avg_at _ _ _ hkA (fun D hd => (gap_rank F k D hd).le),
    sum_avg_at _ _ _ hkA (fun D hd => (gap_rank F (k-1) D hd).le.trans (by omega)),
    ← mul_add,← mul_add] at h
  have hp := Nat.choose_pos hkA
  have he := le_of_mul_le_mul_left h (show (0:ℚ) < A.card.choose k by positivity)
  rw [avg_layer _ _ _ (gap_rank F (k-1)),ha,
    Nat.choose_symm_of_eq_add (show k+1 = (k-1)+2 by omega)] at he
  exact he

omit [Fintype α] in
/-- A selected face over a deep member contains at least two low sets.
In fact it contains at least three. -/
theorem Filled.lows_of_deep (hf : Filled F) (hk : 100 ≤ k)
    (hA : A ∈ F) (ha : A.card = k+1) (hC : C ∈ low F (k-1)) (hCA : C ⊆ A) :
    2 ≤ shadowCount (level F (k-1)) A := by
  have hc := deep_rank F k C hC
  have hs : (A.powersetCard (k-1)).filter (C ⊆ ·) ⊆ (level F (k-1)).filter (· ⊆ A) := by
    intro S h
    obtain ⟨hm,hcs⟩ := mem_filter.mp h
    obtain ⟨hsa,he⟩ := mem_powersetCard.mp hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hf A hA C (mem_filter.mp hC).1 S hcs hsa,he⟩,hsa⟩
  have h := card_le_card hs
  rw [above_count hCA (by omega),Nat.choose_symm_of_eq_add
    (show A.card-C.card = (k-1-C.card)+2 by omega)] at h
  have hl := Nat.choose_le_choose 2 (show 3 ≤ A.card - C.card by omega)
  have he : 2 ≤ ((level F (k-1)).filter (· ⊆ A)).card :=
    (show 2 ≤ Nat.choose 3 2 by decide).trans (hl.trans h)
  unfold shadowCount
  exact_mod_cast he

omit [Fintype α] in
private theorem deep_selected (hk : 100 ≤ k) (ht : Temperate F) (hf : Filled F)
    (ha : A.card = k+1) (hA : A ∈ F) :
    deepAvg F k A ≤
      (if 2 ≤ shadowCount (level F (k-1)) A then shadowCount (level F (k-1)) A else 0)
      * (2 * N k (k+1) / (k+1).choose 2) := by
  by_cases h : 2 ≤ shadowCount (level F (k-1)) A
  · rw [ite_eq_left h]
    have hn := N_pos (k := k) (j := k+2) (by omega)
    refine le_trans (deep_slots ht hA (by omega)
      (N k (k+2) / (k+1).choose 3) (by positivity) ?_) ?_
    · intro D hd _
      rw [ha]
      refine (charge_mono (deep_rank F k D hd) (show k-2 ≤ k+1 by omega)
        (show k+1 ≤ 2*k by omega)).trans ?_
      rw [Nat.choose_symm_of_eq_add (show k+1 = (k-2)+3 by omega)]
      exact div_le_div_of_nonneg_right (small_N (by omega) hk) (Nat.cast_nonneg _)
    · rw [ha,Nat.cast_succ]
      have hp := N_pos (k := k) (j := k+1) (by omega)
      refine (face_price hk).trans ?_
      calc
        _ = 2 * (2 * N k (k+1) / (k+1).choose 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  · rw [ite_eq_right h,zero_mul]
    apply le_of_eq
    apply sum_eq_zero
    intro D hd
    exact False.elim (h (hf.lows_of_deep hk hA ha (mem_filter.mp hd).1 (mem_filter.mp hd).2))

/-! ### Summing the face bounds -/

private theorem deep_face (hk : 100 ≤ k) (ht : Temperate F) (hi : Intersecting F)
    (hf : Filled F) (ha : A.card = k+1) :
    deepAvg F k A ≤
      avgCost (virtualGap F k) (fun _ => N k k) A +
      (if A ∈ freeHit F k then 21 / 10 * N k (k+1) / k else 0) +
      (if A ∈ freeFaces F k then shadowCount (virtualGap F (k-1)) A else 0) *
        ((2 * N k (k+2) - N k k) / (k+1).choose 2) +
      (if A ∈ (level F (k+1)).filter (fun Y => 2 ≤ shadowCount (level F (k-1)) Y)
        then shadowCount (level F (k-1)) A else 0) *
        (2 * N k (k+1) / (k+1).choose 2) := by
  have hn := avg_gap_nonneg F k A (N_pos (k := k) (j := k) (by omega)).le
  by_cases h : A ∈ F
  · have hn₀ : A ∉ freeHit F k := fun he => (mem_freeHit.mp he).2.1 h
    have hn₁ : A ∉ freeFaces F k := fun he => (mem_freeFaces.mp he).2.1 h
    rw [ite_eq_right hn₀,ite_eq_right hn₁,zero_mul,add_zero,add_zero]
    have he : A ∈ (level F (k+1)).filter (fun Y => 2 ≤ shadowCount (level F (k-1)) Y) ↔
        2 ≤ shadowCount (level F (k-1)) A :=
      ⟨fun hx => (mem_filter.mp hx).2,
       fun hx => mem_filter.mpr ⟨mem_filter.mpr ⟨h,ha⟩,hx⟩⟩
    simp only [he]
    exact (deep_selected hk ht hf ha h).trans (le_add_of_nonneg_left hn)
  have he : A ∉ (level F (k+1)).filter (fun Y => 2 ≤ shadowCount (level F (k-1)) Y) :=
    fun hh => h (mem_filter.mp (mem_filter.mp hh).1).1
  rw [ite_eq_right he, zero_mul, add_zero]
  by_cases hm : ContainsMember F A
  · have hfree : A ∈ freeFaces F k := mem_freeFaces.mpr ⟨ha,h,hm.compl_notMem hi⟩
    have hh : A ∈ freeHit F k := mem_filter.mpr ⟨hfree,hm⟩
    rw [ite_eq_left hh, ite_eq_left hfree, add_comm (avgCost _ _ _)]
    exact deep_free hk ht hi ha
  · have hh : A ∉ freeHit F k := fun hA => hm (mem_filter.mp hA).2
    unfold deepAvg
    rw [avgCost_zero_of_not_contains hm, ite_eq_right hh, add_zero]
    apply add_nonneg hn
    apply mul_nonneg
    · split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    · exact div_nonneg (deep_coeff_nonneg hk) (Nat.cast_nonneg _)

private theorem deep_sum_eq (hk : 100 ≤ k) (hn : Fintype.card α = 2*k) (F : Finset (Finset α)) :
    ∑ Y ∈ univ.powersetCard (k+1), deepAvg F k Y =
      N k (k+1) * (low F (k-1)).card := by
  have h := avg_top (F := low F (k-1)) (fun D _ => subset_univ D) (fun _ => 1)
  simp only [card_univ,hn,mul_one,sum_const,nsmul_eq_mul] at h
  unfold deepAvg N
  rw [sum_avg_at _ _ _ (by rw [card_univ,hn]; omega)
    (fun D hd => (deep_rank F k D hd).trans (by omega)),card_univ,hn,h]

private theorem middle_gap_sum_eq (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (F : Finset (Finset α)) :
    ∑ Y ∈ univ.powersetCard (k+1), avgCost (virtualGap F k) (fun _ => N k k) Y =
      N k (k+1) * (virtualGap F k).card := by
  have hp := N_pos (k := k) (j := k) (by omega)
  unfold N at hp ⊢
  rw [sum_avg_at _ _ _ (by rw [card_univ,hn]; omega)
    (fun D hd => (gap_rank F k D hd).le.trans (by omega)),
    avg_layer _ _ _ (gap_rank F k),card_univ,hn,div_self hp.ne',mul_one]
  simp [shadowCount]

/-- Deep-rank inequality (D). The mass L counts missing (k-1)-sets
containing a member under free faces, irrespective of the intervening k-set.
The coefficient of this relaxed count is nonnegative by deep_coeff_nonneg. -/
theorem deep_bound (hk : 100 ≤ k) (hn : Fintype.card α = 2*k)
    (hi : Intersecting F) (ht : Temperate F) (hf : Filled F) :
    ((low F (k-1)).card : ℚ) - (virtualGap F k).card ≤
      ((2 * N k (k+2) - N k k) / N k (k+1)) * deepL F k +
      (21 / 10 / (k : ℚ)) * (freeHit F k).card +
      2 * deepL₂ F k / (k+1).choose 2 := by
  let S := (univ : Finset α).powersetCard (k+1)
  have h := sum_le_sum (s := S) (fun Y hy =>
    deep_face hk ht hi hf (mem_powersetCard.mp hy).2)
  have ha : freeFaces F k ⊆ S := filter_subset _ _
  have hb : freeHit F k ⊆ S := (filter_subset _ _).trans ha
  have hc : (level F (k+1)).filter (fun Y => 2 ≤ shadowCount (level F (k-1)) Y) ⊆ S :=
    (filter_subset _ _).trans (level_sub (fun D _ => subset_univ D) _)
  unfold S at *
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    deep_sum_eq hk hn, middle_gap_sum_eq hk hn, ← sum_mul, ← sum_mul,
    ← sum_filter,← sum_filter,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hb,
    filter_mem_eq_inter,inter_eq_right.mpr ha,
    filter_mem_eq_inter,inter_eq_right.mpr hc,
    sum_const,nsmul_eq_mul] at h
  have hp := N_pos (k := k) (j := k+1) (by omega)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub,mul_add,mul_add,← mul_assoc,mul_div_cancel₀ _ hp.ne']
  unfold deepL deepL₂
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-! ### Bookkeeping for the unrestricted family -/

theorem deepL_nonneg (F : Finset (Finset α)) (k : ℕ) : 0 ≤ deepL F k := by
  exact div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

omit [Fintype α] in
theorem deepL₂_nonneg (F : Finset (Finset α)) (k : ℕ) : 0 ≤ deepL₂ F k := by
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem deepL_le_freeHit (hk : 100 ≤ k) (F : Finset (Finset α)) :
    deepL F k ≤ (freeHit F k).card := by
  have hp := Nat.choose_pos (show 2 ≤ k+1 by omega)
  unfold deepL
  apply (div_le_iff₀ (by positivity)).mpr
  unfold freeHit
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_le_sum
  intro Y hY
  have hy := (mem_freeFaces.mp hY).1
  unfold shadowCount
  by_cases h : ContainsMember F Y
  · rw [ite_eq_left h]
    have hs : (virtualGap F (k-1)).filter (· ⊆ Y) ⊆ Y.powersetCard (k-1) := by
      intro D hd
      exact mem_powersetCard.mpr ⟨(mem_filter.mp hd).2,(mem_virtualGap.mp (mem_filter.mp hd).1).1⟩
    have hc := card_le_card hs
    rw [card_powersetCard,hy,Nat.choose_symm_of_eq_add (show k+1 = (k-1)+2 by omega)] at hc
    exact_mod_cast hc
  · have he : (virtualGap F (k-1)).filter (· ⊆ Y) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro D hd
      obtain ⟨hm,hs⟩ := mem_filter.mp hd
      obtain ⟨C,hC,hc⟩ := (mem_virtualGap.mp hm).2.2
      exact h ⟨C,hC,hc.trans hs⟩
    rw [ite_eq_right h,he,card_empty,Nat.cast_zero]

/-- Every gap in the middle layer removes one slot from the cardinality.
The free faces count exactly the unused complementary low/face pairs. -/
theorem family_account (hk : 100 ≤ k) (hn : Fintype.card α = 2*k) (hi : Intersecting F) :
    (F.card : ℚ) = (virtualLayer F k).card + N k (k+1) - (freeFaces F k).card +
      (F.filter fun A => k+2 ≤ A.card).card + (low F (k-1)).card - (virtualGap F k).card := by
  have hstep : ∀ j, (low F (j+1)).card = (low F j).card + (level F j).card := by
    intro j
    have he : low F (j+1) = low F j ∪ level F j := by
      ext A
      simp only [low,level,mem_filter,mem_union]
      by_cases h : A ∈ F
      · simp [h]
        omega
      · simp [h]
    have hd : Disjoint (low F j) (level F j) := by
      apply disjoint_left.mpr
      intro A hA hB
      exact (mem_filter.mp hA).2.ne (mem_filter.mp hB).2
    rw [he,card_union_of_disjoint hd]
  have hF : (F.filter fun A => k+2 ≤ A.card).card + (low F (k+2)).card = F.card := by
    simpa [low] using card_filter_add_card_filter_not (s := F) (fun A => k+2 ≤ A.card)
  have he : freeFaces F k = univ.powersetCard (k+1) \ level (paired F) (k+1) := by
    ext A
    simp only [mem_freeFaces,mem_sdiff,mem_powersetCard,subset_univ,true_and,
      level,mem_filter,mem_paired]
    tauto
  have hs : level (paired F) (k+1) ⊆ univ.powersetCard (k+1) :=
    level_sub (fun D _ => subset_univ D) _
  have hp : (freeFaces F k).card + (level F (k+1)).card + (level F (k-1)).card =
      (2*k).choose (k+1) := by
    rw [he,add_assoc, ← level_pair hi (show Fintype.card α = k+1+(k-1) by omega),
      card_sdiff_of_subset hs,Nat.sub_add_cancel (card_le_card hs),card_powersetCard,card_univ,hn]
  have hg : (virtualGap F k).card + (level F k).card = (virtualLayer F k).card := by
    have hv := level_subset_virtual F k
    rw [virtualGap,card_sdiff_of_subset hv,Nat.sub_add_cancel (card_le_card hv)]
  have he' := hstep (k-1)
  rw [show k-1+1 = k by omega] at he'
  have hc : F.card + (freeFaces F k).card + (virtualGap F k).card =
      (virtualLayer F k).card + (2*k).choose (k+1) +
        (F.filter fun A => k+2 ≤ A.card).card + (low F (k-1)).card := by
    have hh := hstep k
    have hh' : (low F (k+2)).card = (low F (k+1)).card + (level F (k+1)).card :=
      hstep (k+1)
    omega
  have heq : (F.card : ℚ) + (freeFaces F k).card + (virtualGap F k).card =
      (virtualLayer F k).card + N k (k+1) +
        (F.filter fun A => k+2 ≤ A.card).card + (low F (k-1)).card := by
    unfold N
    exact_mod_cast hc
  linarith only [heq]
end PetrTemperateIntersecting
