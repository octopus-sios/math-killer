import Conjectures.PetrTemperateIntersecting

namespace PetrTemperateIntersecting.Gradient
open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- At the complement X of a low S this measures the load arriving from
the layer two above the middle, in units of 1/(k−1). -/
def load (τ : Finset α → ℚ) (S : Finset α) : ℚ := ∑ i ∈ S, τ (insert i Sᶜ)

/-- Available for the exceptional (unique-low) exchanges. -/
def reserve (F : Finset (Finset α)) (τ : Finset α → ℚ) (S : Finset α) : ℚ :=
  if Sᶜ ∈ F then load τ S
  else if S ∉ F ∧ ¬ ∃ A ∈ F, A ⊆ Sᶜ then 1 else 0

theorem reserve_nonneg (F : Finset (Finset α)) {τ : Finset α → ℚ}
    (ht : ∀ T, 0 ≤ τ T) (S : Finset α) : 0 ≤ reserve F τ S := by
  unfold reserve load
  split_ifs
  · exact sum_nonneg fun _ _ => ht _
  all_goals norm_num

/-- Single-point switch inside a selected face Y containing just one low S.
Fixing a marker j in Y−S injects each i in S into E=S−i+j. Its complementary
face is the other predecessor of T=Sᶜ+i used in the charge. -/
theorem single_switch {F : Finset (Finset α)} {k : ℕ} {S Y : Finset α}
    (hk : 1 ≤ k) (hS : S ∈ Y.powersetCard (k-1)) (hY : Y.card = k+1)
    (hu : ∀ E ∈ Y.powersetCard (k-1), E ∈ F → E = S)
    {τ : Finset α → ℚ} (ht : ∀ T, 0 ≤ τ T) (ht' : ∀ T, τ T ≤ 1)
    (hs : ∀ T, 0 < τ T → ∀ X ⊆ T, X.card = k+1 → (∃ A ∈ F, A ⊆ X) → X ∈ F)
    (hn : Fintype.card α = 2*k) :
    load τ S ≤ ∑ E ∈ Y.powersetCard (k-1), reserve F τ E := by
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hS
  have hnsub : ¬ Y ⊆ S := by intro h; have := card_le_card h; omega
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hnsub
  let f := fun i => insert j (S.erase i)
  have fmem (i : α) (hi : i ∈ S) : f i ∈ Y.powersetCard (k-1) := by
    refine mem_powersetCard.mpr ⟨insert_subset hj ((erase_subset _ _).trans hsub), ?_⟩
    unfold f
    rw [card_insert_of_notMem (by simp [hj']), card_erase_add_one hi,hc]
  have inj : Set.InjOn f (↑S : Set α) := by
    intro i hi i' hi' h
    change i ∈ S at hi
    have hni : i ∉ f i := by simp [f, show i ≠ j by rintro rfl; contradiction]
    rw [h] at hni
    by_contra he
    exact hni (mem_insert_of_mem (mem_erase.mpr ⟨he, hi⟩))
  calc
    _ ≤ ∑ i ∈ S, reserve F τ (f i) := by
      apply sum_le_sum
      intro i hi
      have hne : f i ∉ F := by
        intro h
        have hjf : j ∈ f i := mem_insert_self _ _
        rw [hu _ (fmem i hi) h] at hjf
        contradiction
      have hji : j ∈ f i := mem_insert_self _ _
      have hT : insert i Sᶜ = insert j (f i)ᶜ := by
        ext u
        simp only [f, mem_insert, mem_compl, mem_erase]
        grind
      have hX : (f i)ᶜ ⊆ insert i Sᶜ := by rw [hT]; exact subset_insert _ _
      have hsize : ((f i)ᶜ).card = k+1 := by
        rw [card_compl, hn, (mem_powersetCard.mp (fmem i hi)).2]
        omega
      rcases (ht (insert i Sᶜ)).eq_or_lt with he|hp
      · rw [← he]
        exact reserve_nonneg F ht _
      by_cases h : (f i)ᶜ ∈ F
      · rw [reserve, ite_eq_left h, load, hT]
        exact single_le_sum (f := fun x => τ (insert x (f i)ᶜ)) (fun _ _ => ht _) hji
      · have hem := mt (hs _ hp _ hX hsize) h
        rw [reserve, ite_eq_right h, ite_eq_left ⟨hne,hem⟩]
        exact ht' _
    _ = ∑ E ∈ S.image f, reserve F τ E := (sum_image inj).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => reserve_nonneg F ht _)
      exact image_subset_iff.mpr fmem


/-- Faces containing exactly one low member. -/
def alone (F : Finset (Finset α)) (k : ℕ) :=
  (level F (k+1)).filter fun Y => ((level F (k-1)).filter (· ⊆ Y)).card = 1

/-- Count all uniquely occupied extensions against complementary reserves. -/
theorem single_total {F : Finset (Finset α)} {k : ℕ}
    (hk : 1 ≤ k)
    {τ : Finset α → ℚ} (ht : ∀ T, 0 ≤ τ T) (ht' : ∀ T, τ T ≤ 1)
    (hs : ∀ T, 0 < τ T → ∀ X ⊆ T, X.card = k+1 → (∃ A ∈ F, A ⊆ X) → X ∈ F)
    (hn : Fintype.card α = 2*k) :
    (∑ S ∈ level F (k-1), ((↑((alone F k).filter (S ⊆ ·)).card : ℚ) * load τ S)) ≤
      ((k+1).choose 2 : ℚ) * ∑ E ∈ (univ : Finset α).powersetCard (k-1), reserve F τ E := by
  let L := level F (k-1)
  let Y₀ := (univ : Finset α).powersetCard (k+1)
  let v := liftSum (univ : Finset α) (k-1) (reserve F τ)
  have he : ∀ Y ∈ alone F k, (∑ S ∈ L with S ⊆ Y, load τ S) ≤ v Y := by
    intro Y hY
    obtain ⟨hl,hu⟩ := mem_filter.mp hY
    have hc : Y.card = k+1 := (mem_filter.mp hl).2
    obtain ⟨S,hS⟩ := card_eq_one.mp hu
    change L.filter (· ⊆ Y) = {S} at hS
    have hmem : S ∈ L.filter (· ⊆ Y) := by rw [hS]; simp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hmem
    have hsub : S ∈ Y.powersetCard (k-1) := mem_powersetCard.mpr ⟨h₂,(mem_filter.mp h₁).2⟩
    rw [hS, sum_singleton]
    unfold v liftSum
    rw [below_eq (subset_univ Y)]
    apply single_switch hk hsub hc _ ht ht' hs hn
    intro E hE hf
    obtain ⟨he,hc⟩ := mem_powersetCard.mp hE
    have hm : E ∈ L.filter (· ⊆ Y) := mem_filter.mpr ⟨mem_filter.mpr ⟨hf,hc⟩,he⟩
    rwa [hS,mem_singleton] at hm
  have hsub : alone F k ⊆ Y₀ := fun Y hY =>
    mem_powersetCard.mpr ⟨subset_univ Y,(mem_filter.mp (mem_filter.mp hY).1).2⟩
  calc
    _ = ∑ Y ∈ alone F k, ∑ S ∈ L with S ⊆ Y, load τ S := by
      unfold L
      simp only [← nsmul_eq_mul, ← sum_const, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ Y ∈ alone F k, v Y := sum_le_sum he
    _ ≤ ∑ Y ∈ Y₀, v Y := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => sum_nonneg fun _ _ => reserve_nonneg F ht _)
    _ = _ := by
      unfold Y₀ v
      rw [lift_total _ (show k-1 ≤ k+1 by omega), card_univ,hn,
        show 2*k-(k-1)=k+1 by omega, show k+1-(k-1)=2 by omega]

end PetrTemperateIntersecting.Gradient
