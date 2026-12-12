import Conjectures.ManickamMiklosSinghi.ProfileCover
import Conjectures.ManickamMiklosSinghi.Foundation

/-! Counting by the number of nonnegative entries selected. -/

namespace ManickamMiklosSinghi.Profile
open Finset SevenK
noncomputable section

def total (k r s : ℕ) (p : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range k, (r.choose j:ℝ)*(s.choose (k-j):ℝ)*p j) + r.choose k

variable {n : ℕ} (x : Fin n → ℝ) (A : Finset (Fin n)) (k : ℕ)

theorem slice_mass (j : ℕ) :
    (A.card.choose j:ℝ)*(Aᶜ.card.choose (k-j):ℝ)*prob x A Aᶜ k j =
    ∑ u ∈ pick A Aᶜ j (k-j), hit x u := by
  let S := pick A Aᶜ j (k-j)
  have hc : (S.card:ℝ) = (A.card.choose j:ℝ)*(Aᶜ.card.choose (k-j):ℝ) := by
    simp [S,pick,card_powersetCard]
  rw [← hc]
  change (S.card:ℝ)*av S (hit x) = ∑ u ∈ S, hit x u
  by_cases h : S.Nonempty
  · exact mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr h).ne' : (S.card:ℝ) ≠ 0)
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem slice_count (j : ℕ) (hj : j ≤ k) :
    ∑ u ∈ pick A Aᶜ j (k-j), hit x u =
    ∑ T ∈ (univ.powersetCard k).filter (fun T => (T ∩ A).card = j),
      if 0 ≤ ∑ i ∈ T,x i then (1:ℝ) else 0 := by
  have inv (u : Pair (Fin n)) (hu : u ∈ pick A Aᶜ j (k-j)) :
      Disjoint u.1 u.2 ∧ (u.1 ∪ u.2) ∩ A = u.1 ∧ (u.1 ∪ u.2) \ A = u.2 := by
    obtain ⟨hl,hr⟩ := mem_product.mp hu
    have hl' := (mem_powersetCard.mp hl).1
    have hr' := (mem_powersetCard.mp hr).1
    have he (i) (hi : i ∈ u.2) : i ∉ A := mem_compl.mp (hr' hi)
    refine ⟨disjoint_left.mpr (fun i hi hi' => he i hi' (hl' hi)),?_,?_⟩
    · ext i
      simp only [mem_inter,mem_union]
      exact ⟨fun ⟨h,h'⟩ => h.resolve_right fun hi => he i hi h',
        fun h => ⟨.inl h,hl' h⟩⟩
    · ext i
      simp only [mem_sdiff,mem_union]
      exact ⟨fun ⟨h,h'⟩ => h.resolve_left fun hi => h' (hl' hi),
        fun h => ⟨.inr h,he i h⟩⟩
  apply sum_bij (fun u _ => u.1 ∪ u.2)
  · intro u hu
    obtain ⟨hl,hr⟩ := mem_product.mp hu
    obtain ⟨hd,h1,_⟩ := inv u hu
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_union_of_disjoint hd,(mem_powersetCard.mp hl).2,
         (mem_powersetCard.mp hr).2,Nat.add_sub_of_le hj]⟩,
      by rw [h1,(mem_powersetCard.mp hl).2]⟩
  · intro u hu v hv he
    apply Prod.ext
    · rw [← (inv u hu).2.1,he,(inv v hv).2.1]
    · rw [← (inv u hu).2.2,he,(inv v hv).2.2]
  · intro T hT
    obtain ⟨hK,hA⟩ := mem_filter.mp hT
    have hc := (mem_powersetCard.mp hK).2
    refine ⟨(T ∩ A,T \ A),mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,hA⟩,
      mem_powersetCard.mpr ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2,?_⟩⟩,
      (union_comm _ _).trans (sdiff_union_inter T A)⟩
    have := card_sdiff_add_card_inter T A
    change (T \ A).card = _
    omega
  · intro u hu
    rw [sum_union (inv u hu).1]
    rfl

theorem count (hA : ∀ i ∈ A, 0 ≤ x i) :
    total k A.card Aᶜ.card (prob x A Aᶜ k) = (nonnegKSubsets n k x).card := by
  let K := (univ : Finset (Fin n)).powersetCard k
  let g := fun T : Finset (Fin n) => (T ∩ A).card
  let f := fun T : Finset (Fin n) => if 0 ≤ ∑ i ∈ T,x i then (1:ℝ) else 0
  have hm (T) (hT : T ∈ K) : g T ∈ range (k+1) :=
    mem_range.mpr (Nat.lt_succ_iff.mpr (card_le_card inter_subset_left |>.trans
      (mem_powersetCard.mp hT).2.le))
  have hc : (∑ T ∈ K, f T) = (nonnegKSubsets n k x).card := by
    simp [nonnegKSubsets,good,K,f,← sum_filter]
  rw [← hc,← sum_fiberwise_of_maps_to hm f,sum_range_succ,total]
  congr 1
  · exact sum_congr rfl fun j hj => (slice_mass x A k j).trans
      (slice_count x A k j (mem_range.mp hj).le)
  · change _ = ∑ T ∈ K.filter (fun T => (T ∩ A).card = k), f T
    rw [show (∑ T ∈ K.filter (fun T => (T ∩ A).card = k), f T) =
          ∑ u ∈ pick A Aᶜ k (k-k), hit x u from (slice_count x A k k le_rfl).symm]
    have h1 (u) (hu : u ∈ pick A Aᶜ k (k-k)) : hit x u = 1 := by
      obtain ⟨hl,hr⟩ := mem_product.mp hu
      have hz := card_eq_zero.mp ((mem_powersetCard.mp hr).2.trans (Nat.sub_self k))
      apply ite_eq_left
      rw [wt,hz,sum_empty,add_zero]
      exact sum_nonneg fun i hi => hA i ((mem_powersetCard.mp hl).1 hi)
    rw [sum_congr rfl h1]
    simp [pick,card_powersetCard]

theorem of_rules {t : ℕ} (hn : 0 < n)
    (cert : ∀ r s, 0 < r → r+s=n → ∀ p : ℕ → ℝ, Rules k r s p → (t:ℝ) ≤ total k r s p)
    (hx : 0 ≤ ∑ i,x i) : t ≤ (nonnegKSubsets n k x).card := by
  let R := univ.filter (fun i => 0 ≤ x i)
  have hp (i) (hi : i ∈ R) := (mem_filter.mp hi).2
  have hn' (i) (hi : i ∈ Rᶜ) : x i < 0 :=
    lt_of_not_ge fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i,h⟩)
  have hr : 0 < R.card := by
    by_contra! h
    have hz : R = ∅ := card_eq_zero.mp (by omega)
    exact (sum_neg (fun i (_ : i ∈ univ) => hn' i (by simp [hz]))
      ⟨⟨0,hn⟩,mem_univ _⟩).not_ge hx
  have hs : R.card + Rᶜ.card = n := by
    simpa [add_comm] using card_add_card_compl R
  have h := cert _ _ hr hs _ (rules x R Rᶜ k hn' (by rw [wt,sum_add_sum_compl]; exact hx))
  rw [count x R k hp] at h
  exact_mod_cast h

end
end ManickamMiklosSinghi.Profile
