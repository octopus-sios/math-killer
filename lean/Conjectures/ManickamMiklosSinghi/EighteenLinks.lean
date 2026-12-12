import Conjectures.ManickamMiklosSinghi.EighteenCount

/-! The two replacements: generate the same seven-site profile in both cases. -/
namespace ManickamMiklosSinghi.Eighteen
open Finset Profile SevenK
noncomputable section

/-- Count a missing 8-set by its complement inside U. -/
def loss (x : I → ℝ) (U : Sub) (S : Sub) := 1-score x (U \ S)

theorem links (x : I → ℝ) (U A B : Sub) (a : ℝ) (i : I)
    (hd : Disjoint A B) (hu : A ∪ B = U) (hi : i ∉ U)
    (hx : a-x i ≤ ∑ l ∈ U,x l) (hB : ∀ l ∈ B,x l ≤ a)
    (j : ℕ) (hj : j ≤ 7) (hs : 8 ≤ B.card) :
    density A B 8 (loss x U) j ≤ density A B 7 (credit x i) j := by
  unfold density pick
  rw [av_prod,av_prod]
  apply av_mono
  intro T ht
  have htA := (mem_powersetCard.mp ht).1
  let k := 7-j
  have hk : k+1 ≤ B.card := by unfold k; omega
  rw [show 8-j=k+1 by unfold k; omega,← av_expose B k hk,
    ← av_exclude B (7-j) (by omega)]
  apply av_mono
  intro l hl
  apply av_mono
  intro S hS
  have hsB : S ⊆ B.erase l := (mem_powersetCard.mp hS).1
  have htB := hsB.trans (erase_subset _ _)
  have hc : T ∪ S ⊆ U := hu ▸ union_subset_union htA htB
  have hnot : i ∉ T ∪ S := fun h => hi (hc h)
  have hnot' : l ∉ T ∪ S := by
    intro h
    rcases mem_union.mp h with h|h
    · exact disjoint_left.mp hd (htA h) hl
    · exact (mem_erase.mp (hsB h)).1 rfl
  have hinc : l ∈ U := hu ▸ mem_union_right A hl
  have hb : T ∪ insert l S = insert l (T ∪ S) := by ext; simp
  have hw := sum_sdiff (insert_subset hinc hc) (f:=x)
  rw [sum_insert hnot'] at hw
  change loss x U (T ∪ insert l S) ≤ credit x i (T ∪ S)
  unfold loss credit score nonnegInd
  rw [hb,sum_insert hnot]
  split_ifs <;> linarith [hB l hl]

theorem win_many (x : I → ℝ) (A B : Sub) (a : ℝ) (ha : 0 ≤ a)
    (hd : Disjoint A B) (hA : ∀ l ∈ A, a ≤ x l) (hB : ∀ l ∈ B, -a ≤ x l)
    {k j : ℕ} (hj : 4 ≤ j) (hjk : j ≤ k) (u : Pair I) (hu : u ∈ pick A B j (k-j)) :
    (8-(k:ℝ))*a ≤ ∑ l ∈ u.1 ∪ u.2,x l := by
  obtain ⟨hl,hr,h1,h2⟩ := mem_pick hu
  have hp := sum_le_sum (s:=u.1) (fun l h => hA l (hl h))
  have hn := sum_le_sum (s:=u.2) (fun l h => hB l (hr h))
  rw [sum_const,nsmul_eq_mul,h1] at hp
  rw [sum_const,nsmul_eq_mul,h2,Nat.cast_sub hjk] at hn
  have h4 : (4:ℝ) ≤ j := by exact_mod_cast hj
  rw [sum_union (Disjoint.mono hl hr hd)]
  nlinarith only [hp,hn,mul_le_mul_of_nonneg_right h4 ha]

theorem four (x : I → ℝ) (A B : Sub) (a : ℝ) (ha : 0 ≤ a)
    (hd : Disjoint A B) (hA : ∀ l ∈ A, a ≤ x l) (hB : ∀ l ∈ B, -a ≤ x l)
    (i : I) (hi : i ∉ A ∪ B) (hx : x i = -a) (hs : 8 ≤ B.card)
    (j : ℕ) (hj : j ≤ min A.card 7) (h4 : 4 ≤ j) :
    1 ≤ density A B 7 (credit x i) j := by
  have hn : (pick A B j (7-j)).Nonempty := pick_ne (by omega) (by omega)
  apply (av_const hn 1).symm.le.trans
  apply av_mono
  intro u hu
  obtain ⟨hl,hr,_,_⟩ := mem_pick hu
  have hh := win_many x A B a ha hd hA hB h4 (show j ≤ 7 by omega) u hu
  have hi' : i ∉ u.1 ∪ u.2 := fun h => hi (union_subset_union hl hr h)
  unfold credit score nonnegInd
  rw [sum_insert hi',hx,ite_eq_left (by norm_num at hh; linarith : 0 ≤ -a + ∑ l ∈ u.1 ∪ u.2,x l)]

theorem full (x : I → ℝ) (A B : Sub) (a : ℝ) (ha : 0 ≤ a)
    (hd : Disjoint A B) (hA : ∀ l ∈ A, a ≤ x l) (hB : ∀ l ∈ B, -a ≤ x l)
    (hm : A.card=8) (hs : 8 ≤ B.card)
    (j : ℕ) (hj : j ≤ A.card) (h4 : 4 ≤ j) :
    density A B 8 (fun S => 1-score x S) j ≤ 0 := by
  have hn : (pick A B j (8-j)).Nonempty := pick_ne hj (by omega)
  apply le_trans _ (av_const hn 0).le
  apply av_mono
  intro u hu
  have hh := win_many x A B a ha hd hA hB h4 (show j ≤ 8 by omega) u hu
  norm_num at hh
  simp [score,nonnegInd,hh]

end
end ManickamMiklosSinghi.Eighteen
