import Conjectures.ManickamMiklosSinghi.SevenKEquality
import Conjectures.ManickamMiklosSinghi.EighteenLinks
import Conjectures.ManickamMiklosSinghi.EighteenMean
import Conjectures.ManickamMiklosSinghi.EighteenArithmetic

/-! Exact minimum at (18,8), by the two-replacement argument. -/
namespace ManickamMiklosSinghi
open Finset Profile SevenK
noncomputable section
namespace Eighteen

theorem balance (x : I → ℝ) (U A : Sub) (i j : I)
    (hu : U.card=16) (hs : A ⊆ U) (hm : A.card ≤ 8)
    (hi : i ∉ U) (hj : j ∉ U) (a : ℝ) (ha : 0 ≤ a)
    (he : x i = -a) (hle : x j ≤ x i) (hl : ∀ l ∈ U, -a ≤ x l)
    (ht : 0 ≤ x i + x j + ∑ l ∈ U,x l)
    (hA : ∀ l ∈ A, a < x l)
    (hB : A.card < 8 → ∀ l ∈ U \ A,x l ≤ a) :
    12870 ≤ (∑ S ∈ U.powersetCard 8, score x S) +
      (∑ S ∈ U.powersetCard 7, credit x i S) + (∑ S ∈ U.powersetCard 7, credit x j S) := by
  let B := U \ A
  let g : Sub → ℝ := if A.card < 8 then loss x U else fun S => 1-score x S
  let d := density A B 8 g
  let p := density A B 7 (credit x i)
  let q := density A B 7 (credit x j)
  have hc : A.card+B.card=16 := by
    unfold B
    rw [card_sdiff_of_subset hs]
    omega
  have hb : 8 ≤ B.card := by omega
  have hd : Disjoint A B := disjoint_sdiff
  have heq : A ∪ B = U := by
    ext z
    have hz : z ∈ A → z ∈ U := fun h => hs h
    simp only [B,mem_union,mem_sdiff]
    tauto
  have hia : i ∉ A ∪ B := by rw [heq]; exact hi
  have hsmall (l) (h : l ∈ B) : -a ≤ x l := hl l (mem_sdiff.mp h).1
  have hlarge (l) (h : l ∈ A) := (hA l h).le
  have data : Constraints A.card d p q := by
    constructor
    · intro l h
      have hn : (pick A B l (8-l)).Nonempty := pick_ne h (by omega)
      have hg (S) : 0 ≤ g S ∧ g S ≤ 1 := by
        by_cases h : A.card < 8
        · rw [show g S = 1-score x (U \ S) by simp [g,h,loss]]
          constructor <;> linarith only [score_nn x (U \ S),score_le x (U \ S)]
        · rw [show g S = 1-score x S by simp [g,h]]
          constructor <;> linarith only [score_nn x S,score_le x S]
      exact ⟨(av_const hn 0).symm.le.trans (av_mono (fun _ _ => (hg _).1)),
        (av_mono (fun _ _ => (hg _).2)).trans (av_const hn 1).le⟩
    · intro l _
      constructor <;> exact div_nonneg (sum_nonneg fun _ _ => score_nn _ _) (Nat.cast_nonneg _)
    · intro h l h'
      unfold d g
      rw [ite_eq_left h]
      exact ⟨links x U A B a i hd heq hi (by linarith) (hB h) l (by omega) hb,
        links x U A B a j hd heq hj (by linarith) (hB h) l (by omega) hb⟩
    · exact four x A B a ha hd hlarge hsmall i hia he hb
    · intro h4 h5
      apply three x A B i a hd hia he hA (hB (by omega)) ha h4 h5 hc
      rw [← sum_union hd,heq]
      linarith
    · intro h l h' h4
      unfold d g
      rw [ite_eq_right (not_lt.mpr h.ge)]
      exact full x A B a ha hd hlarge hsmall h hb l h' h4
  have H := arithmetic _ hm _ _ _ data
  unfold d p q B at H
  rw [stratify hu hs,stratify hu hs,stratify hu hs] at H
  have he' : (∑ S ∈ U.powersetCard 8,g S) =
      12870 - ∑ S ∈ U.powersetCard 8,score x S := by
    have ht' : (U.powersetCard 8).card = 12870 := by
      rw [card_powersetCard,hu]
      norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
    by_cases h : A.card < 8
    · simp only [g,h,ite_true,loss,sum_sub_distrib,sum_const,nsmul_eq_mul,ht',complement U hu]
      norm_num
    · simp only [g,h,ite_false,sum_sub_distrib,sum_const,nsmul_eq_mul,ht']
      norm_num
  linarith only [H,he']

theorem lower (x : I → ℝ) (hx : 0 ≤ ∑ l,x l) :
    12870 ≤ (nonnegKSubsets 18 8 x).card := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ x (by exact univ_nonempty)
  let V := (univ : Sub).erase j
  have hv : V.card=17 := by simp [V,I]
  obtain ⟨i,hi,hi'⟩ := exists_min_image V x (card_pos.mp (by omega))
  let U := V.erase i
  have hu : U.card=16 := by unfold U; rw [card_erase_of_mem hi,hv]
  have hie : i ∉ U := notMem_erase _ _
  have hje : j ∉ U := fun h => (mem_erase.mp ((erase_subset _ _) h)).1 rfl
  have hle (l) (h : l ∈ U) : x i ≤ x l := hi' l ((erase_subset _ _) h)
  have hcount := count_ge x i j (mem_erase.mp hi).1
  have hh : (12870:ℝ) ≤ (∑ S ∈ U.powersetCard 8, score x S) +
      (∑ S ∈ U.powersetCard 7, credit x i S) + (∑ S ∈ U.powersetCard 7, credit x j S) := by
    by_cases h : 0 ≤ x i
    · have h1 (S) (hs : S ∈ U.powersetCard 8) : score x S = 1 :=
        ite_eq_left (sum_nonneg fun l hl => h.trans (hle l ((mem_powersetCard.mp hs).1 hl)))
      rw [sum_congr rfl h1,sum_const,nsmul_eq_mul,card_powersetCard,hu]
      have h2 (l : I) : 0 ≤ ∑ S ∈ U.powersetCard 7,credit x l S :=
        sum_nonneg fun _ _ => score_nn _ _
      norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
      <;> linarith [h2 i,h2 j]
    let a := -x i
    let W := U.filter fun l => a < x l
    obtain ⟨A,hmem⟩ := slice_ne W (min_le_left W.card 8)
    obtain ⟨hA,hc⟩ := mem_powersetCard.mp hmem
    have ht : 0 ≤ x i + x j + ∑ l ∈ U,x l := by
      have h1 := add_sum_erase univ x (mem_univ j)
      have h2 := add_sum_erase V x hi
      change x j + ∑ l ∈ V,x l = _ at h1
      change x i + ∑ l ∈ U,x l = _ at h2
      linarith
    apply balance x U A i j hu (hA.trans (filter_subset _ _)) (by omega)
      hie hje a (neg_nonneg.mpr (le_of_not_ge h)) (neg_neg _).symm (hj i (mem_univ _))
      (by simpa only [a,neg_neg] using hle) ht (fun l hl => (mem_filter.mp (hA hl)).2)
    intro hm l hl
    have he : A = W := eq_of_subset_of_card_le hA (by omega)
    rw [he] at hl
    exact le_of_not_gt fun h' => (mem_sdiff.mp hl).2 (mem_filter.mpr ⟨(mem_sdiff.mp hl).1,h'⟩)
  exact_mod_cast hh.trans hcount

end Eighteen

theorem g_18_8 : ExactMinimum 18 8 12870 := by
  let A := Iio (16 : Fin 18)
  let x := fun i : Fin 18 => (if i ∈ A then (9:ℝ) else 0)-8
  have ha : A.card = 16 := by decide
  have hs (S : Finset (Fin 18)) : ∑ i ∈ S,x i =
      ((S ∩ A).card:ℝ)*9-(S.card:ℝ)*8 := by
    have hh : S.filter (· ∈ A) = S ∩ A := by ext; simp
    simp [x,sum_sub_distrib,← sum_filter,hh,nsmul_eq_mul]
  refine ⟨Eighteen.lower,x,by rw [hs]; norm_num [ha],?_⟩
  have he : nonnegKSubsets 18 8 x = A.powersetCard 8 := by
    ext S
    simp only [nonnegKSubsets,mem_good,subset_univ,true_and,mem_powersetCard,hs]
    constructor
    · rintro ⟨hc,hh⟩
      have hl : S.card ≤ (S ∩ A).card := by
        by_contra! h
        have hu : ((S ∩ A).card:ℝ) ≤ 7 := by exact_mod_cast (show (S ∩ A).card ≤ 7 by omega)
        rw [hc] at hh
        norm_num at hh
        linarith
      exact ⟨inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left hl),hc⟩
    · rintro ⟨h,hc⟩
      exact ⟨hc,by rw [inter_eq_left.mpr h,hc]; norm_num⟩
  rw [he,card_powersetCard,ha]
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]

end
end ManickamMiklosSinghi
