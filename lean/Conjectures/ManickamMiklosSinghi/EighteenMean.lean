import Conjectures.ManickamMiklosSinghi.EighteenCount

/-! The two middle profiles need a small extra gain. When m=4 or 5
the first moment already gives enough. -/
namespace ManickamMiklosSinghi.Eighteen
open Finset Profile SevenK

private theorem average (x : I → ℝ) (U : Sub) (k : ℕ) (hk : 0 < k) (hle : k ≤ U.card) :
    av (U.powersetCard k) (fun S => ∑ i ∈ S,x i) =
      (k:ℝ)/U.card*(∑ i ∈ U,x i) := by
  have hn := hk.trans_le hle
  have hD : (0:ℝ) < U.card.choose k := by exact_mod_cast Nat.choose_pos hle
  have hn' : (0:ℝ) < U.card := by exact_mod_cast hn
  have he : U.card*(U.card-1).choose (k-1)=U.card.choose k*k := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [ha,hb,Nat.succ_sub_one,Nat.succ_sub_one]
    exact Nat.add_one_mul_choose_eq a b
  rw [av,card_powersetCard,powersetCard_sum _ hk,mul_div_right_comm]
  congr 1
  apply (div_eq_div_iff hD.ne' hn'.ne').mpr
  rw [mul_comm,mul_comm (k:ℝ)]
  exact_mod_cast he

private theorem scalar (m a L R : ℝ) (hm : m = 4 ∨ m = 5)
    (ha : 0 ≤ a) (hL : m*a ≤ L) (hp : 0 < L) (hR : 2*a ≤ L+R) :
    0 < L+(6-m)*a ∧ (1/8)*(L+(6-m)*a) ≤ (3/m)*L+4/(16-m)*R-a := by
  rcases hm with rfl|rfl <;> norm_num at * <;> constructor <;> linarith

theorem three (x : I → ℝ) (A B : Sub) (i : I) (a : ℝ)
    (hd : Disjoint A B) (hi : i ∉ A ∪ B) (hx : x i = -a)
    (hA : ∀ l ∈ A, a < x l) (hB : ∀ l ∈ B, x l ≤ a)
    (ha : 0 ≤ a) (hlo : 4 ≤ A.card) (hhi : A.card ≤ 5)
    (hsize : A.card + B.card = 16)
    (ht : 2*a ≤ (∑ l ∈ A,x l)+(∑ l ∈ B,x l)) :
    1/8 ≤ density A B 7 (credit x i) 3 := by
  let L := ∑ l ∈ A,x l
  let R := ∑ l ∈ B,x l
  let C := L+(6-(A.card:ℝ))*a
  let Y := fun u : Pair I => ((∑ l ∈ u.1,x l)+(∑ l ∈ u.2,x l))-a
  let P := pick A B 3 4
  have hneA := slice_ne A (show 3 ≤ A.card by omega)
  have hneB := slice_ne B (show 4 ≤ B.card by omega)
  have hm : (A.card:ℝ)=4 ∨ (A.card:ℝ)=5 := by
    exact_mod_cast (show A.card=4 ∨ A.card=5 by omega)
  have hL : (A.card:ℝ)*a < L := by
    have hc := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < A.card by omega)) hA
    simpa [L,nsmul_eq_mul] using hc
  have hR : (B.card:ℝ)=16-(A.card:ℝ) := by
    have hh : (A.card:ℝ)+B.card=16 := by exact_mod_cast hsize
    linarith
  obtain ⟨hC,hmean⟩ := scalar A.card a L R hm ha hL.le
    ((mul_nonneg (Nat.cast_nonneg _) ha).trans_lt hL) ht
  have hav : av P Y = 3/(A.card:ℝ)*L+4/(16-(A.card:ℝ))*R-a := by
    unfold P pick Y
    rw [av_prod]
    simp only [av_sub,av_add,av_const hneB,av_const hneA]
    rw [average x A 3 (by decide) (by omega),average x B 4 (by decide) (by omega),hR]
    norm_num [L,R]
  have hpt (u) (hu : u ∈ P) : Y u ≤ C * credit x i (u.1 ∪ u.2) := by
    obtain ⟨hs,ht',hc,hd'⟩ := mem_pick hu
    have hb : (∑ l ∈ u.2,x l) ≤ 4*a := by
      have hh := sum_le_sum (s:=u.2) (fun l hl => hB l (ht' hl))
      simpa [hd',nsmul_eq_mul] using hh
    have hl : ((A.card:ℝ)-3)*a ≤ ∑ l ∈ A \ u.1,x l := by
      have hh := sum_le_sum (s:=A \ u.1)
        (fun l hl => (hA l (mem_sdiff.mp hl).1).le)
      rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,hc,
        Nat.cast_sub (show 3 ≤ A.card by omega)] at hh
      norm_num at hh
      exact hh
    have hsum : (∑ l ∈ A \ u.1,x l)+(∑ l ∈ u.1,x l) = L := sum_sdiff hs
    have hn : i ∉ u.1 ∪ u.2 := fun h => hi (union_subset_union hs ht' h)
    have he : (∑ l ∈ insert i (u.1 ∪ u.2),x l) = Y u := by
      rw [sum_insert hn,sum_union (Disjoint.mono hs ht' hd),hx]
      unfold Y
      ring
    unfold credit score nonnegInd
    rw [he]
    split
    · rw [mul_one]
      unfold C Y
      linarith only [hsum,hb,hl]
    · rw [mul_zero]; linarith
  have h := av_mono hpt
  rw [hav,av_scale] at h
  apply le_of_mul_le_mul_left _ (show 0 < C from hC)
  rw [mul_comm C (1/8)]
  exact hmean.trans h

end ManickamMiklosSinghi.Eighteen
