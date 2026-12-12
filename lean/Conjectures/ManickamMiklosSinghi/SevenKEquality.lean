import Conjectures.ManickamMiklosSinghi.SevenKFinal

/-! Sharpness and equality in the linear bound. -/

namespace ManickamMiklosSinghi
open Finset SevenK

def star {n : ℕ} (i : Fin n) (k : ℕ) :=
  ((univ : Finset (Fin n)).powersetCard k).filter (i ∈ ·)

theorem star_card {n k : ℕ} (hk : 0 < k) (i : Fin n) :
    (star i k).card = (n-1).choose (k-1) := by
  simpa [star] using card_filter_powersetCard_subset ({i} : Finset (Fin n)) univ k
    (subset_univ _) (by simp; omega)

/-- State g(n,k) = t as a universal lower bound with an attaining vector. -/
def ExactMinimum (n k t : ℕ) : Prop :=
  (∀ x : Fin n → ℝ, 0 ≤ ∑ i,x i → t ≤ (nonnegKSubsets n k x).card) ∧
  ∃ x : Fin n → ℝ, 0 ≤ ∑ i,x i ∧ (nonnegKSubsets n k x).card = t

theorem exact_of_mms {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (h : MMSHolds n k) :
    ExactMinimum n k ((n-1).choose (k-1)) := by
  let i : Fin n := ⟨0,by omega⟩
  let x := fun j => (if i = j then (n:ℝ) else 0) - 1
  refine ⟨h,x,by simp [x,sum_sub_distrib],?_⟩
  rw [← star_card hk i]
  congr 1
  ext S
  simp only [nonnegKSubsets,mem_good,star,mem_filter,mem_powersetCard]
  apply and_congr_right
  rintro ⟨_,hs⟩
  simp only [x,sum_sub_distrib,sum_ite_eq,sum_const,nsmul_eq_mul,mul_one,hs]
  split <;> simp_all [hk.ne']

theorem exact_seven_k (n k : ℕ) (hk : 0 < k) (hn : 7*k ≤ n) :
    ExactMinimum n k ((n-1).choose (k-1)) :=
  exact_of_mms hk (by omega) (mms_seven_k n k hk hn)

private theorem centered_star {n k : ℕ} (hk : 2 ≤ k) (hn : 7*k ≤ n)
    (x : Fin n → ℝ) (hx : ∑ i,x i=0) (hs : ∑ i,(x i)^2=1)
    (i : Fin n) (hi : ∀ q ∈ univ, x q ≤ x i)
    (hcnt : (good univ k x).card ≤ (n-1).choose (k-1)) :
    star i k ⊆ good univ k x := by
  let p := (k:ℝ)/Fintype.card (Fin n)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnK : 7*(k:ℝ) ≤ n := by exact_mod_cast hn
  have hp7 : p ≤ 1/7 := by
    unfold p
    rw [Fintype.card_fin,div_le_iff₀ hn']
    linarith only [hnK]
  have hcnt' : av (univ.powersetCard k) (score x) ≤ p := by
    rw [score_count,card_univ,Fintype.card_fin]
    have hD : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (show k ≤ n by omega)
    apply (div_le_iff₀ hD).2
    have hc : ((n-1).choose (k-1):ℝ) = p*(n.choose k:ℝ) := by
      unfold p
      rw [Fintype.card_fin,← singleton_count (by omega) (show k ≤ n by omega),
        (star_weights hk (show 2*k ≤ n by omega)).1,mul_comm]
    rw [← hc]
    exact_mod_cast hcnt
  have hnF : 7*k ≤ Fintype.card (Fin n) := by simpa using hn
  have hc (V : Finset (Fin n)) (hV : V.card=Fintype.card (Fin n)-k) (h0 : 0 ≤ ∑ j ∈ V,x j) :=
    six_k_density V k x hk (show 6*k ≤ V.card by omega) h0
  intro S hS
  obtain ⟨hK,hSi⟩ := mem_filter.mp hS
  refine mem_filter.mpr ⟨hK,?_⟩
  have hE : S.erase i ∈ (univ.erase i).powersetCard (k-1) :=
    mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _),
      by rw [card_erase_of_mem hSi,(mem_powersetCard.mp hK).2]⟩
  by_cases h : p ≤ 1/8
  · have H := band_star k hk (by omega) x hx hs row3 (Or.inr (Or.inr (Or.inl rfl))) 0
      (by norm_num) (by norm_num [row3,Band.gHi]) (by positivity)
      (by simpa only [row3] using h) (by rw [show row3.rc = 87/100 by norm_num [row3]]; exact hc)
      i hi (by rw [show row3.r = 1 by norm_num [row3],one_mul]; exact hcnt') _ hE
    rwa [insert_erase hSi] at H
  · have H := band_star k hk (by omega) x hx hs row4 (Or.inr (Or.inr (Or.inr rfl))) (1/8)
      (by norm_num) (by norm_num [row4,Band.gHi]) (lt_of_not_ge h).le
      (by simpa only [row4] using hp7) (by rw [show row4.rc = 87/100 by norm_num [row4]]; exact hc)
      i hi (by rw [show row4.r = 1 by norm_num [row4],one_mul]; exact hcnt') _ hE
    rwa [insert_erase hSi] at H

/-- At the minimum every maximum coordinate is a star center. -/
theorem mms_seven_k_equality {n k : ℕ} (hk : 0 < k) (hn : 7*k ≤ n)
    (x : Fin n → ℝ) (hx : 0 ≤ ∑ i,x i)
    (he : (nonnegKSubsets n k x).card = (n-1).choose (k-1))
    (i : Fin n) (hi : ∀ j, x j ≤ x i) : nonnegKSubsets n k x = star i k := by
  apply Eq.symm
  apply eq_of_subset_of_card_le _ (by rw [he,star_card hk])
  by_cases h : k = 1
  · subst k
    have hpos : 0 ≤ x i := by
      by_contra! h
      exact (sum_neg (fun j (_ : j ∈ univ) => (hi j).trans_lt h) ⟨i,mem_univ i⟩).not_ge hx
    intro S hS
    obtain ⟨hK,hSi⟩ := mem_filter.mp hS
    have h1 := eq_of_subset_of_card_le (singleton_subset_iff.mpr hSi)
      (by rw [(mem_powersetCard.mp hK).2,card_singleton])
    exact mem_filter.mpr ⟨hK,by rw [← h1,sum_singleton]; exact hpos⟩
  let a := (∑ j, x j)/(n:ℝ)
  let y := fun j => x j-a
  let Q := ∑ j, (y j)^2
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have ha := div_nonneg hx (Nat.cast_nonneg n)
  have hy : ∑ j,y j = 0 := by simp [y,sum_sub_distrib,nsmul_eq_mul,a,mul_div_cancel₀ _ hn0]
  have hq : 0 ≤ Q := sum_nonneg fun j _ => sq_nonneg (y j)
  by_cases hz : Q = 0
  · have hall := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ univ) => sq_nonneg (y j))).mp hz
    intro S hS
    refine mem_filter.mpr ⟨(mem_filter.mp hS).1,sum_nonneg fun j _ => ?_⟩
    have hj : x j-a = 0 := sq_eq_zero_iff.mp (hall j (mem_univ j))
    rw [sub_eq_zero.mp hj]; exact ha
  let t := Real.sqrt Q
  have ht : 0 < t := Real.sqrt_pos.mpr (lt_of_le_of_ne hq (Ne.symm hz))
  let z := fun j => y j/t
  have hsum : ∑ j,z j=0 := by simp [z,← sum_div,hy]
  have h2 : ∑ j,(z j)^2=1 := by
    simp only [z,div_pow,← sum_div]
    change Q/t^2=1
    rw [Real.sq_sqrt hq,div_self hz]
  have hle : good univ k z ⊆ nonnegKSubsets n k x := by
    intro S hS
    obtain ⟨hK,hgood⟩ := mem_filter.mp hS
    have hh := mul_nonneg hgood ht.le
    rw [sum_mul] at hh
    refine mem_filter.mpr ⟨hK,hh.trans (sum_le_sum fun j _ => ?_)⟩
    dsimp only [z,y]
    rw [div_mul_cancel₀ _ ht.ne']
    exact sub_le_self _ ha
  exact (centered_star (by omega) hn z hsum h2 i
    (fun j _ => div_le_div_of_nonneg_right (sub_le_sub (hi j) le_rfl) ht.le)
    ((card_le_card hle).trans he.le)).trans hle

end ManickamMiklosSinghi
