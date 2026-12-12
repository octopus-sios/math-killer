import Conjectures.StanleyJackFractions
import Mathlib.Data.Nat.Choose.Basic

/-! First two residues of ∏(1−1/(t−xᵢ)). The first moment will
normalize the integral Jack vectors by iterating the one-box edge. -/

namespace StanleyJackNearPieri.Exchange
open Finset
variable {ι K : Type*} [DecidableEq ι] [Field K]

def singleWeight (x : ι → K) (s : Finset ι) (i : ι) :=
  ∏ j ∈ s.erase i, (1-1/(x i-x j))

theorem single_insert (x : ι → K) (s : Finset ι) (i k : ι)
    (h : i ≠ k) (hk : k ∉ s) :
    singleWeight x (insert k s) i =
      (1-1/(x i-x k))*singleWeight x s i := by
  unfold singleWeight
  rw [erase_insert_of_ne h.symm, prod_insert]
  exact fun ht => hk (mem_of_mem_erase ht)

private theorem partial_one (x : ι → K) (hx : Function.Injective x) (s : Finset ι)
    (t : K) (ht : ∀ i ∈ s, t ≠ x i) :
    (∏ i ∈ s, (1-1/(t-x i))) = 1 - ∑ i ∈ s, singleWeight x s i/(t-x i) := by
  induction s using Finset.induction_on generalizing t with
  | empty => simp
  | @insert k s hk ih =>
    have he (i : ι) (hi : i ∈ s) : x k ≠ x i := fun h => hk ((hx h).symm ▸ hi)
    have h₁ := ih t (fun i hi => ht i (mem_insert_of_mem hi))
    have h₂ : singleWeight x (insert k s) k =
        1 - ∑ i ∈ s, singleWeight x s i/(x k-x i) := by
      unfold singleWeight
      rw [erase_insert hk]
      exact ih _ he
    have hh : (1-1/(t-x k))*(∑ i ∈ s, singleWeight x s i/(t-x i)) +
        (1/(t-x k))*(∑ i ∈ s, singleWeight x s i/(x k-x i)) =
        ∑ i ∈ s, singleWeight x (insert k s) i/(t-x i) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [single_insert x s i k (fun h => hk (h ▸ hi)) hk,
        show x i-x k = -(x k-x i) by ring, div_neg_eq_neg_div]
      have h₃ := sub_ne_zero.mpr (he i hi)
      have h₄ := sub_ne_zero.mpr (ht i (mem_insert_of_mem hi))
      have h₅ := sub_ne_zero.mpr (ht k (mem_insert_self ..))
      field_simp
      ring
    rw [prod_insert hk, sum_insert hk, h₂,h₁,← hh]
    ring

theorem single_moments (x : ι → K) (hx : Function.Injective x) (s : Finset ι) :
    (∑ i ∈ s, singleWeight x s i) = (s.card:K) ∧
    (∑ i ∈ s, x i * singleWeight x s i) =
      (∑ i ∈ s, x i) - (Nat.choose s.card 2 : K) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have he (i : ι) (hi : i ∈ s) : x k ≠ x i := fun h => hk ((hx h).symm ▸ hi)
    have h₁ : singleWeight x (insert k s) k =
        1 - ∑ i ∈ s, singleWeight x s i/(x k-x i) := by
      unfold singleWeight
      rw [erase_insert hk]
      exact partial_one x hx s _ he
    have h₂ : (∑ i ∈ s, singleWeight x (insert k s) i) =
        (∑ i ∈ s, singleWeight x s i) + ∑ i ∈ s, singleWeight x s i/(x k-x i) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [single_insert x s i k (fun h => hk (h ▸ hi)) hk,
        show x i-x k = -(x k-x i) by ring, div_neg_eq_neg_div]
      ring
    have h₃ : (∑ i ∈ s, x i * singleWeight x (insert k s) i) =
        (∑ i ∈ s, x i * singleWeight x s i) - (∑ i ∈ s, singleWeight x s i) +
          x k*(∑ i ∈ s, singleWeight x s i/(x k-x i)) := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [single_insert x s i k (fun h => hk (h ▸ hi)) hk,
        show x i-x k = -(x k-x i) by ring, div_neg_eq_neg_div]
      have hn := sub_ne_zero.mpr (he i hi)
      field_simp
      ring
    rw [sum_insert hk,sum_insert hk,sum_insert hk,card_insert_of_notMem hk,
      h₁,h₂,h₃,ih.1,ih.2,Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    constructor <;> ring

end StanleyJackNearPieri.Exchange
