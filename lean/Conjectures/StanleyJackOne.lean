import Conjectures.StanleyJackBranch
import Conjectures.StanleyJackOperators

/-! A discrete residue calculation gives the one-box recurrence
for the reciprocal lower-hook product, including nonremovable rows. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section

variable {N : ℕ}

private theorem removable (p : Rows N) (hp : Monotone p) (k : Fin N)
    (h : pos p k * singleWeight (pos p) univ k ≠ 0) :
    ∃ q, Monotone q ∧ addBoxes q {k} = p := by
  obtain ⟨hx,hw⟩ := mul_ne_zero_iff.mp h
  have he (i : Fin N) (hi : i.val+1=k.val) : p i < p k := by
    have hij : i < k := by omega
    by_contra ht
    have hg : p k = p i := le_antisymm (Nat.le_of_not_gt ht) (hp hij.le)
    apply hw
    refine prod_eq_zero (mem_erase.mpr ⟨hij.ne,mem_univ i⟩) ?_
    have hd : pos p k - pos p i = 1 := by simp [pos,lin,hg,← hi]
    simp [hd]
  have hs : ∀ i, i < k → p i < p k := by
    intro i hi
    let j : Fin N := ⟨k.val-1,by omega⟩
    have hj : j.val=k.val-1 := rfl
    exact lt_of_le_of_lt (hp (show i ≤ j by omega)) (he j (by omega))
  have hk : 0 < p k := by
    by_cases hz : k.val=0
    · by_contra hn
      have hh : p k=0 := by omega
      exact hx (by simp [pos,lin,hz,hh])
    · let j : Fin N := ⟨0,by omega⟩
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hs j (by change 0 < k.val; omega))
  refine ⟨removeBoxes p {k},?_,?_⟩
  · intro i j hij
    have ht := hp hij
    by_cases hi : i=k
    · subst i
      by_cases hj : j=k
      · subst j; exact le_rfl
      · simp [removeBoxes,hj]; omega
    by_cases hj : j=k
    · subst j
      have hh := hs i (lt_of_le_of_ne hij hi)
      simp [removeBoxes,hi]; omega
    · simpa [removeBoxes,hi,hj] using ht
  · funext i
    by_cases hi : i=k
    · subst i; simp [addBoxes,removeBoxes]; omega
    · simp [addBoxes,removeBoxes,hi]

theorem single_all (p : Rows N) (hp : Monotone p) (k : Fin N) :
    D p {k} * (H (removeBoxes p {k}))⁻¹ =
      (pos p k * singleWeight (pos p) univ k) / H p := by
  by_cases h : ∃ q, Monotone q ∧ addBoxes q {k} = p
  · obtain ⟨q,hq,he⟩ := h
    have hb := single_branch q p k hq hp he
    have hh : removeBoxes p {k} = q := by rw [← he,remove_add]
    rw [hh, ← div_eq_mul_inv]
    exact (div_eq_div_iff (H_ne _) (H_ne _)).mpr hb
  · have hd : D p {k}=0 := by
      by_contra hn
      exact h ⟨_,down_legal p _ hp hn,add_remove p _ hp hn⟩
    have he : pos p k * singleWeight (pos p) univ k=0 := by
      by_contra hn; exact h (removable p hp k hn)
    rw [hd,he,zero_mul,zero_div]

private theorem staircase (n : ℕ) :
    (∑ i : Fin n, (i.val:Q)) = (Nat.choose n 2:Q) := by
  have hn : (∑ i ∈ range n, i) = Nat.choose n 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [← hn,Nat.cast_sum]
  refine sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _; exact mem_range.mpr i.isLt
  · intro i _ j _ he; exact Fin.ext he
  · exact fun i hi => ⟨⟨i,mem_range.mp hi⟩,mem_univ _,rfl⟩

theorem down_lower (p : Rows N) (hp : Monotone p) :
    dn 1 (fun q => (H q)⁻¹) p = α * (boxes p:Q) / H p := by
  unfold dn
  rw [← sum_filter]
  symm
  have he := (single_moments (pos p) (pos_inj p) univ).2
  rw [card_univ, Fintype.card_fin] at he
  have ht : (∑ i, pos p i) = α * (boxes p:Q) + (Nat.choose N 2:Q) := by
    simp only [pos, lin, sum_add_distrib, ← mul_sum, staircase, boxes, Nat.cast_sum]
  rw [ht, add_sub_cancel_right] at he
  rw [← he, sum_div]
  refine sum_bij (fun i _ => {i}) ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro i _ j _ h; simpa using h
  · intro s hs
    obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_filter.mp hs).2
    exact ⟨i,mem_univ _,rfl⟩
  · exact fun i _ => (single_all p hp i).symm

end
end StanleyJackNearPieri.Exchange
