import Conjectures.StanleyJackLower
import Conjectures.StanleyJackMoments
import Conjectures.StanleyJackMoves

/-! One-box branching for H. All denominators below are differences
of the distinct positions or individual nonzero hooks. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

private def across (x : Fin N → Q) (k i j : Fin N) :=
  if i=k ∧ j≠k then 1-1/(x i-x j) else 1

private theorem product_across (x : Fin N → Q) (k : Fin N) :
    tri (fun i j => across x k i j * across x k j i) = singleWeight x univ k := by
  rw [tri_both (across x k) (fun i => by simp [across]),prod_eq_single k]
  · unfold singleWeight across
    rw [show (univ : Finset (Fin N)).erase k = univ.filter (fun j => j ≠ k) by
      ext; simp,prod_filter]
    simp
  · intro i _ hi
    simp [across,hi]
  · simp

private theorem remove_pair (p q : Rows N) (k : Fin N) (hp : Monotone p)
    (hq : Monotone q) (he : addBoxes p {k} = q)
    (i j : Fin N) (h : i < j) :
    fallPair α (pos q) {k} i j * Lpair q i j =
      Lpair p i j * (across (pos q) k i j * across (pos q) k j i) := by
  have hd : 0 < j.val-i.val := Nat.sub_pos_of_lt h
  have hk := hp h.le
  have hq' := hq h.le
  have hi (l : Fin N) : q l = if l=k then p l + 1 else p l := by
    rw [← he]; simp [addBoxes]
  by_cases hj : j=k
  · subst j
    have hu := hi i
    have hv := hi k
    simp only [h.ne, ↓reduceIte] at hu hv
    have hw : q k-q i = (p k-p i)+1 := by omega
    simp only [fallPair,mem_singleton,ne_eq,h.ne,not_false_eq_true,and_self,↓reduceIte,Lpair,across,false_and,one_mul]
    rw [pos_diff q hq i k h.le,hw,prod_range_succ,mul_left_comm,Lright _ _ hd]
  · by_cases ht : i=k
    · subst i
      have hu := hi k
      have hv := hi j
      simp only [hj, ↓reduceIte] at hu hv
      have hw : p j-p k = (q j-q k)+1 := by omega
      simp only [fallPair,mem_singleton,ne_eq,hj,not_true_eq_false,not_false_eq_true,and_self,↓reduceIte,Lpair,across,one_mul,mul_one]
      rw [hw,prod_range_succ,mul_assoc,← neg_sub (pos q j) (pos q k),
        pos_diff q hq k j h.le,Lleft _ _ hd,mul_one]
    · have h₁ : q i = p i := by rw [hi,ite_eq_right ht]
      have h₂ : q j = p j := by rw [hi,ite_eq_right hj]
      simp [fallPair,hj,ht,across,Lpair,h₁,h₂]

private theorem remove_rows (p q : Rows N) (k : Fin N) (he : addBoxes p {k} = q) :
    unary (α-1) (α-1) (pos q) {k} * (∏ i, Lrow q i) =
      pos q k * ∏ i, Lrow p i := by
  subst q
  have hw : (∏ i, Lrow (addBoxes p {k}) i) =
      (∏ i, Lrow p i) * lin (p k) (k.val+1) := by
    rw [← mul_prod_erase _ _ (mem_univ k), ← mul_prod_erase _
      (Lrow p) (mem_univ k)]
    have hh : (∏ i ∈ univ.erase k, Lrow (addBoxes p {k}) i) =
        ∏ i ∈ univ.erase k, Lrow p i := by
      exact prod_congr rfl fun i hi => by simp [Lrow,addBoxes,(mem_erase.mp hi).1]
    rw [hh,show Lrow (addBoxes p {k}) k = Lrow p k * lin (p k) (k.val+1)
      by simp [Lrow,addBoxes,prod_range_succ]]
    ring
  have hh : pos (addBoxes p {k}) k - (α-1) = lin (p k) (k.val+1) := by
    simp [pos,addBoxes,lin]; ring
  rw [hw,unary,prod_singleton,base,hh]
  have hn := lin_ne (p k) (k.val+1) (by omega)
  field_simp
  linear_combination -(∏ i, Lrow p i) * hh

theorem single_branch (p q : Rows N) (k : Fin N) (hp : Monotone p)
    (hq : Monotone q) (he : addBoxes p {k} = q) :
    D q {k} * H q = pos q k * singleWeight (pos q) univ k * H p := by
  have ht : tri (fallPair α (pos q) {k}) * tri (Lpair q) =
      tri (Lpair p) * singleWeight (pos q) univ k := by
    rw [← product_across, ← tri_mul, ← tri_mul]
    unfold tri
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    split
    · exact remove_pair p q k hp hq he i j (by assumption)
    · rfl
  rw [H_split p hp,H_split q hq,D,fall,mul_mul_mul_comm,remove_rows p q k he,ht]
  ring

end
end StanleyJackNearPieri.Exchange
