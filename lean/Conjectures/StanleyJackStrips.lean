import Conjectures.StanleyJackTwoStep

/-! Exact two-step reduction for *any* vertical strip.
It is unnecessary to prefilter the last boxes for removability:
an invalid intermediate diagram automatically gives zero. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section

variable {N : ℕ}

theorem strip_add (p : Rows N) (s : Finset (Fin N)) (i : ℕ) (hs : s.card = i) :
    strip p (addBoxes p s) i = U p s := by
  unfold strip
  rw [sum_eq_single s]
  · simp [hs]
  · intro t _ ht
    simp [show addBoxes p t ≠ addBoxes p s from fun he => ht (add_injective p he)]
  · simp

theorem two_sum (p q : Rows N) (i : ℕ) :
    two p q i = ∑ t : Fin N,
      if addBoxes (removeBoxes q {t}) {t} = q ∧ Monotone (removeBoxes q {t}) then
        strip p (removeBoxes q {t}) i * U (removeBoxes q {t}) {t} else 0 := by
  let G (s : Finset (Fin N)) :=
    if addBoxes (removeBoxes q s) s = q ∧ Monotone (removeBoxes q s) then
      strip p (removeBoxes q s) i * U (removeBoxes q s) s else 0
  have he : two p q i = ∑ s ∈ univ.filter (fun s : Finset (Fin N) => s.card=1), G s := by
    rw [sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : s.card=1 <;> simp [h,G]
  rw [he]
  symm
  refine sum_bij (fun t _ => {t}) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t _; simp
  · intro i _ j _ h; simpa using h
  · intro s hs
    obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_filter.mp hs).2
    exact ⟨i,mem_univ _,rfl⟩

private theorem omit_last (p : Rows N) (s : Finset (Fin N)) (t : Fin N) (ht : t ∈ s) :
    addBoxes (addBoxes p (s.erase t)) {t} = addBoxes p s := by
  funext i
  by_cases h : i=t
  · subst i; simp [addBoxes,ht]
  · simp [addBoxes,h]

theorem two_add (p : Rows N) (hp : Monotone p) (s : Finset (Fin N)) (i : ℕ)
    (hs : s.card=i+1) :
    two p (addBoxes p s) i =
      ∑ t ∈ s, U p (s.erase t) * U (addBoxes p (s.erase t)) {t} := by
  rw [two_sum]
  let G (t : Fin N) := U p (s.erase t) * U (addBoxes p (s.erase t)) {t}
  have hw : (∑ t ∈ s, G t) = ∑ t, if t ∈ s then G t else 0 := by
    rw [sum_ite_mem, univ_inter]
  change _ = ∑ t ∈ s, G t
  rw [hw]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t ∈ s
  · have he := omit_last p s t ht
    have hr : removeBoxes (addBoxes p s) {t} = addBoxes p (s.erase t) := by
      conv_lhs => rw [← he]
      rw [remove_add]
    have hc : (s.erase t).card = i := by rw [card_erase_of_mem ht,hs]; omega
    rw [hr,strip_add p _ i hc,ite_eq_left ht]
    unfold G
    by_cases h : Monotone (addBoxes p (s.erase t))
    · rw [ite_eq_left ⟨he,h⟩]
    · have hz : U p (s.erase t)=0 := by
        by_contra hn
        exact h (up_legal p _ hp hn)
      simp [hz]
  · rw [ite_eq_right ht]
    split
    · rename_i h
      have hz : strip p (removeBoxes (addBoxes p s) {t}) i = 0 := by
        refine sum_eq_zero fun u _ => ?_
        split
        · rename_i h'
          have he := h.1
          rw [← h'.2] at he
          have := congrFun he t
          simp [addBoxes,ht] at this
          split at this <;> omega
        · rfl
      rw [hz,zero_mul]
    · rfl

/-- Interaction with another selected row. -/
def interact (x : Point N) (t j : Fin N) := f α (α-1) (x t-x j)
def ratioTerm (x : Point N) (s : Finset (Fin N)) (t : Fin N) :=
  ∏ j ∈ s.erase t, interact x t j

private def extraPair (x : Point N) (s : Finset (Fin N)) (t i j : Fin N) :=
  if i=t ∧ j ∈ s.erase t then interact x t j else 1

private theorem interaction_product (x : Point N) (s : Finset (Fin N)) (t : Fin N) :
    tri (fun i j => extraPair x s t i j * extraPair x s t j i) = ratioTerm x s t := by
  have hd : ∀ i, extraPair x s t i i = 1 := by
    intro i; by_cases h : i=t <;> simp [extraPair,h]
  rw [tri_both _ hd,prod_eq_single t]
  · simp only [extraPair,true_and,← prod_filter,filter_mem_eq_inter,univ_inter,ratioTerm]
  · intro i _ h; simp [extraPair,h]
  · simp

private theorem interaction_local (x : Point N) (s : Finset (Fin N)) (t : Fin N)
    (ht : t ∈ s) (i j : Fin N) (h : i < j) :
    risePair α x (s.erase t) i j * risePair α (shift α x (s.erase t)) {t} i j =
      risePair α x s i j * (extraPair x s t i j * extraPair x s t j i) := by
  have he : f α (α-1) (x j+α-x i) = f α (α-1) (x i-x j) := by
    rw [show x j+α-x i = α-(x i-x j) by ring,reflect_f]
  by_cases hi : i=t
  · subst i
    by_cases hj : j ∈ s <;>
      simp [risePair,shift,extraPair,interact,h.ne,h.ne.symm,ht,hj,he]
  by_cases hj : j=t
  · subst j
    by_cases hu : i ∈ s <;> simp [risePair,extraPair,interact,hi,hu,ht]
  simp [risePair,extraPair,hi,hj]

theorem ratio_eq (p : Rows N) (s : Finset (Fin N)) (t : Fin N) (ht : t ∈ s) :
    U p (s.erase t) * U (addBoxes p (s.erase t)) {t} =
      U p s * ratioTerm (pos p) s t := by
  rw [← interaction_product]
  unfold U rise
  rw [pos_add,← tri_mul,← tri_mul]
  unfold tri
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  split
  · exact interaction_local _ _ _ ht _ _ (by assumption)
  · rfl

theorem strip_formula (p : Rows N) (hp : Monotone p) (s : Finset (Fin N))
    (i : ℕ) (hs : s.card=i+1) :
    two p (addBoxes p s) i = U p s * ∑ t ∈ s, ratioTerm (pos p) s t := by
  rw [two_add p hp s i hs, mul_sum]
  exact sum_congr rfl (ratio_eq p s)

end
end StanleyJackNearPieri.Exchange
