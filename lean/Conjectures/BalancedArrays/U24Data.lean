import Conjectures.BalancedArrays.U24Kernel
import Conjectures.BalancedArrays.U24Recurrence

/-! Generating the whole row using integer arithmetic only. -/
namespace BalancedArrays.U24

theorem baseL (n k : ℕ) : L n 0 k = a n 4 2 k := by
  have hm : margins k 0 = fun _ => (k:ℤ) := by ext; simp [margins]
  rw [L,hm]; rfl

theorem entry_ok (n k : ℕ) (hk : k+1 ≤ (n+2)/2) :
    entry (n+2) (k+1) (a (n+1) 4 2 (k+1)) (a (n+1) 4 2 k) (a n 4 2 k) =
      a (n+2) 4 2 (k+1) := by
  let l := n+2-2*(k+1)
  have he : (l:ℤ) = n+2-2*((k:ℤ)+1) := by unfold l; omega
  have h₀ : 2*(k+1)*l ≤ l*l+6*(k+1)*(k+1) := by
    nlinarith [sq_nonneg ((l:ℤ)-(k+1))]
  have h₁ : 0 < (k+1)*(l*l+6*(k+1)*(k+1)-2*(k+1)*l) := by
    apply Nat.mul_pos (by omega)
    apply Nat.sub_pos_of_lt
    nlinarith [sq_nonneg ((l:ℤ)-(k+1))]
  have H := recurrence n (↑(k+1:ℕ))
  dsimp only at H
  rw [show (↑(k+1:ℕ):ℤ)-1=k by omega] at H
  simp only [baseL] at H
  simp only [Nat.cast_succ,← he] at H
  have HH : (n+2)*(k+1)*l*a (n+1) 4 2 (k+1) + 18*(n+2)*(2*l+1)*(l+1)*a (n+1) 4 2 k +
      6*(n+2)*(n+2-1)*(k+1)*a n 4 2 k =
      6*(n+2)*(n+2-1)*(2*l+1)*a n 4 2 k +
        (k+1)*(l*l+6*(k+1)*(k+1)-2*(k+1)*l)*a (n+2) 4 2 (k+1) := by
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub h₀]
    linarith
  unfold entry
  dsimp only
  rw [HH, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ h₁]

def Enc (n : ℕ) (p : List ℕ) : Prop :=
  p.length = n/2+1 ∧ ∀ i, p.getD i 0 = a n 4 2 i

theorem off (n i : ℕ) (hi : n/2 < i) : a n 4 2 i = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  have := (a_pos (by decide : 0 < 4) (by decide : 2 ≤ 4) n i).mp h
  omega

theorem enc_zero (n : ℕ) (h : n ≤ 1) : Enc n [1] := by
  refine ⟨by simp; omega,?_⟩
  intro i
  cases i with
  | zero => simp [a_zero]
  | succ i => rw [off _ _ (by omega)]; simp [List.getD]

theorem enc_next {n : ℕ} {p q : List ℕ} (h : Enc (n+1) p) (h' : Enc n q) :
    Enc (n+2) (next (n+2) p q) := by
  refine ⟨by simp [next],?_⟩
  intro i
  cases i with
  | zero => simp [next,List.getD,a_zero]
  | succ i =>
    by_cases hi : i < (n+2)/2
    · have hget : (List.range ((n+2)/2))[i]? = some i := by
        rw [List.getElem?_eq_getElem (by rw [List.length_range]; exact hi)]
        simp
      simp only [next,List.getD,List.getElem?_cons_succ,List.getElem?_map,hget ]
      have he := entry_ok n i hi
      rw [← h.2 (i+1),← h.2 i,← h'.2 i] at he
      exact he
    rw [off _ _ (by omega)]
    have hget : (List.range ((n+2)/2))[i]? = none := by
      apply List.getElem?_eq_none
      rw [List.length_range]
      omega
    simp only [next,List.getD,List.getElem?_cons_succ,List.getElem?_map,hget]
    rfl

theorem rows_ok (n : ℕ) : Enc (n+1) (rows n).1 ∧ Enc n (rows n).2 := by
  induction n with
  | zero => exact ⟨enc_zero _ le_rfl,enc_zero _ (by decide)⟩
  | succ n ih => exact ⟨enc_next ih.1 ih.2, ih.1⟩

end BalancedArrays.U24
