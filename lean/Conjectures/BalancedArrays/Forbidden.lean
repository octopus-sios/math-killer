import Conjectures.BalancedArrays.Binomial

/-! Separating all-full rows by Pascal's identity, for arbitrary margins. -/
namespace BalancedArrays.Forbidden
noncomputable section
open Finset
open scoped Classical
variable {d n k : ℕ}

theorem row_sum (n r : ℕ) (v : Fin d → ℤ) :
    C (n+1) r v =
    ∑ s : Row d, if weight s ≤ r then C n r (v-bits s) else 0 := by
  unfold C
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Row d)), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  change (∑ A : Matrix01 n d, if valid r v (Fin.cons s A) then 1 else 0) = _
  by_cases hs : weight s ≤ r <;> simp [valid_cons, hs]

theorem sum_all (n d : ℕ) (v : Fin (d+1) → ℤ) :
    (∑ s : Row (d+1), C n d (v-bits s)) = C (n+1) d v + C n d (v-1) := by
  let z : Row (d+1) := fun _ => true
  have he : bits z = 1 := by ext; simp [z,bits,bit]
  have hw (s : Row (d+1)) : weight s ≤ d ↔ s ≠ z := by
    constructor
    · rintro hs rfl
      simp [weight,he] at hs
    intro hs
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
    have hh : bits s i < (1:ℤ) := by
      change s i ≠ true at hi
      simp [bits,bit,hi]
    have := sum_lt_sum (s:=univ) (f:=bits s) (g:=fun _ => (1:ℤ))
      (fun i _ => (bit_bounds _).2) ⟨i,mem_univ _,hh⟩
    simp at this
    unfold weight
    omega
  rw [row_sum]
  have H : C n d (v-1) = ∑ s : Row (d+1), if s=z then C n d (v-bits s) else 0 := by
    simp [he]
  rw [H,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases hs : s=z <;> simp [hw,hs]

def allRows (n d : ℕ) (v : Fin (d+1) → ℤ) :=
  ∑ j ∈ range (n+1), n.choose j * C (n-j) d (v - fun _ : Fin (d+1) => (j:ℤ))

theorem pascal (n : ℕ) (v : Fin (d+1) → ℤ) :
    allRows (n+1) d v =
    ∑ j ∈ range (n+1), n.choose j * (C ((n-j)+1) d (v - fun _ : Fin (d+1) => (j:ℤ)) +
      C (n-j) d ((v - fun _ : Fin (d+1) => (j:ℤ))-1)) := by
  unfold allRows
  simp only [mul_add,sum_add_distrib]
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, one_mul, add_mul, sum_add_distrib]
  have he : (∑ j ∈ range (n+1), n.choose j * C (n+1-(j+1)) d (v - fun _ : Fin (d+1) => ((j+1:ℕ):ℤ))) =
      ∑ j ∈ range (n+1), n.choose j * C (n-j) d ((v - fun _ : Fin (d+1) => (j:ℤ))-1) := by
    apply sum_congr rfl
    intro j _
    rw [Nat.succ_sub_succ_eq_sub]
    congr 2
    ext
    simp
    ring
  have H : (∑ j ∈ range (n+1), n.choose j * C (n-j+1) d (v - fun _ : Fin (d+1) => (j:ℤ))) =
      ∑ j ∈ range (n+1), n.choose j * C (n+1-j) d (v - fun _ : Fin (d+1) => (j:ℤ)) := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [show n-j+1=n+1-j by omega]
  rw [he,H]
  have he' : (∑ j ∈ range (n+1), n.choose (j+1) * C (n+1-(j+1)) d (v - fun _ : Fin (d+1) => ((j+1:ℕ):ℤ))) +
      C (n+1-0) d (v - fun _ : Fin (d+1) => ((0:ℕ):ℤ)) =
      ∑ j ∈ range (n+1), n.choose j * C (n+1-j) d (v - fun _ : Fin (d+1) => (j:ℤ)) := by
    let f := fun j => n.choose j * C (n+1-j) d (v - fun _ : Fin (d+1) => (j:ℤ))
    have hh := sum_range_succ' f (n+1)
    rw [sum_range_succ] at hh
    simpa [f,Nat.choose_eq_zero_of_lt] using hh.symm
  rw [← he']
  simp only [Nat.succ_eq_add_one]
  omega

theorem separate (n d : ℕ) (v : Fin (d+1) → ℤ) :
    C n (d+1) v = allRows n d v := by
  induction n generalizing v with
  | zero =>
    have hv (r : ℕ) (A : Matrix01 0 (d+1)) : valid r v A ↔ ∀ i, column A i = v i :=
      and_iff_left (fun j => Fin.elim0 j)
    simp [allRows, C,hv,show (fun _ : Fin (d+1) => (0:ℤ)) = 0 by rfl]
  | succ n ih =>
    rw [row_sum,pascal]
    have hh (s : Row (d+1)) : weight s ≤ (↑(d+1:ℕ):ℤ) := weight_le s
    simp only [ite_eq_left (hh _),ih,allRows]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum, ← sum_all]
    congr 1
    apply sum_congr rfl
    intro s _
    rw [sub_right_comm]

theorem convolution (n d k : ℕ) (hk : k ≤ n) :
    (n.choose k)^(d+1) = ∑ j ∈ range (k+1), n.choose j * a (n-j) (d+1) d (k-j) := by
  rw [← full_count,a,separate,allRows]
  rw [← sum_subset (range_mono (Nat.succ_le_succ hk))]
  · apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    unfold a
    congr 2
    ext
    simp [Nat.cast_sub (show j ≤ k by omega)]
  intro j _ hj
  rw [mem_range] at hj
  have h₀ : C (n-j) d ((fun _ : Fin (d+1) => (k:ℤ)) - fun _ => (j:ℤ)) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    have := ((C_pos.mp h).1 0).1
    simp only [Pi.sub_apply] at this
    omega
  rw [h₀,mul_zero]

end
end BalancedArrays.Forbidden
