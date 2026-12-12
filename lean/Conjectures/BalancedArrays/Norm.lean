import Conjectures.BalancedArrays.Forbidden
import Conjectures.BalancedArrays.Blocks

/-! Identification of the delayed recurrence by triangular inversion. -/
namespace BalancedArrays.Forbidden
noncomputable section
open Finset
variable {d n k : ℕ}

private theorem desc_eq {j : ℕ} (hj : j ≤ n) :
    n.descFactorial (n-j) = n.choose j * (n-j).factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hj, mul_comm]

private theorem sums_eq (d n k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ range (k+1), n.choose j * a (n-j) (d+1) d (k-j) *
      (n-k).factorial^(d+1) * k.factorial) =
    ∑ j ∈ range (k+1), n.factorial * (k.descFactorial (k-j) * B d ((n-j)*d) (k-j)) := by
  rw [← sum_mul,← sum_mul,← convolution n d k hk,← mul_sum]
  have H : (∑ j ∈ range (k+1), k.descFactorial (k-j) * B d ((n-j)*d) (k-j)) =
      F d 0 (n-k) k := by
    unfold F
    rw [← sum_range_reflect
      (fun j => k.descFactorial j * B d ((n-k+j)*d+0) j) (k+1)]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [show k+1-1-j=k-j by omega, show n-k+(k-j)=n-j by omega, add_zero]
  rw [H,transform,Nat.sub_add_cancel hk,desc_eq hk,← mul_pow,pow_succ]
  have hu : n.choose k * (n-k).factorial * k.factorial = n.factorial := by
    rw [mul_right_comm,Nat.choose_mul_factorial_mul_factorial hk]
  rw [mul_assoc,hu,mul_comm]

/-- At time nd the recurrence gives the exact normalized array coefficient.
All identities through here hold over naturals without division. -/
theorem norm_id (d n k : ℕ) (hk : k ≤ n) :
    a n (d+1) d k * (n-k).factorial^(d+1) = n.factorial * B d (n*d) k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    let L := fun j => n.choose j * a (n-j) (d+1) d (k-j) * (n-k).factorial^(d+1) * k.factorial
    let R := fun j => n.factorial * (k.descFactorial (k-j) * B d ((n-j)*d) (k-j))
    have ht : (∑ j ∈ range k, L (j+1)) = ∑ j ∈ range k, R (j+1) := by
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      have hh := ih (n-(j+1)) (by omega) (k-(j+1)) (by omega)
      rw [show n-(j+1)-(k-(j+1))=n-k by omega] at hh
      have hf := Nat.choose_mul_factorial_mul_factorial (show j+1 ≤ n by omega)
      have hd := Nat.factorial_mul_descFactorial (show k-(j+1) ≤ k by omega)
      rw [Nat.sub_sub_self (show j+1 ≤ k by omega)] at hd
      unfold L R
      calc
        _ = n.choose (j+1) * (a (n-(j+1)) (d+1) d (k-(j+1)) * (n-k).factorial^(d+1)) *
            k.factorial := by ring
        _ = _ := by
          rw [hh,← hd]
          conv_rhs => lhs; rw [← hf]
          ring
    have H : (∑ j ∈ range (k+1), L j) = ∑ j ∈ range (k+1), R j := sums_eq d n k hk
    rw [sum_range_succ', sum_range_succ' R, ht] at H
    have H₀ := Nat.add_left_cancel H
    have hf : k.descFactorial k = k.factorial := by
      simpa using Nat.factorial_mul_descFactorial (le_refl k)
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k)
    simpa [L,R,hf,mul_assoc,mul_comm,mul_left_comm] using H₀

end
end BalancedArrays.Forbidden
