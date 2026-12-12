import Conjectures.BalancedArrays.Binomial

/-! Flatten the corank-one recurrence into individual positive steps.
Here d is the cap and the width is d+1. -/
namespace BalancedArrays.Forbidden
noncomputable section
open Finset Polynomial
variable {d n k : ℕ}

def B (d : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k=0 then 1 else 0
  | t+1, 0 => (t/d+1)*B d t 0
  | t+1, k+1 => (t/d+1)*B d t (k+1) + if d ≤ t then B d (t-d) k else 0
termination_by t _ => t

theorem bpos (d t k : ℕ) : 0 < B d t k ↔ k*(d+1) ≤ t := by
  induction t using Nat.strong_induction_on generalizing k with
  | h t ih =>
    cases t with
    | zero => by_cases h : k=0 <;> simp [B,h]
    | succ t =>
      cases k with
      | zero => simpa [B] using (ih t t.lt_succ_self 0).mpr (by simp)
      | succ k =>
        rw [B, Nat.add_mul k 1, one_mul]
        have h₁ := ih t (by omega) (k+1)
        have h₂ := ih (t-d) (by omega) k
        rw [Nat.add_mul,one_mul] at h₁
        by_cases ht : d ≤ t
        · rw [ite_eq_left ht]
          constructor
          · intro ht'
            by_cases h : 0 < B d t (k+1)
            · have := h₁.mp h; omega
            rw [Nat.eq_zero_of_not_pos h, mul_zero,zero_add] at ht'
            omega
          intro h
          have := h₂.mpr (by omega)
          omega
        rw [ite_eq_right ht,Nat.eq_zero_of_not_pos (h₁.not.mpr (by omega)),mul_zero]
        omega

def W (d t : ℕ) :=
  ∑ k ∈ range (t/(d+1)+1), Polynomial.C (B d t k:ℝ) * X^k

theorem coeff (d t k : ℕ) : (W d t).coeff k = (B d t k:ℝ) := by
  simp only [W,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range,Nat.lt_succ_iff]
  split
  · rfl
  · rename_i h
    rw [Nat.eq_zero_of_not_pos ((bpos d t k).not.mpr
      (fun hh => h ((Nat.le_div_iff_mul_le (by omega)).mpr hh))),Nat.cast_zero]

theorem deg (d t : ℕ) : (W d t).natDegree = t/(d+1) := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [W,finsetSum_coeff,not_le.mpr hi]
  rw [coeff]
  exact_mod_cast ((bpos d t _).mpr (Nat.div_mul_le_self _ _)).ne'

theorem W_step (d t : ℕ) (ht : d ≤ t) :
    W d (t+1) = Polynomial.C (↑(t/d+1):ℝ)*W d t + X * W d (t-d) := by
  ext i
  rw [coeff_add,coeff_C_mul,coeff,coeff]
  cases i with
  | zero => rw [B,coeff_X_mul_zero,add_zero,Nat.cast_mul]
  | succ k =>
    rw [B,ite_eq_left ht,coeff_X_mul,coeff,Nat.cast_add,Nat.cast_mul]

/-- At fixed deficit l = n-k, transform the convolution by reversed
falling-factorial weights. This avoids formal power series. -/
def F (d h l k : ℕ) :=
  ∑ j ∈ range (k+1), k.descFactorial j * B d ((l+j)*d+h) j

theorem block (d h l j : ℕ) (hh : h < d) :
    B d ((l+j)*d+(h+1)) (j+1) =
      (l+j+1)*B d ((l+j)*d+h) (j+1) +
        (if l+j = 0 then 0 else B d ((l+j-1)*d+h) j) := by
  have he : ((l+j)*d+h)/d = l+j := by
    rw [Nat.mul_comm _ d, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt hh, add_zero]
  rw [← Nat.add_assoc,B,he]
  by_cases hn : l+j = 0
  · simp [hn,not_le.mpr hh]
  have hx : (l+j)*d+h = (l+j-1)*d+h+d := by
    have H := congrArg (fun x => x*d) (show l+j-1+1=l+j by omega)
    nlinarith
  rw [ite_eq_right hn, ite_eq_left (show d ≤ (l+j)*d+h by omega),
    show (l+j)*d+h-d = (l+j-1)*d+h by omega]

theorem advance (d h l k : ℕ) (hh : h < d) :
    F d (h+1) l k = (l+k+1)*F d h l k := by
  let G := fun j => k.descFactorial j * B d ((l+j)*d+h) j
  have H (j : ℕ) (_hj : j ≤ k) :
      k.descFactorial (j+1) * B d ((l+(j+1))*d+(h+1)) (j+1) =
      (l+(j+1)+1)*G (j+1) + (k-j)*G j := by
    rw [show l+(j+1)=l+1+j by omega,block d h (l+1) j hh]
    rw [ite_eq_right (by omega),show l+1+j-1=l+j by omega]
    unfold G
    rw [show l+1+j=l+(j+1) by omega,Nat.descFactorial_succ]
    ring
  have h0 : k.descFactorial 0*B d ((l+0)*d+(h+1)) 0 = (l+0+1)*G 0 := by
    have he : (l*d+h)/d=l := by
      rw [Nat.mul_comm _ d, Nat.mul_add_div (by omega : 0 < d),Nat.div_eq_of_lt hh,add_zero]
    simp [G,B,he,← Nat.add_assoc]
  have eq : F d (h+1) l k =
      ∑ j ∈ range (k+1), (l+j+1)*G j + ∑ j ∈ range (k+1), (k-j)*G j := by
    unfold F
    rw [sum_range_succ',h0,sum_range_succ (fun j => (k-j)*G j),
      sum_range_succ' (fun j => (l+j+1)*G j)]
    rw [show (∑ j ∈ range k, k.descFactorial (j+1)*B d ((l+(j+1))*d+(h+1)) (j+1)) =
      ∑ j ∈ range k, ((l+(j+1)+1)*G (j+1) + (k-j)*G j) from
        sum_congr rfl fun j hj => H j (mem_range.mp hj).le]
    rw [sum_add_distrib,Nat.sub_self,zero_mul,add_zero]
    omega
  rw [eq,← sum_add_distrib]
  unfold F
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← add_mul,show l+j+1+(k-j)=l+k+1 by simp at hj;omega]

theorem transform (d l k : ℕ) :
    F d 0 l k = ((l+k : ℕ).descFactorial l)^d := by
  induction l with
  | zero =>
    unfold F
    rw [sum_eq_single 0]
    · simp [B]
    · intro j _ hj
      have hh : B d (j*d) j = 0 := Nat.eq_zero_of_not_pos ((bpos _ _ _).not.mpr (by rw [Nat.mul_succ]; omega))
      simp [hh]
    simp
  | succ l ih =>
    have H (h : ℕ) (hh : h ≤ d) : F d h l k = (l+k+1)^h * F d 0 l k := by
      induction h with
      | zero => simp
      | succ h ih =>
        rw [advance _ _ _ _ hh, ih (by omega),pow_succ',mul_assoc]
    have he : F d 0 (l+1) k = F d d l k := by
      unfold F
      apply sum_congr rfl
      intro j _
      rw [show (l+1+j)*d+0=(l+j)*d+d by ring]
    rw [he,H d le_rfl,ih,show l+1+k=l+k+1 by omega,Nat.succ_descFactorial_succ,mul_pow]

end
end BalancedArrays.Forbidden
