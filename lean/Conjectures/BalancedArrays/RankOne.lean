import Conjectures.BalancedArrays.Delay
import Conjectures.BalancedArrays.Single

/-! All-height cap-one interlacing. -/
namespace BalancedArrays
noncomputable section
namespace Single
open Polynomial Finset
variable {d n k : ℕ}

def W (d s n : ℕ) :=
  ∑ i ∈ range (n/d+1), Polynomial.C ((i.factorial:ℝ)^s * a n d 1 i) * X^i

theorem coeff (hd : 0 < d) (s n i : ℕ) :
    (W d s n).coeff i = (i.factorial:ℝ)^s * a n d 1 i := by
  simp only [W,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range,Nat.lt_succ_iff]
  split
  · rfl
  · rename_i hn
    have hz : a n d 1 i = 0 := Nat.eq_zero_of_not_pos fun h => hn
      (by simpa using (a_pos hd hd n i).mp h)
    simp [hz]

theorem pos (hd : 0 < d) (s n i : ℕ) (hi : i ≤ n/d) : 0 < (W d s n).coeff i := by
  have ha := (a_pos hd hd n i).mpr (by simpa)
  have := Nat.factorial_pos i
  rw [coeff hd]
  positivity

theorem deg (hd : 0 < d) (s n : ℕ) : (W d s n).natDegree = n/d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (pos hd _ _ _ le_rfl).ne'
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp only [W,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range,Nat.lt_succ_iff,
    ite_eq_right (not_le.mpr hi)]

theorem ends (hd : 0 < d) (s n : ℕ) : Ends (W d s n) := by
  constructor
  · exact pos hd _ _ _ (Nat.zero_le _)
  rw [deg hd]
  exact pos hd _ _ _ le_rfl

theorem fact_coeff (hd : 0 < d) (n i : ℕ) :
    (i.factorial:ℝ)*(W d (d-1) n).coeff i = n.descFactorial (d*i) := by
  rw [coeff hd, ← mul_assoc, ← pow_succ',Nat.sub_add_cancel hd]
  exact_mod_cast formula d n i

theorem desc_diff (n k : ℕ) :
    (n+1:ℕ).descFactorial (k+1) = n.descFactorial (k+1) + (k+1) * n.descFactorial k := by
  rw [Nat.succ_descFactorial_succ,Nat.descFactorial_succ,← add_mul]
  rcases le_or_gt k n with h|h
  · rw [show n-k+(k+1)=n+1 by omega]
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]

theorem desc_split (n i j : ℕ) (_hi : i ≤ n) :
    n.descFactorial (i+j) = n.descFactorial i * (n-i).descFactorial j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,Nat.descFactorial_succ,ih,Nat.descFactorial_succ (n-i),mul_left_comm,
      Nat.sub_sub]

theorem recurrence (hd : 0 < d) (hn : d ≤ n) :
    W d (d-1) n = W d (d-1) (n-1) +
      Polynomial.C ((d:ℝ)*(n-1:ℕ).descFactorial (d-1)) * (X * W d (d-1) (n-d)) := by
  ext i
  rw [coeff_add,coeff_C_mul]
  cases i with
  | zero =>
    simp [coeff hd,a_zero]
  | succ k =>
    rw [coeff_X_mul]
    apply mul_left_cancel₀ (show ((k+1:ℕ).factorial:ℝ) ≠ 0 by exact_mod_cast (Nat.factorial_pos _).ne')
    rw [mul_add,fact_coeff hd,fact_coeff hd,Nat.factorial_succ k,Nat.cast_mul]
    have H := desc_diff (n-1) (d-1+d*k)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n),show d-1+d*k+1=d*(k+1) by rw [Nat.mul_succ]; omega,
      desc_split (n-1) (d-1) (d*k) (by omega),show n-1-(d-1)=n-d by omega] at H
    rw [H]
    push_cast
    linear_combination -(k+1:ℝ)*d*(↑((n-1).descFactorial (d-1)):ℝ) * fact_coeff hd (n-d) k

theorem lower (hd : 0 < d) (s n : ℕ) :
    divideFact (W d (s+1) n) =
      Polynomial.C ((n/d).factorial:ℝ) * W d s n := by
  ext i
  apply mul_left_cancel₀ (show (i.factorial:ℝ) ≠ 0 by exact_mod_cast (Nat.factorial_pos _).ne')
  rw [(ends hd (s+1) n).div_coeff,deg hd,coeff_C_mul,coeff hd,coeff hd,pow_succ]
  ring

theorem seed (hd : 2 ≤ d) (n : ℕ) :
    Around (W d (d-1) n) (W d (d-1) (n+1)) := by
  have hd' : 0 < d := by omega
  apply (delayed (W d (d-1)) hd (ends hd' _) (deg hd' _) _ (n+1)).2 n (by omega) (by omega)
  intro j hj
  have hh := Nat.descFactorial_pos.mpr (show d-1 ≤ j-1 by omega)
  refine ⟨1,(d:ℝ)*(↑((j-1).descFactorial (d-1)):ℝ),one_pos,by positivity,?_⟩
  intro x
  rw [recurrence hd' hj,eval_add,eval_mul,eval_C,eval_mul,eval_X]
  ring

theorem all (hd : 2 ≤ d) (n : ℕ) :
    Around (P n d 1) (P (n+1) d 1) := by
  have hd' : 0 < d := by omega
  have he (j) : W d 0 j = P j d 1 := by simp [W,P,D]
  rw [← he,← he]
  apply Nat.decreasingInduction' (P:=fun s => Around (W d s n) (W d s (n+1)))
    (n:=d-1) _ (Nat.zero_le _) (seed hd n)
  intro s _ _ ih
  have h := ih.divide
  rw [lower hd',lower hd'] at h
  exact Around.cancel (by exact_mod_cast Nat.factorial_pos _)
    (by exact_mod_cast Nat.factorial_pos _) (ends hd' _ _) (ends hd' _ _) h

end Single

theorem Around.conclusion {n d r : ℕ} (h : Params d r)
    (H : Around (P n d r) (P (n+1) d r)) : Alternates n d r (D (n+1) d r) := by
  unfold Alternates
  dsimp only
  rw [min_eq_right (h.d_succ n).1,min_self,← h.deg,← h.deg]
  exact H.lists_all

theorem rank_one {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Alternates n d 1 (D (n+1) d 1) :=
  Around.conclusion ⟨by omega,by omega⟩ (Single.all hd n)

end
end BalancedArrays
