import Conjectures.BalancedArrays.Norm
import Conjectures.BalancedArrays.RankOne

/-! All-height corank-one interlacing. -/
namespace BalancedArrays
noncomputable section
namespace Forbidden
open Polynomial
variable {d n k : ℕ}

theorem ends (d t : ℕ) : Ends (W d t) := by
  constructor
  · rw [coeff]
    exact_mod_cast (bpos d t 0).mpr (by simp)
  rw [deg,coeff]
  exact_mod_cast (bpos d t _).mpr (Nat.div_mul_le_self _ _)

theorem adjacent (hd : 0 < d) (n : ℕ) : Around (W d (n*d)) (W d ((n+1)*d)) := by
  apply (delayed (W d) (show 2 ≤ d+1 by omega) (ends d) (deg d) _ ((n+1)*d)).2
    (n*d) (by rw [Nat.succ_mul];omega) (by rw [Nat.succ_mul];omega)
  intro j hj
  cases j with
  | zero => omega
  | succ t =>
    refine ⟨(↑(t/d+1):ℝ),1,by positivity,one_pos,?_⟩
    intro x
    rw [W_step d t (by omega),eval_add,eval_mul,eval_C,eval_mul,eval_X,
      show t+1-1=t by omega,show t+1-(d+1)=t-d by omega, one_mul]

def Y (d n : ℕ) : ℕ → ℝ[X]
  | 0 => W d (n*d)
  | j+1 => raiseP n (Y d n j)

theorem Y_ends (d n j : ℕ) :
    Ends (Y d n j) ∧ (Y d n j).natDegree ≤ n := by
  induction j with
  | zero =>
    rw [Y]
    refine ⟨ends _ _,?_⟩
    rw [deg]
    exact (Params.d_le (d:=d+1) (r:=d) ⟨by omega,by omega⟩ n)
  | succ j ih =>
    rw [Y]
    exact ⟨ih.1.lifted ih.2,(ih.1.lift_deg ih.2).le.trans ih.2⟩

theorem Y_around (hd : 0 < d) (n j : ℕ) : Around (Y d n j) (Y d (n+1) j) := by
  induction j with
  | zero => exact adjacent hd n
  | succ j ih =>
    rw [Y,Y]
    exact ih.lifted (Y_ends _ _ _).2 (Y_ends _ _ _).2

theorem Y_coeff (d n j k : ℕ) :
    (Y d n j).coeff k = (n.descFactorial k:ℝ)^j * B d (n*d) k := by
  induction j with
  | zero => simp [Y,coeff]
  | succ j ih => rw [Y,coeff_lift,ih,pow_succ',mul_assoc]

theorem denormalize (d n : ℕ) :
    Y d n (d+1) = Polynomial.C ((n.factorial:ℝ)^d) * P n (d+1) d := by
  have h : Params (d+1) d := ⟨by omega,by omega⟩
  ext k
  rw [Y_coeff,coeff_C_mul,h.coeff]
  by_cases hk : k ≤ n
  · suffices H : (n.descFactorial k)^(d+1)*B d (n*d) k = n.factorial^d*a n (d+1) d k by
      exact_mod_cast H
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n)
    calc
      _ = (n.descFactorial k)^(d+1)*(n.factorial*B d (n*d) k) := by ring
      _ = a n (d+1) d k * ((n-k).factorial*n.descFactorial k)^(d+1) := by
        rw [← norm_id d n k hk,mul_pow]
        ring
      _ = _ := by rw [Nat.factorial_mul_descFactorial hk,pow_succ]; ring
  have hz : a n (d+1) d k = 0 := Nat.eq_zero_of_not_pos fun hpos =>
    hk (((a_pos h.dim h.cap n _).mp hpos).trans (h.d_le n))
  simp [hz,Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hk)]

theorem all (hd : 0 < d) (n : ℕ) : Around (P n (d+1) d) (P (n+1) (d+1) d) := by
  have H := Y_around hd n (d+1)
  rw [denormalize,denormalize] at H
  have h : Params (d+1) d := ⟨by omega,by omega⟩
  have hf (i : ℕ) : 0 < (i.factorial:ℝ)^d :=
    pow_pos (by exact_mod_cast Nat.factorial_pos i) _
  exact Around.cancel (hf n) (hf (n+1)) (h.regular _).ends (h.regular _).ends H

end Forbidden

theorem corank_one {d : ℕ} (hd : 0 < d) (n : ℕ) :
    Alternates n (d+1) d (D (n+1) (d+1) d) :=
  Around.conclusion ⟨by omega,by omega⟩ (Forbidden.all hd n)

theorem small {d r : ℕ} (hd : 2 ≤ d) (h : d ≤ 4) (hr : 1 ≤ r) (hr' : r ≤ d)
    (hx : d ≠ 4 ∨ r ≠ 2) (n : ℕ) : Alternates n d r (D (n+1) d r) := by
  rcases (show r = 1 ∨ r = d ∨ d = r+1 by omega) with rfl|rfl|rfl
  · exact rank_one hd n
  · exact full_rank hd n
  exact corank_one hr n

/-- All widths, all caps, no restriction on height. -/
theorem first_two {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hr' : r ≤ d) (n : ℕ) :
    Alternates n d r 2 := by
  have h : Params d r := ⟨by omega,hr'⟩
  rcases le_or_gt 4 d with hh|hh
  · exact h.first_two hh n
  exact h.take (small hd (by omega) hr hr' (by omega) n) 2

end
end BalancedArrays
