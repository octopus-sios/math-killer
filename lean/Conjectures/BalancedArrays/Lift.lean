import Conjectures.BalancedArrays.Deletion

/-! Falling-factorial raiseP and induction on input roots. -/
namespace BalancedArrays
noncomputable section
open Finset Polynomial
variable {n : ℕ} {p q : ℝ[X]} {a : ℝ}

/-- Weight coefficient k by the number of injections into n places. -/
def raiseP (n : ℕ) (p : ℝ[X]) :=
  ∑ i ∈ range (n+1), C ((n.descFactorial i:ℝ) * p.coeff i) * X^i

theorem coeff_lift (n : ℕ) (p : ℝ[X]) (k : ℕ) :
    (raiseP n p).coeff k = (n.descFactorial k:ℝ) * p.coeff k := by
  simp only [raiseP,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range,Nat.lt_succ_iff]
  split
  · rfl
  · rename_i h; simp [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp h)]

theorem Ends.lift_top (hp : Ends p) (h : p.natDegree ≤ n) :
    0 < (raiseP n p).coeff p.natDegree := by
  rw [coeff_lift]
  exact mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr h) hp.top

theorem Ends.lift_deg (hp : Ends p) (h : p.natDegree ≤ n) :
    (raiseP n p).natDegree = p.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (hp.lift_top h).ne'
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_lift, coeff_eq_zero_of_natDegree_lt hi,mul_zero]

theorem Ends.lifted (hp : Ends p) (h : p.natDegree ≤ n) : Ends (raiseP n p) := by
  constructor
  · simpa [coeff_lift] using hp.start
  rw [hp.lift_deg h]
  exact hp.lift_top h

theorem lift_mul (n : ℕ) (p : ℝ[X]) (a : ℝ) :
    raiseP (n+1) ((X-C (-a))*p) =
    C a * raiseP (n+1) p + C (n+1:ℝ) * (X * raiseP n p) := by
  ext i
  cases i with
  | zero => rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_lift, coeff_lift, sub_mul, coeff_sub,coeff_C_mul]; simp [coeff_zero_eq_eval_zero]
  | succ k =>
    rw [coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul,coeff_lift,coeff_lift,coeff_lift,
      sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,Nat.succ_descFactorial_succ]
    push_cast
    ring

theorem lift_step (n : ℕ) (p : ℝ[X]) :
    C (n+1:ℝ) * raiseP n p =
      C (n+1:ℝ) * raiseP (n+1) p - X * (raiseP (n+1) p).derivative := by
  ext i
  have H (i : ℕ) : ((n:ℝ)+1)*n.descFactorial i =
      (n+1:ℝ)*(n+1:ℕ).descFactorial i - i*(↑((n+1).descFactorial i):ℝ) := by
    have hh := Nat.succ_descFactorial_succ n i
    rw [Nat.descFactorial_succ] at hh
    by_cases hi : i ≤ n+1
    · have h' := (Nat.cast_inj (R:=ℝ)).mpr hh
      push_cast [Nat.cast_sub hi] at h'
      linarith
    have h₀ := Nat.descFactorial_eq_zero_iff_lt.mpr (show n < i by omega)
    simp [h₀,Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hi)]
  cases i with
  | zero =>
    simp [coeff_sub,coeff_lift]
  | succ i =>
    rw [coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_mul,coeff_derivative,coeff_lift,coeff_lift]
    have h' := H (i+1)
    push_cast at h'
    linear_combination p.coeff (i+1) * h'

theorem lift_induct (n : ℕ) (h : Rooted p) (hp : p.natDegree ≤ n+1) :
    Rooted (raiseP (n+1) p) := by
  induction p using (measure (fun p : ℝ[X] => p.natDegree)).wf.induction with
  | h p ih =>
    obtain ⟨he,u,hu⟩ := h
    have h₀ := he.lifted hp
    have hd := he.lift_deg hp
    refine ⟨h₀,?_⟩
    by_cases hm : p.natDegree = 0
    · exact ⟨fun _ => 1,h₀.full (by simp) (by simp [hd,hm]) (by simp [hd,hm])⟩
    have ha : 0 < p.natDegree := by omega
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot (-u 0) from hu.root 0 ha)
    obtain ⟨hq',hdq,_⟩ := he.remove hu ha hq
    have hh : q.natDegree ≤ n+1 := by omega
    obtain ⟨H,v,hv⟩ := ih q (show q.natDegree < p.natDegree by omega) hq' hh
    have H' := hq'.1.lift_deg hh
    have hf : Faces (raiseP (n+1) q) (raiseP (n+1) p) v := by
      intro i hi
      have hh := congrArg (eval (-v i)) (lift_step n q)
      simp only [eval_sub,eval_mul,eval_C,eval_X,hv.root i hi,mul_zero,zero_sub,neg_mul,
        neg_neg] at hh
      rw [hq,lift_mul,eval_add,eval_mul,eval_C,hv.root i hi,mul_zero,zero_add,eval_mul,
        eval_C,eval_mul,eval_X,pow_succ]
      have hp' := mul_pos (sq_pos_of_pos (hv.pos i hi)) (H.deriv_sign hv hi)
      linarith [congrArg (fun z => (-1:ℝ)^i * v i * z) hh]
    obtain ⟨w,hw,_⟩ := next_roots H h₀ hv (by omega) hf
    exact ⟨w,hw⟩

end
end BalancedArrays
