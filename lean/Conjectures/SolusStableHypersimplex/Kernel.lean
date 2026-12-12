import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-!
The transfer kernel, over formal series with **matrix** coefficients.
Degree m of the (i,j) entry means a pair of gaps a,b with a+b=m,
i+b=j+a. The operator D marks one unit of degree. No logarithms,
analytic convergence or degree bound for Ehrhart numerators is needed.
-/

noncomputable section
namespace SolusStableHypersimplex.Transfer

open PowerSeries Finset
abbrev Site (d : ℕ) := Fin (d+1)
abbrev Mat (d : ℕ) := Matrix (Site d) (Site d) ℤ

variable {d : ℕ}

def inner (i : Site d) := 0 < i.val ∧ i.val < d
instance (i : Site d) : Decidable (inner i) := by unfold inner; infer_instance

def fits (m i j : ℕ) := i ≤ j + m ∧ j ≤ i + m ∧ (i+m)%2 = j%2
instance (m i j : ℕ) : Decidable (fits m i j) := by unfold fits; infer_instance

def M (d : ℕ) : (Mat d)⟦X⟧ :=
  mk fun m => Matrix.of fun i j => if fits m i j then 1 else 0

def E (d : ℕ) : Mat d := Matrix.diagonal fun i => if inner i then 1 else 0

def A (d : ℕ) : Mat d :=
  Matrix.of fun i j =>
    (if h : 0 < i.val then if (⟨i.val-1, by omega⟩ : Site d) = j then 1 else 0 else 0) +
    (if h : i.val < d then if (⟨i.val+1, by omega⟩ : Site d) = j then 1 else 0 else 0)

def Z (d : ℕ) : (Mat d)⟦X⟧ := X * (X * C (E d))

def Q (d : ℕ) : (Mat d)⟦X⟧ := 1 - X * C (A d) + Z d

theorem entry (m : ℕ) (i j : Site d) :
    coeff m (M d) i j = if fits m i j then 1 else 0 := by
  simp only [M,coeff_mk,Matrix.of_apply]

theorem E_mul (N : Mat d) (i j : Site d) :
    (E d * N) i j = if inner i then N i j else 0 := by
  simp [E, Matrix.diagonal_mul, ite_mul]

private theorem A_mul (N : Mat d) (i j : Site d) :
    (A d * N) i j =
      (if h : 0 < i.val then N ⟨i.val-1, by omega⟩ j else 0) +
      (if h : i.val < d then N ⟨i.val+1, by omega⟩ j else 0) := by
  unfold A
  by_cases a : 0 < i.val <;> by_cases b : i.val < d <;>
    simp only [Matrix.mul_apply,Matrix.of_apply,a,b,dite_true,dite_false] <;> simp [add_mul,sum_add_distrib,ite_mul]

private theorem M_zero : coeff 0 (M d) = 1 := by
  ext i j
  rw [entry,Matrix.one_apply]
  simp only [fits, Fin.ext_iff]
  split <;> split <;> omega

private theorem M_one : coeff 1 (M d) = A d * coeff 0 (M d) := by
  ext i j
  rw [A_mul]
  split <;> split <;> simp only [entry,fits] <;> split_ifs <;> omega

set_option maxHeartbeats 600000 in
private theorem M_two (hd : 0 < d) (m : ℕ) :
    coeff (m+2) (M d) + E d * coeff m (M d) = A d * coeff (m+1) (M d) := by
  ext i j
  rw [Matrix.add_apply,E_mul,A_mul]
  by_cases a : 0 < i.val <;> by_cases b : i.val < d <;>
    simp only [entry,inner,a,b,dite_true,dite_false,ite_true,ite_false,
      true_and,false_and,fits] <;> split_ifs <;> omega

theorem inverse (hd : 0 < d) : Q d * M d = 1 := by
  unfold Q Z
  rw [add_mul,sub_mul,one_mul,mul_assoc,mul_assoc,mul_assoc]
  apply PowerSeries.ext
  rintro (_|_|m)
  · simp only [map_add,map_sub,coeff_zero_X_mul,M_zero,coeff_zero_one,sub_zero,add_zero]
  · simp only [map_add,map_sub,coeff_succ_X_mul,coeff_zero_X_mul,coeff_C_mul,
      coeff_one]
    rw [M_one]; simp
  · simp only [map_add,map_sub,coeff_succ_X_mul,coeff_C_mul,coeff_one,
      Nat.succ_ne_zero,ite_false]
    rw [← M_two hd m]; abel

def D {R : Type} [Ring R] (p : R⟦X⟧) : R⟦X⟧ :=
  mk fun m => m • coeff m p

theorem mark {R : Type} [Ring R] (p : R⟦X⟧) (m : ℕ) :
    coeff m (D p) = m • coeff m p := coeff_mk _ _

private theorem leibniz {R : Type} [Ring R] (p q : R⟦X⟧) :
    D (p*q) = D p * q + p * D q := by
  apply PowerSeries.ext; intro m
  rw [mark, coeff_mul, Finset.smul_sum,map_add,coeff_mul,coeff_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro ij hij
  rw [mark,mark,smul_mul_assoc,mul_smul_comm,← add_smul,mem_antidiagonal.mp hij]

private theorem DQ : D (Q d) + (1 - Z d) = Q d := by
  apply PowerSeries.ext
  rintro (_|_|_|m) <;>
    simp only [map_add,map_sub,mark,Q,Z,coeff_one,coeff_succ_X_mul,coeff_zero_X_mul,coeff_C,Nat.succ_ne_zero,ite_false,ite_true] <;> norm_num [two_mul]

private theorem DM (hd : 0 < d) :
    D (M d) = M d * ((1-Z d) * M d - 1) := by
  have u : IsUnit (Q d) := by
    rw [isUnit_iff_constantCoeff]
    simp [Q,Z]
  have h : D (Q d * M d) = 0 := by
    rw [inverse hd]
    apply PowerSeries.ext; intro n
    rw [mark,coeff_one]; split <;> simp_all
  rw [leibniz, ← sub_eq_of_eq_add DQ.symm, sub_mul, inverse hd] at h
  apply u.mul_left_cancel
  rw [← mul_assoc, inverse hd, one_mul]
  rw [add_eq_zero_iff_eq_neg'] at h
  rw [h, neg_sub]

def W (d : ℕ) (strict : Bool) : (Mat d)⟦X⟧ := if strict then Z d else 1

def T (d : ℕ) (strict : Bool) := W d strict * M d

theorem DT (hd : 0 < d) (s : Bool) :
    D (T d s) = T d s * ((1-Z d) * M d + (if s then 1 else -1)) := by
  have dw : D (Z d) = Z d + Z d := by
    apply PowerSeries.ext
    rintro (_|_|_|m) <;>
      simp only [map_add,mark,Z,coeff_succ_X_mul,coeff_zero_X_mul,coeff_C,Nat.succ_ne_zero,ite_false,ite_true,smul_zero] <;> norm_num [two_mul]
  cases s
  · simpa [T,W, sub_eq_add_neg] using DM hd
  · simp only [T,W,ite_true,leibniz,dw,DM hd]
    noncomm_ring

end SolusStableHypersimplex.Transfer
