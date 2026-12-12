import Conjectures.RamseyMultiplicityTensor.Core

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

variable {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]

def ten (a : G → ℝ) (b : D → ℝ) (x : G × D) : ℝ := a x.1 * b x.2

theorem Aten (a : G → ℝ) (b : D → ℝ) : A (ten a b) = A a * A b := by
  rw [prodA]; simp only [ten, Amul, Amul']

theorem Kten (a b c d e f : G → ℝ) (i j k l m n : D → ℝ) :
    K (ten a i) (ten b j) (ten c k) (ten d l) (ten e m) (ten f n) =
    K a b c d e f * K i j k l m n := by
  unfold K
  rw [← Aten]
  apply Acongr; intro x
  unfold ten
  rw [← Aten]
  apply Acongr; intro y
  unfold ten
  rw [← Aten]
  apply Acongr; intro z
  simp only [ten, Prod.fst_sub, Prod.snd_sub]; ring

theorem Sym.ten {a : G → ℝ} {b : D → ℝ} (ha : Sym a) (hb : Sym b) : Sym (ten a b) :=
  fun x => by simp only [RamseyTensor.ten, Prod.fst_neg, Prod.snd_neg, ha _, hb _]

theorem uten : (U : G × D → ℝ) = ten U U := by funext; simp [U,ten]

theorem paw (f : G → ℝ) : K f f f f U U = A f * K f f U f U U := by
  unfold K U
  simp only [mul_one, Ac]
  simp only [← Amul]
  apply Acongr; intro x; apply Acongr; intro y; rw [Amul', Amul]; ring

theorem two (f : G → ℝ) : K f f U U U U = (A f)^2 := by
  simp only [K, U, mul_one, Ac, Amul, Amul']; ring

theorem matchPair (f : G → ℝ) : K f U U U U f = (A f)^2 := by
  have t (y : G) : A (fun z => f (y-z)) = A f := by
    unfold A
    congr 1
    exact Equiv.sum_comp (Equiv.subLeft y) f
  simp only [K, U, mul_one, Amul, t, Ac, Amul']; ring

theorem ones : K (G := G) U U U U U U = 1 := by simp [K, U, Ac]

abbrev Z := Fin 3
def sig (i : Z) : ℝ := if i = 0 then 1 else -1
def pt (i : Z) : ℝ := if i = 0 then 1 else 0
theorem ss : Sym sig := by intro i; simp [sig]
theorem ps : Sym pt := by intro i; simp [pt]

theorem Asig : A sig = -1/3 := by norm_num [A, Fin.sum_univ_three, sig]
theorem Apt : A pt = 1/3 := by norm_num [A, Fin.sum_univ_three, pt]
theorem z0 : K sig sig U sig U U = (15:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z1 : K pt sig U sig U U = (9:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z2 : K pt pt U sig U U = (3:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z3 : K pt pt U pt U U = (3:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z4 : K sig sig U U sig sig = (11:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z5 : K pt sig U U sig sig = (5:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z6 : K pt pt U U sig sig = (3:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z7 : K pt sig U U sig pt = (3:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z8 : K pt pt U U pt sig = (1:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z9 : K pt pt U U pt pt = (1:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z10 : K sig sig sig sig sig sig = (-13:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z11 : K pt sig sig sig sig sig = (-3:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z12 : K pt pt sig sig sig sig = (-1:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z13 : K pt sig sig sig sig pt = (3:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z14 : K pt pt sig pt sig sig = (-1:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z15 : K pt pt pt sig sig sig = (1:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z16 : K pt pt sig sig pt sig = (1:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z17 : K pt pt pt pt sig sig = (1:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z18 : K pt pt sig sig pt pt = (1:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z19 : K pt pt pt pt pt sig = (1:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
theorem z20 : K pt pt pt pt pt pt = (1:ℝ)/27 := by
  norm_num [K, A, Fin.sum_univ_three, U, sig, pt, sub_eq_zero]
end RamseyTensor
