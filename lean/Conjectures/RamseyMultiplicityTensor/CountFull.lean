import Conjectures.RamseyMultiplicityTensor.Count

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

variable {n : ℕ} (r : Rows ℝ) (u : Rows Bool)
def Covers (n : ℕ) (u : Rows Bool) (r : Rows ℝ) :=
  ∀ x : X 6, ∀ i : X n, u x.v i.v = false → pad r x.v i.v = 0

theorem cellEq (h : Covers n u r) (x y z : X 6) :
    fCell (2^n) u r x.v y.v z.v =
    ∑ i : X n, ∑ j : X n, ∑ k : X n,
      pad r x.v i.v * pad r y.v j.v * pad r z.v k.v *
      pad r (x.v ^^^ y.v) (i.v ^^^ j.v) *
      pad r (x.v ^^^ z.v) (i.v ^^^ k.v) *
      pad r (y.v ^^^ z.v) (j.v ^^^ k.v) := by
  simp only [fCell, totalX, gate]
  apply Fintype.sum_congr; intro i
  cases a : u x.v i.v
  · simp [h x i a]
  rw [ite_eq_left rfl, mul_sum]
  apply Fintype.sum_congr; intro j
  cases b : u y.v j.v
  · simp [h y j b]
  cases c : u (x.v ^^^ y.v) (i.v ^^^ j.v)
  · have hc := h (x+y) (i+j) c
    simp only [X.vadd] at hc
    simp [hc]
  simp only [Bool.and_self, ite_true, mul_sum]
  apply Fintype.sum_congr; intro k; ring

theorem fCount (h : Covers n u r) :
    ∑ x : Y n, ∑ y, ∑ z, labels r x * labels r y * labels r z *
      labels r (x+y) * labels r (x+z) * labels r (y+z) = fSum (2^n) u r := by
  simp only [Fintype.sum_prod_type, fSum, overX, gate]
  apply Fintype.sum_congr; intro x
  cases a : special x.v
  · simp [labels, pad, a]
  rw [ite_eq_left rfl, sum_comm]
  apply Fintype.sum_congr; intro y
  cases b : special y.v
  · simp [labels, pad, b]
  cases c : special (x.v ^^^ y.v)
  · simp [labels, pad, c]
  simp only [ite_true]
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  apply Fintype.sum_congr; intro z
  cases d : special z.v
  · simp [labels, pad, d]
  cases e : special (x.v ^^^ z.v)
  · simp [labels, pad, e]
  cases f : special (y.v ^^^ z.v)
  · simp [labels, pad, f]
  simp [cellEq r u h, labels]

def result (N : ℝ) (p j h l t e c F : ℝ) :=
  value (p/N) (j/N/N) ((2*h-p^2)/N/N) (t/N/N)
    ((2*l-p^3)/N/N/N) ((2*e-t*p)/N/N/N) (2*c/N/N/N) (F/N/N/N)

theorem count (h : Covers n u r) :
    rooted (weight (labels (n:=n) r)) =
    result (64 * (2:ℝ)^n)
      (pSum (2^n) r) (jSum (2^n) r) (hSum (2^n) r) (lSum (2^n) r) (rSum (2^n) r) (eSum (2^n) r) (cSum (2^n) r) (fSum (2^n) u r) := by
  have hc : (Fintype.card (Y n) : ℝ) = 64 * 2^n := by
    norm_num [Y, Fintype.card_prod]
  rw [reduction (supp r)]
  have he : C (labels (n:=n) r) + B (labels (n:=n) r) =
      2*cSum (2^n) r / (64 * 2^n) / (64 * 2^n) / (64 * 2^n) := by
    rw [C, B, ← Aadd]
    simp only [conv, A, hc]
    rw [← cCount]
    conv_lhs => rw [sum_div]
    conv_rhs => rw [sum_div, sum_div, sum_div]
    apply Fintype.sum_congr; intro z; ring
  rw [he]
  simp only [result, J, H, R, L, E, K, minus, A, hc, ← sum_div, jCount,
    hCount, lCount, eCount, rCount, fCount r u h, pCount]

end RamseyTensor
