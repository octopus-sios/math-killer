import Conjectures.RamseyMultiplicityTensor.Circuit
import Conjectures.RamseyMultiplicityTensor.Formula

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

variable {n : ℕ}

def labels (r : Rows ℝ) (x : Y n) := pad r x.1.v x.2.v

theorem supp (r : Rows ℝ) : Support (labels (n := n) r) := by
  intro x hx
  by_cases h : special x.1.v
  · exact redSpecial _ h
  · simp [labels, pad, h] at hx

theorem totalX (n : ℕ) (g : ℕ → ℝ) : tot (2^n) g = ∑ i : X n, g i.v := by
  rw [tot_eq, X.sum]

theorem total6 (g : ℕ → ℝ) : tot 64 g = ∑ i : X 6, g i.v := totalX 6 _
theorem overX (g : ℕ → ℝ) :
    over g = ∑ x : X 6, gate (special x.v) (g x.v) := total6 _

theorem drop (g : ℕ → ℝ) (h : ∀ i, special i = false → g i = 0) :
    over g = ∑ x : X 6, g x.v := by
  rw [overX]; apply Fintype.sum_congr; intro x
  cases h' : special x.v <;> simp [gate, h, h']

variable (r : Rows ℝ)

theorem mass0 (N x : ℕ) (hx : special x = false) : mass N r x = 0 := by
  simp [mass, tot_eq, pad, hx]

theorem pCount (n : ℕ) : ∑ x : Y n, labels r x = pSum (2^n) r := by
  rw [Fintype.sum_prod_type, pSum, drop _ (mass0 r (2^n))]
  simp only [mass, totalX, labels]

theorem plusCount (n x : ℕ) :
    ∑ y : Y n, labels r y * sg (red (x ^^^ y.1.v)) =
    2 * plusSum (2^n) r x - pSum (2^n) r := by
  rw [Fintype.sum_prod_type, plusSum, pSum, drop _ (mass0 r (2^n)), drop _ (by
    intro i hi; simp [gate, mass0 r _ i hi]), mul_sum, ← sum_sub_distrib]
  apply Fintype.sum_congr; intro y
  simp only [labels, mass, totalX, sg, gate, pos]
  change (∑ j : X n, pad r y.v j.v * (if red (x ^^^ y.v) then -1 else 1)) = _
  rw [← sum_mul]
  by_cases h : red (x ^^^ y.v) = true
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h]; ring

theorem jCount (n : ℕ) :
    ∑ x : Y n, ∑ y, labels r x * labels r y * zeroBit (x+y) = jSum (2^n) r := by
  have aux (x : Y n) :
      ∑ y, labels r x * labels r y * zeroBit (x+y) = labels r x * mass (2^n) r x.1.v := by
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
    · simp [labels, zeroBit, mass, totalX, mul_sum]
    intro a ha
    have hh : x.1.v ^^^ a.v ≠ 0 := by
      intro h; apply ha; apply X.ext
      simpa [← Nat.xor_assoc] using congrArg (fun z => x.1.v ^^^ z) h
    simp [zeroBit, hh]
  simp_rw [aux]
  rw [Fintype.sum_prod_type, jSum, drop _ (by intro i hi; simp [mass0 r _ i hi])]
  simp only [← sum_mul, labels, mass, totalX]

theorem hCount (n : ℕ) :
    ∑ x : Y n, ∑ y, labels r x * labels r y * q (x+y) =
    2 * hSum (2^n) r - pSum (2^n) r ^ 2 := by
  simp only [q, Q, Prod.fst_add, X.vadd, mul_assoc, ← mul_sum, plusCount]
  rw [Fintype.sum_prod_type, hSum, drop _ (by intro i hi; simp [mass0 r _ i hi]),
    pow_two, pSum, drop _ (mass0 r (2^n))]
  simp only [← sum_mul]
  rw [mul_sum, sum_mul, ← sum_sub_distrib]
  apply Fintype.sum_congr; intro x
  simp only [labels, mass, totalX]; ring

theorem lCount (n : ℕ) :
    ∑ x : Y n, ∑ y, ∑ z, labels r x * labels r y * labels r z * q (x+y+z) =
    2 * lSum (2^n) r - pSum (2^n) r ^ 3 := by
  simp only [q, Q, Prod.fst_add, X.vadd, mul_assoc, ← mul_sum, plusCount]
  have e (x : ℕ) :
      ∑ y : Y n, labels r y * (2 * plusSum (2^n) r (x ^^^ y.1.v) - pSum (2^n) r) =
      2 * (∑ y : X 6, mass (2^n) r y.v * plusSum (2^n) r (x ^^^ y.v)) - pSum (2^n) r ^ 2 := by
    rw [Fintype.sum_prod_type, pow_two]
    conv_rhs => rhs; lhs; rw [pSum, drop _ (mass0 r (2^n))]
    rw [mul_sum, sum_mul, ← sum_sub_distrib]
    apply Fintype.sum_congr; intro y
    simp only [← sum_mul, mass, labels, totalX]; ring
  simp_rw [e]
  rw [Fintype.sum_prod_type, lSum, drop _ (by intro i hi; simp [over, tot_eq, gate, mass0 r _ i hi])]
  conv_rhs => rhs; rw [show pSum (2^n) r ^ 3 = pSum (2^n) r * pSum (2^n) r ^ 2 by ring]; lhs
              rw [pSum, drop _ (mass0 r (2^n))]
  rw [mul_sum, sum_mul, ← sum_sub_distrib]
  apply Fintype.sum_congr; intro x
  rw [drop _ (by intro i hi; simp [mass0 r _ i hi])]
  simp only [mul_assoc, ← mul_sum, ← sum_mul, mass, labels, totalX]; ring

theorem pairEq (n x z t : ℕ) :
    pairSum (2^n) r x z t = ∑ i : X n, pad r x i.v * pad r (x ^^^ z) (i.v ^^^ t) := by
  cases h : special (x ^^^ z) <;> simp [pairSum, gate, h, totalX, pad]

theorem trEq (n x y : ℕ) : trSum (2^n) r x y =
    ∑ i : X n, ∑ j : X n, pad r x i.v * pad r y j.v * pad r (x ^^^ y) (i.v ^^^ j.v) := by
  cases h : special (x ^^^ y)
  · simp [trSum, gate, pad, h]
  rw [trSum, gate, ite_eq_left h, totalX, sum_comm]
  apply Fintype.sum_congr; intro i
  simp_rw [pairEq, mul_sum]
  apply Fintype.sum_congr; intro j; ring

theorem trGeneric (n : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ x : Y n, ∑ y, labels r x * labels r y * labels r (x+y) * g x.1.v y.1.v =
    over (fun x => over fun y => trSum (2^n) r x y * g x y) := by
  rw [Fintype.sum_prod_type, drop _ (by
    intro i hi; simp [over, tot_eq, gate, trEq, pad, hi])]
  apply Fintype.sum_congr; intro x
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm, drop _ (by intro i hi; simp [trEq, pad, hi])]
  simp only [trEq, labels, sum_mul, Prod.fst_add, Prod.snd_add, X.vadd]

theorem rCount (n : ℕ) :
    ∑ x : Y n, ∑ y, labels r x * labels r y * labels r (x+y) = rSum (2^n) r := by
  simpa only [mul_one, rSum] using trGeneric r n (fun _ _ => 1)

theorem eCount (n : ℕ) :
    ∑ x : Y n, ∑ y, ∑ z, labels r x * labels r y * labels r (x+y) * labels r z * q (x+y+z) =
    2 * eSum (2^n) r - rSum (2^n) r * pSum (2^n) r := by
  have he := trGeneric r n (fun i j => plusSum (2^n) r (i ^^^ j))
  rw [eSum, ← he, ← rCount]
  simp only [q, Q, Prod.fst_add, X.vadd, mul_assoc, ← mul_sum, plusCount]
  simp only [mul_sum, sum_mul, ← sum_sub_distrib]
  apply Fintype.sum_congr; intro x; apply Fintype.sum_congr; intro y; ring

theorem cvEq (z : Y n) :
    ∑ x, labels r x * labels r (x+z) = cv (2^n) r z.1.v z.2.v := by
  rw [Fintype.sum_prod_type, cv, drop _ (by intro i hi; simp [pairEq, pad, hi])]
  simp only [labels, pairEq, Prod.fst_add, Prod.snd_add, X.vadd]

theorem cCount (n : ℕ) :
    ∑ z : Y n, (1+q z) * (∑ x, labels r x * labels r (x+z)) ^ 2 = 2*cSum (2^n) r := by
  rw [Fintype.sum_prod_type, cSum, total6, mul_sum]
  apply Fintype.sum_congr; intro z
  simp only [q, Q, sg, pos, gate, totalX, cvEq, pow_two]
  by_cases h : red z.v = true
  · norm_num [h]
  · norm_num [Bool.eq_false_iff.mpr h, mul_sum]

end RamseyTensor
