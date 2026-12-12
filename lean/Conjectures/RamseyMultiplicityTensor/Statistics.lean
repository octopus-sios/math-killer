import Conjectures.RamseyMultiplicityTensor.Bent

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

variable {n : ℕ}

def m (f : Y n → ℝ) (x : Y n) := q x * f x

def J (f : Y n → ℝ) := A fun x => A fun y => f x * f y * zeroBit (x+y)
def H (f : Y n → ℝ) := A fun x => A fun y => f x * f y * q (x+y)
def R (f : Y n → ℝ) := A fun x => A fun y => f x * f y * f (x+y)
def L (f : Y n → ℝ) := A fun x => A fun y => A fun z =>
  f x * f y * f z * q (x+y+z)
def E (f : Y n → ℝ) := A fun x => A fun y => A fun z =>
  f x * f y * f (x+y) * f z * q (x+y+z)
def conv (f : Y n → ℝ) (z : Y n) := A fun x => f x * f (x+z)
def C (f : Y n → ℝ) := A fun z => (conv f z)^2
def B (f : Y n → ℝ) := A fun z => q z * (conv f z)^2

variable {f : Y n → ℝ}

theorem Support.mf (hf : Support f) : m f = fun x => -f x := by
  funext x; unfold m; by_cases h : f x = 0
  · rw [h]; ring
  · rw [hf x h]; ring

theorem Support.am (hf : Support f) : A (m f) = -A f := by
  rw [hf.mf]; simp [A, sum_neg_distrib, neg_div]

theorem y0 : K (q (n := n)) q U q U U = 1/64 := by
  simp only [K, U, mul_one, minus, Ac, mul_assoc, Amul, corr, qz, Az]

theorem y1 (hf : Support f) : K (m f) q U q U U = 0 := by
  simp only [K, U, mul_one, minus, Ac, hf.mf, mul_assoc, Amul, corr]
  simp only [neg_mul, hf.away, neg_zero, Ac]

theorem y2 (hf : Support f) : K (m f) (m f) U q U U = H f := by
  simp only [K, U, mul_one, minus, Ac, hf.mf, neg_mul_neg, H]

theorem y3 (hf : Support f) : K (m f) (m f) U (m f) U U = -R f := by
  simp only [K, U, mul_one, minus, Ac, hf.mf, neg_mul_neg, R]
  simp only [mul_neg]
  simp only [A, sum_neg_distrib, neg_div]

private theorem qqz (x y : Y n) : q x * q y * zeroBit (x+y) = zeroBit (x+y) := by
  unfold zeroBit; simp only [Prod.fst_add, X.vadd]
  split
  next h =>
    have e : y.1.v = x.1.v := by
      have hh := congrArg (fun z => x.1.v ^^^ z) h
      simpa [← Nat.xor_assoc] using hh
    rw [show q y = q x from congrArg (fun z => sg (red z)) e, sq, one_mul]
  · ring

private theorem collapse (x y : Y n) (r : ℝ) :
    A (fun z => r * q x * q y * q (x+z) * q (y+z)) = r * zeroBit (x+y) := by
  simp only [mul_assoc, Amul, doubleCorr]
  rw [← mul_assoc (q x), qqz]

theorem y4 : K (q (n := n)) q U U q q = 1/64 := by
  have e (x y : Y n) : A (fun z => q x * q y * q (x+z) * q (y+z)) = zeroBit (x+y) := by
    simpa only [one_mul] using collapse x y 1
  simp only [K, U, mul_one, minus, e, slide, Az, Ac]

theorem y5 (f : Y n → ℝ) : K (m f) q U U q q = A f / 64 := by
  unfold K
  simp only [U, mul_one, minus, m, mul_comm (q _) (f _), collapse, Amul, slide, Az, Amul']
  ring

theorem y6 (hf : Support f) : K (m f) (m f) U U q q = J f := by
  simp only [K, U, mul_one, minus, hf.mf, neg_mul_neg, J]
  apply Acongr; intro x; apply Acongr; intro y
  rw [← doubleCorr, ← Amul]; apply Acongr; intro z; ring

theorem y7 (hf : Support f) : K (m f) q U U q (m f) = J f := by
  simp only [K, U, mul_one, minus, hf.mf, J]
  apply Acongr; intro x
  conv_lhs =>
    arg 1; ext y
    rw [← slide y]
  rw [swap]
  apply Acongr; intro z
  rw [← corr, ← Amul]; apply Acongr; intro y
  rw [twiceL, add_comm y z, ← add_assoc x z]; ring

theorem y8 (hf : Support f) : K (m f) (m f) U U (m f) q = -L f := by
  simp only [K, U, mul_one, minus, hf.mf, L]
  conv_rhs => rw [← neg_one_mul]
  simp only [← Amul]
  apply Acongr; intro x; apply Acongr; intro y
  conv_lhs => rw [← slide x]
  apply Acongr; intro z
  rw [twiceL, ← add_assoc y x, add_comm y x]; ring

theorem y9 (hf : Support f) : K (m f) (m f) U U (m f) (m f) = C f := by
  simp only [K, U, mul_one, minus, hf.mf, C, conv]
  rw [show ∀ g : Y n → Y n → Y n → ℝ,
      A (fun x => A fun y => A (g x y)) =
      A (fun z => A fun x => A fun y => g x y z) by
        intro g; conv_lhs => arg 1; ext x; rw [swap]
        rw [swap]]
  apply Acongr; intro z
  rw [pow_two, ← Amul', Amul']
  simp only [← Amul']
  apply Acongr; intro x; rw [← Amul]; apply Acongr; intro y; ring

end RamseyTensor
