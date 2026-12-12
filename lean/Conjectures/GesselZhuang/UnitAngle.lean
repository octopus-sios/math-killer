import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Unit complex factors used in the filter

Keep the angle unreduced. This lets us add all the phases before
using the phase equation at a sample.
-/
namespace GesselZhuang.Joint
noncomputable section

open Complex
open scoped Real
open scoped ComplexConjugate

def turn (x : ℝ) : ℂ := Complex.exp (x * I)

@[simp] theorem turn_zero : turn 0 = 1 := by simp [turn]
@[simp] theorem norm_turn (x : ℝ) : ‖turn x‖ = 1 := by simp [turn, Complex.norm_exp]
@[simp] theorem turn_re (x : ℝ) : (turn x).re = Real.cos x := by simp [turn, exp_re]
@[simp] theorem turn_im (x : ℝ) : (turn x).im = Real.sin x := by simp [turn, exp_im]

theorem turn_add (x y : ℝ) : turn (x + y) = turn x * turn y := by
  simp [turn, add_mul, Complex.exp_add]

theorem turn_sub (x y : ℝ) : turn (x - y) = turn x / turn y := by
  simp [turn, sub_mul, Complex.exp_sub]

theorem turn_pow (x : ℝ) (n : ℕ) : turn x ^ n = turn (n * x) := by
  simp [turn, ← Complex.exp_nat_mul, mul_assoc]

theorem turn_neg (x : ℝ) : turn (-x) = conj (turn x) := by
  apply Complex.ext <;> simp

@[simp] theorem turn_pi : turn π = -1 := by
  apply Complex.ext <;> simp

theorem turn_sample (x : ℝ) (j : ℕ) (h : x = j * π) :
    turn x = ((-1 : ℝ) ^ j : ℝ) := by
  rw [h, ← turn_pow, turn_pi]
  simp

theorem polar_right (z : ℂ) (h : 0 < z.re) :
    z = (‖z‖ : ℂ) * turn (Real.arctan (z.im / z.re)) := by
  have hs : Real.sqrt (1 + (z.im / z.re)^2) = ‖z‖ / z.re := by
    have hu : 0 ≤ ‖z‖ / z.re := div_nonneg (norm_nonneg _) h.le
    rw [← Real.sqrt_sq hu]
    congr 1
    rw [div_pow, div_pow, Complex.sq_norm, Complex.normSq_apply]
    field_simp
  have hn : ‖z‖ ≠ 0 := (h.trans_le (Complex.re_le_norm z)).ne'
  apply Complex.ext <;>
    simp [Real.sin_arctan, Real.cos_arctan, hs] <;> field_simp

theorem turn_primitive (n : ℕ) (hn : 0 < n) :
    IsPrimitiveRoot (turn (2 * (π/n))) n := by
  convert Complex.isPrimitiveRoot_exp n hn.ne' using 2
  unfold turn
  congr 1
  push_cast
  ring

end
end GesselZhuang.Joint
