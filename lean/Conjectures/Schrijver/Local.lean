import Conjectures.Schrijver.Records
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Four-spin potentials for the degree-six Eulerian orientation bound

All seven possible root indices divide 420. The 420-th powers of the potentials
are therefore integers. A local comparison uses four rational shares of one unit.
Taking powers back verifies each share; the search for them is not trusted.
-/

set_option maxRecDepth 16384

namespace SchrijverEulerianOrientations

open scoped BigOperators

theorem initial_mem_family : ∀ j : Fin 4, initial (2*j.val) ∈ family (2*j.val) := by
  decide +kernel

theorem pin_mem_family : ∀ j : Fin 6, ∀ v ∈ family (j.val+1), ∀ x : Color,
    pin v x ∈ family j.val := by
  decide +kernel

def mono (t z diag : ℕ) := z^t * diag^(t*(t-1)/2)

def adjacent (s z diag w diag' : ℕ) : ℕ :=
  ((List.range (s-1)).map fun j =>
    s.choose (j+1) * mono (j+1) z diag * mono (s-(j+1)) w diag').sum

/-- A nonzero coloring of the clique uses one color or two adjacent colors. -/
def clique (s : ℕ) (v : Weight) : ℕ :=
  mono s v.a 2 + mono s v.b 1 + mono s v.c 2 + mono s v.d 1 +
  adjacent s v.a 2 v.b 1 + adjacent s v.b 1 v.c 2 +
  adjacent s v.c 2 v.d 1 + adjacent s v.d 1 v.a 2

def beta420 : ℕ → ℕ
  | 0 => 420
  | 1 => 315
  | 2 => 210
  | 3 => 140
  | 4 => 84
  | _ => 0

/-- Integer 420-th power of the homogeneous potential. The exceptional opposite-pair
lists require the correction even when their normalized entries are both one. -/
def K (k : ℕ) (v : Weight) : ℕ :=
  if v.a ≠ 0 ∧ v.c ≠ 0 ∧ v.b = 0 ∧ v.d = 0 then
    v.a^420 * 2^(beta420 k + 210*k)
  else if v.b ≠ 0 ∧ v.d ≠ 0 ∧ v.a = 0 ∧ v.c = 0 then
    v.b^420 * 2^(beta420 k)
  else (clique (k+1) v)^(420/(k+1))

noncomputable def P (k : ℕ) (v : Weight) : ℝ :=
  (K k v : ℝ)^((420 : ℝ)⁻¹)

theorem P_nonneg (k : ℕ) (v : Weight) : 0 ≤ P k v :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem P_pow (k : ℕ) (v : Weight) : P k v ^ 420 = (K k v : ℝ) :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide : (420 : ℕ) ≠ 0)

-- Try short grids first. Each comparison supplies its own denominator; no
-- division or rounding is trusted by the comparison that certifies a row.
def grid (i : Fin 8) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 12
  | 2 => 60
  | 3 => 420
  | 4 => 13
  | 5 => 109
  | 6 => 165
  | _ => 2520

theorem grid_pos : ∀ i, 0 < grid i := by decide +kernel

private def bisect (n d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel+1, lo, hi =>
    if lo ≥ hi then hi else
    let mid := (lo + hi) / 2
    if n ≤ mid^420 * d then bisect n d fuel lo mid
    else bisect n d fuel (mid+1) hi

def share (scale a : ℕ) (u : Weight) (b : ℕ) (v : Weight) (x : Color) : ℕ :=
  let n := (scale*u.get x)^420 * K (b-1) (pin v x)^a
  let d := K a u * K b v^a
  if n = 0 then 0 else bisect n d 12 0 scale

/-- Validity is checked independently of how the candidate share was obtained. -/
abbrev RowOn (scale a : ℕ) (u : Weight) (b : ℕ) (v : Weight) : Prop :=
  (∑ x : Color, share scale a u b v x) ≤ scale ∧
  ∀ x : Color, (scale*u.get x)^420 * K (b-1) (pin v x)^a ≤
    share scale a u b v x ^ 420 * (K a u * K b v^a)

abbrev Row (a : ℕ) (u : Weight) (b : ℕ) (v : Weight) : Prop :=
  ∃ i : Fin 8, RowOn (grid i) a u b v

private theorem P_pow_pow (k a : ℕ) (v : Weight) :
    (P k v^a)^420 = (K k v : ℝ)^a := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, P_pow]

theorem grid_bound {scale a b : ℕ} {u v : Weight}
    (hr : RowOn scale a u b v) :
    (scale:ℝ) * (∑ x : Color, (u.get x : ℝ) * P (b-1) (pin v x)^a) ≤
      (∑ x : Color, (share scale a u b v x : ℝ)) * (P a u * P b v^a) := by
  have hx (x : Color) :
      ((scale : ℝ) * (u.get x : ℝ)) * P (b-1) (pin v x)^a ≤
      (share scale a u b v x : ℝ) * (P a u * P b v^a) := by
    apply (pow_le_pow_iff_left₀
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg (P_nonneg _ _) _))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (P_nonneg _ _) (pow_nonneg (P_nonneg _ _) _)))
      (by decide : (420 : ℕ) ≠ 0)).mp
    rw [mul_pow, P_pow_pow, mul_pow (share scale a u b v x : ℝ), mul_pow (P a u), P_pow, P_pow_pow]
    exact_mod_cast hr.2 x
  calc
    (scale : ℝ) * (∑ x : Color, (u.get x : ℝ) * P (b-1) (pin v x)^a) =
        ∑ x : Color, ((scale : ℝ) * (u.get x : ℝ)) * P (b-1) (pin v x)^a := by
          rw [Finset.mul_sum]; simp only [mul_assoc]
    _ ≤ ∑ x : Color, (share scale a u b v x : ℝ) * (P a u * P b v^a) :=
      Finset.sum_le_sum fun x _ => hx x
    _ = _ := by rw [← Finset.sum_mul]

theorem local_of_grid {scale a b : ℕ} {u v : Weight} (hscale : 0 < scale)
    (hr : RowOn scale a u b v) :
    (∑ x : Color, (u.get x : ℝ) * P (b-1) (pin v x)^a) ≤ P a u * P b v^a := by
  have hs : (∑ x : Color, (share scale a u b v x : ℝ)) ≤ (scale : ℝ) := by
    exact_mod_cast hr.1
  have h := (grid_bound hr).trans (mul_le_mul_of_nonneg_right hs
    (mul_nonneg (P_nonneg _ _) (pow_nonneg (P_nonneg _ _) _)))
  exact le_of_mul_le_mul_left h (by exact_mod_cast hscale : (0 : ℝ) < scale)


theorem local_of_row {a b : ℕ} {u v : Weight} (hr : Row a u b v) :
    (∑ x : Color, (u.get x : ℝ) * P (b-1) (pin v x)^a) ≤ P a u * P b v^a := by
  obtain ⟨i,hi⟩ := hr
  exact local_of_grid (grid_pos i) hi

theorem zero_list_sum {v : Weight} (hv : v ∈ family 0) :
    (∑ x : Color, (v.get x : ℝ)) = P 0 v := by
  have h : ∀ w ∈ family 0, (∑ x : Color, w.get x)^420 = K 0 w := by decide +kernel
  apply (pow_left_inj₀ (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (P_nonneg _ _) (by decide : (420 : ℕ) ≠ 0)).mp
  rw [P_pow]
  exact_mod_cast h v hv

end SchrijverEulerianOrientations
