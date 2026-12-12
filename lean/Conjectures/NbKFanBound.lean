import Conjectures.NbKFan

/-! Scalar estimates for fan costs and the half-flow on a shortest
two-path system. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}
variable {s t a b x y : V} {S X Y : Finset V}

namespace Block

theorem tangent {k d : ℕ} (hk : 0 < k) (hle : k ≤ d) :
    rate d ≤ rate k + (11/((k:ℝ)*(k+1)))*((d:ℝ)-k) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  by_cases h : k = d
  · subst d; simp
  have hd : (k : ℝ)+1 ≤ d := by exact_mod_cast (show k+1 ≤ d by omega)
  have hn : (0:ℝ) < d := by linarith
  unfold rate
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ (d:ℝ)-k by linarith)]

theorem pole_direct {d : ℕ} (hd : 1 ≤ d) (e : ℕ) :
    pole d e 1 ≤ (2-toll)*d := by
  by_cases h : d = 1
  · subst d; simp [pole]
  by_cases h' : d = 2
  · subst d; norm_num [pole,rate,toll]
  have ht := tangent (by decide : 0 < 4) (show 4 ≤ d+1 by omega)
  have hx : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
  norm_num [show rate 4 = 11/4 by norm_num [rate]] at ht
  simp only [pole,h,h',if_false,toll]
  split <;> linarith only [ht,hx]

def bonus (d : ℕ) : ℝ := if d = 2 then 0 else 1

theorem pole_half {d : ℕ} (hd : 2 ≤ d) (e : ℕ) :
    pole d e (1/2) ≤ 17/6 + 31/24 * bonus d + 33/40 * ((d:ℝ)-2-bonus d) := by
  by_cases h : d = 2
  · subst d; norm_num [pole,rate,bonus]
  have ht := tangent (by decide : 0 < 4) (show 4 ≤ d+1 by omega)
  norm_num [show rate 4 = 11/4 by norm_num [rate]] at ht
  simp only [pole,bonus,h,show d ≠ 1 by omega,if_false]
  split <;> linarith only [ht]

theorem pole_loose {d : ℕ} (hd : 2 ≤ d) (e : ℕ) :
    pole d e (1/2) ≤ 17/6 + 11/8 * ((d:ℝ)-2) := by
  have hh := pole_half hd e
  have he : bonus d ≤ (d:ℝ)-2 := by
    unfold bonus
    split
    next h => subst d; norm_num
    next h => have : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
              linarith
  have hn : 0 ≤ bonus d := by unfold bonus; split <;> norm_num
  linarith only [hh,he,hn]

theorem pole_many {d k : ℕ} (hd : 3 ≤ d) (hk : d+1 ≤ k) (e : ℕ)
    {q : ℝ} (hq : 0 ≤ q) :
    pole d e q ≤ rate k*(q+1) := by
  have hl := mul_le_mul_of_nonneg_right (mono (by omega : 0 < d+1) hk)
    (show 0 ≤ q+1 by linarith)
  simp only [pole,show d ≠ 1 by omega,show d ≠ 2 by omega,if_false]
  split <;> linarith only [hl]

theorem fan_one {n : ℕ} (hn : 3 ≤ n) :
    2*(17/6) + 11/8*((n:ℝ)-3) + rate (n-1)/2 + toll*n ≤ 2*(n:ℝ) := by
  by_cases h : n = 3
  · subst n; norm_num [rate,toll]
  have ht := tangent (by decide : 0 < 3) (show 3 ≤ n-1 by omega)
  have hx : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at ht
  norm_num [show rate 3 = 11/6 by norm_num [rate]] at ht
  unfold toll; linarith only [ht,hx]

theorem fan_two {n : ℕ} (hn : 4 ≤ n) :
    2*(17/6) + 11/8*((n:ℝ)-4) + rate (n-1) + toll*n ≤ 2*(n:ℝ) := by
  by_cases h : n = 4
  · subst n; norm_num [rate,toll]
  have ht := tangent (by decide : 0 < 4) (show 4 ≤ n-1 by omega)
  have hx : (5:ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at ht
  norm_num [show rate 4 = 11/4 by norm_num [rate]] at ht
  unfold toll; linarith only [ht,hx]

theorem fan_many {n : ℕ} (hn : 5 ≤ n) :
    11/4 * rate n + rate (n-1)/4 + toll*n ≤ 2*(n:ℝ) ∧
    10/3 * rate (n-1) + toll*n ≤ 2*(n:ℝ) := by
  have ht := tangent (by decide : 0 < 4) (show 4 ≤ n-1 by omega)
  have hu := tangent (by decide : 0 < 5) hn
  have hx : (5:ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at ht
  norm_num [show rate 4 = 11/4 by norm_num [rate]] at ht
  norm_num [show rate 5 = 33/10 by norm_num [rate]] at hu
  unfold toll; constructor <;> linarith only [ht,hu,hx]

end Block
end Net
end NbK
