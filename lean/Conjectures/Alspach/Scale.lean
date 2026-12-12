import Conjectures.Alspach.Finite
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Choose the least L with 4d ≤ L^(16 L^8). This avoids any
rounding estimates involving real powers or asymptotic notation. -/

open Finset
open scoped Classical
noncomputable section
namespace Alspach

def growth (L : ℕ) := L^(16 * L^8)

lemma growth_mono {l L : ℕ} (h : l ≤ L) (p : 1 ≤ L) : growth l ≤ growth L := by
  unfold growth
  exact (Nat.pow_le_pow_left h _).trans (pow_le_pow_right₀ p (by gcongr))

lemma choose_scale {d A : ℕ} (hA : 10^40 ≤ A) (hd : growth A < d) :
    ∃ r : ℕ, A ≤ r ∧ growth r < 4*d ∧ 4*d ≤ growth (r+1) := by
  have p : 0 < d := by omega
  have ex : ∃ L, 4*d ≤ growth L := by
    refine ⟨4*d,?_⟩
    have pq : 1 ≤ 4*d := by omega
    exact (pow_one (4*d)).symm.le.trans (pow_le_pow_right₀ pq (by have := Nat.one_le_pow 8 _ pq; omega))
  have g := Nat.find_spec ex
  have big : A < Nat.find ex := by
    by_contra! h
    have := g.trans (growth_mono h (by omega))
    omega
  obtain ⟨r,er⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by omega)
  rw [er] at g
  exact ⟨r,by omega,lt_of_not_ge (Nat.find_min ex (by omega : r < Nat.find ex)),g⟩

lemma plenty {r d : ℕ} (hr : 10^40 ≤ r) (g : growth r < 4*d) : Far d (r+1 : ℕ) := by
  have h4 : 4 ≤ r := by omega
  have a : r+1 ≤ r^2 := by nlinarith
  have b : 1 ≤ r := by omega
  have huge : 100 ≤ r^8 :=
    le_trans (by omega : 100 ≤ r) ((pow_one _).symm.le.trans (pow_le_pow_right₀ b (by decide)))
  have big : 4*(r+1)^300 ≤ growth r := calc
    _ ≤ r*(r^2)^300 := by gcongr
    _ = r^601 := by rw [← pow_mul,pow_succ' r 600]
    _ ≤ _ := pow_le_pow_right₀ b (by omega : 601 ≤ 16*r^8)
  constructor
  · exact_mod_cast (show 10^40 ≤ r+1 by omega)
  · exact_mod_cast (show (r+1)^300 ≤ d by omega)

set_option maxHeartbeats 800000 in
lemma log_bounds {r d : ℕ} (hr : 10^40 ≤ r)
    (low : growth r < 4*d) (high : 4*d ≤ growth (r+1)) :
    0 < Real.log (Real.log d) ∧
      ((r:ℝ)+1)^8 ≤ 5120 * (Real.log d / Real.log (Real.log d)) := by
  have hr' : 4 ≤ r := by omega
  have r1 : 1 ≤ r := by omega
  have r8 : 1 ≤ r^8 := Nat.one_le_pow _ _ r1
  have ld : r^(r^8) ≤ d := by
    have b : 4*r^(r^8) ≤ growth r := calc
      _ ≤ r*r^(r^8) := Nat.mul_le_mul_right _ hr'
      _ = r^(r^8+1) := by rw [pow_succ' r (r^8)]
      _ ≤ _ := pow_le_pow_right₀ r1 (by omega : r^8+1 ≤ 16*r^8)
    omega
  have four : (4:ℝ) ≤ d := by
    have := (pow_one r).symm.le.trans (pow_le_pow_right₀ r1 r8)
    exact_mod_cast (show 4 ≤ d by omega)
  have pd : 0 < (d:ℝ) := by linarith
  have pr : (4:ℝ) ≤ r := by exact_mod_cast hr'
  have r0 : 0 < (r:ℝ) := by linarith
  have p : 1 < Real.log d := (Real.lt_log_iff_exp_lt pd).mpr (by
    linarith [Real.exp_one_lt_d9])
  have pp := Real.log_pos p
  have loglow : (r:ℝ)^8 * Real.log r ≤ Real.log d := by
    have l := Real.log_le_log (pow_pos r0 (r^8))
      (show (r:ℝ)^(r^8) ≤ d by exact_mod_cast ld)
    rw [Real.log_pow] at l
    push_cast at l
    exact l
  let L : ℝ := (r:ℝ)+1
  have l4 : 16 ≤ L := by
    have : 10^40 ≤ (r:ℝ) := by exact_mod_cast hr
    unfold L
    linarith
  have lp : 0 < L := by linarith
  have loghi : Real.log d ≤ L^10 := by
    have upper : (d:ℝ) ≤ L^(16*(r+1)^8) := by
      unfold L
      exact_mod_cast (show d ≤ (r+1)^(16*(r+1)^8) from (by omega : d ≤ 4*d).trans high)
    have lg := Real.log_le_log pd upper
    rw [Real.log_pow] at lg
    push_cast at lg
    change Real.log d ≤ 16 * L^8 * Real.log L at lg
    calc
      _ ≤ _ := lg
      _ ≤ L * L^8 * L := by
        have pl := Real.log_pos (show 1 < L by linarith)
        have := Real.log_le_sub_one_of_pos lp
        gcongr <;> linarith
      _ = _ := by ring
  have hi : Real.log (Real.log d) ≤ 20 * Real.log r := by
    have l := Real.log_le_log (show 0 < Real.log d by linarith) loghi
    have ub : L ≤ (r:ℝ)^2 := by unfold L; nlinarith only [pr]
    have lr := Real.log_le_log lp ub
    rw [Real.log_pow] at lr l
    push_cast at lr l
    linarith only [lr,l]
  have u : L^8 ≤ 256 * (r:ℝ)^8 := calc
    _ ≤ (2*(r:ℝ))^8 := pow_le_pow_left₀ lp.le (by unfold L; linarith) _
    _ = _ := by ring
  refine ⟨pp,?_⟩
  rw [← mul_div_assoc,le_div_iff₀ pp]
  have z := mul_le_mul u hi pp.le (by positivity)
  change L^8 * _ ≤ _
  linarith only [z,loglow]

end Alspach
