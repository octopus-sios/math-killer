import Conjectures.ManickamMiklosSinghi.ProfileRows1
import Conjectures.ManickamMiklosSinghi.ProfileRows11
import Conjectures.ManickamMiklosSinghi.ProfileRows20
import Conjectures.ManickamMiklosSinghi.SevenKEquality
import Mathlib.Tactic.IntervalCases

/-! Sharp g(33,8), using only disjoint sign profiles and one same-profile
pair per strengthened row. No cyclic covers, iterative cuts or rounding. -/

namespace ManickamMiklosSinghi
open Profile Finset

private theorem certificate33 (r s : ℕ) (hr : 0 < r) (hs : r+s = 33)
    (p : ℕ → ℝ) (h : Rules 8 r s p) : (3365856:ℝ) ≤ total 8 r s p := by
  by_cases hu : 29 ≤ r
  · have hl := Nat.choose_le_choose 8 hu
    have hc : 3365856 ≤ Nat.choose 29 8 := by
      norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
    have hn : (3365856:ℝ) ≤ r.choose 8 := by exact_mod_cast hc.trans hl
    exact hn.trans (le_add_of_nonneg_left (sum_nonneg fun j _ =>
      mul_nonneg (by positivity) (h.nn j)))
  have he : s = 33-r := by omega
  subst s
  have hu' : r ≤ 28 := by omega
  interval_cases r
  · exact row_33_1 p h
  · exact row_33_2 p h
  · exact row_33_3 p h
  · exact row_33_4 p h
  · exact row_33_5 p h
  · exact row_33_6 p h
  · exact row_33_7 p h
  · exact row_33_8 p h
  · exact row_33_9 p h
  · exact row_33_10 p h
  · exact row_33_11 p h
  · exact row_33_12 p h
  · exact row_33_13 p h
  · exact row_33_14 p h
  · exact row_33_15 p h
  · exact row_33_16 p h
  · exact row_33_17 p h
  · exact row_33_18 p h
  · exact row_33_19 p h
  · exact row_33_20 p h
  · exact row_33_21 p h
  · exact row_33_22 p h
  · exact row_33_23 p h
  · exact row_33_24 p h
  · exact row_33_25 p h
  · exact row_33_26 p h
  · exact row_33_27 p h
  · exact row_33_28 p h

theorem mms_33_8 : MMSHolds 33 8 := by
  intro x hx
  have H := of_rules x 8 (by decide : 0 < 33) certificate33 hx
  have he : (33-1).choose (8-1) = 3365856 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
  rw [he]
  exact H

theorem g_33_8 : ExactMinimum 33 8 3365856 := by
  have he : (33-1).choose (8-1) = 3365856 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
  rw [← he]
  exact exact_of_mms (by decide) (by decide) mms_33_8

theorem mms_33_add_eights (s : ℕ) : MMSHolds (33+8*s) 8 := by
  induction s with
  | zero => simpa using mms_33_8
  | succ s ih =>
    rw [Nat.mul_succ,← add_assoc]
    exact mms_add_k (by decide) (by omega) ih

end ManickamMiklosSinghi
