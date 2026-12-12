import Conjectures.ManickamMiklosSinghi.ProfileCount

/-! Explicit cover and tangent inequalities for the possible sign profiles.
The last step in each case is a linear combination over the rationals. -/
namespace ManickamMiklosSinghi.Profile
open Finset

set_option maxHeartbeats 600000

theorem row_33_20 (p : ℕ → ℝ) (h : Rules 8 20 13 p) :
    (3365856:ℝ) ≤ total 8 20 13 p := by
  have c0 := h.bonus 7 [2,4] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c1 := h.bonus 7 [3,3] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c2 := h.bonus 6 [3,5] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c3 := h.bonus 6 [4,4] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c4 := h.cover [5,5,5,5] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2 c3 c4
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_21 (p : ℕ → ℝ) (h : Rules 8 21 12 p) :
    (3365856:ℝ) ≤ total 8 21 12 p := by
  have c0 := h.bonus 7 [3,4] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c1 := h.cover [4,5,5,7] (by norm_num [fits])
  have c2 := h.bonus 6 [4,5] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c3 := h.cover [5,5,5,6] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2 c3
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_22 (p : ℕ → ℝ) (h : Rules 8 22 11 p) :
    (3365856:ℝ) ≤ total 8 22 11 p := by
  have c0 := h.bonus 7 [3,5] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c1 := h.bonus 7 [4,4] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c2 := h.bonus 6 [4,6] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c3 := h.bonus 6 [5,5] (by norm_num [fits]) (by decide) (by decide) (by decide)
  norm_num [bill] at c0 c1 c2 c3
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_23 (p : ℕ → ℝ) (h : Rules 8 23 10 p) :
    (3365856:ℝ) ≤ total 8 23 10 p := by
  have c0 := h.bonus 7 [4,5] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c1 := h.cover [5,5,6,7] (by norm_num [fits])
  have c2 := h.bonus 6 [5,6] (by norm_num [fits]) (by decide) (by decide) (by decide)
  norm_num [bill] at c0 c1 c2
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_24 (p : ℕ → ℝ) (h : Rules 8 24 9 p) :
    (3365856:ℝ) ≤ total 8 24 9 p := by
  have c0 := h.bonus 7 [4,6] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c1 := h.bonus 7 [5,5] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c2 := h.cover [6,6,6,6] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_25 (p : ℕ → ℝ) (h : Rules 8 25 8 p) :
    (3365856:ℝ) ≤ total 8 25 8 p := by
  have c0 := h.bonus 7 [5,6] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c1 := h.cover [6,6,6,7] (by norm_num [fits])
  norm_num [bill] at c0 c1
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_26 (p : ℕ → ℝ) (h : Rules 8 26 7 p) :
    (3365856:ℝ) ≤ total 8 26 7 p := by
  have c0 := h.bonus 7 [5,7] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c1 := h.bonus 7 [6,6] (by norm_num [fits]) (by decide) (by decide) (by decide)
  norm_num [bill] at c0 c1
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_27 (p : ℕ → ℝ) (h : Rules 8 27 6 p) :
    (3365856:ℝ) ≤ total 8 27 6 p := by
  have c0 := h.bonus 7 [6,7] (by norm_num [fits]) (by decide) (by decide) (by decide)
  norm_num [bill] at c0
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_28 (p : ℕ → ℝ) (h : Rules 8 28 5 p) :
    (3365856:ℝ) ≤ total 8 28 5 p := by
  have c0 := h.cover [7,7,7,7] (by norm_num [fits])
  norm_num [bill] at c0
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

end ManickamMiklosSinghi.Profile
