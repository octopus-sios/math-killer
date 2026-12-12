import Conjectures.ManickamMiklosSinghi.ProfileCount

/-! Explicit cover and tangent inequalities for the possible sign profiles.
The last step in each case is a linear combination over the rationals. -/
namespace ManickamMiklosSinghi.Profile
open Finset

set_option maxHeartbeats 600000

theorem row_33_1 (p : ℕ → ℝ) (h : Rules 8 1 32 p) :
    (3365856:ℝ) ≤ total 8 1 32 p := by
  have c0 := h.cover [1] (by norm_num [fits])
  norm_num [bill] at c0
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_2 (p : ℕ → ℝ) (h : Rules 8 2 31 p) :
    (3365856:ℝ) ≤ total 8 2 31 p := by
  have c0 := h.cover [2] (by norm_num [fits])
  have c1 := h.cover [1,1] (by norm_num [fits])
  norm_num [bill] at c0 c1
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_3 (p : ℕ → ℝ) (h : Rules 8 3 30 p) :
    (3365856:ℝ) ≤ total 8 3 30 p := by
  have c0 := h.cover [3] (by norm_num [fits])
  have c1 := h.cover [1,2] (by norm_num [fits])
  have c2 := h.cover [1,1,1] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_4 (p : ℕ → ℝ) (h : Rules 8 4 29 p) :
    (3365856:ℝ) ≤ total 8 4 29 p := by
  have c0 := h.cover [4] (by norm_num [fits])
  have c1 := h.cover [1,3] (by norm_num [fits])
  have c2 := h.cover [2,2] (by norm_num [fits])
  have c3 := h.cover [1,1,1,1] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2 c3
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_5 (p : ℕ → ℝ) (h : Rules 8 5 28 p) :
    (3365856:ℝ) ≤ total 8 5 28 p := by
  have c0 := h.cover [5] (by norm_num [fits])
  have c1 := h.cover [1,4] (by norm_num [fits])
  have c2 := h.cover [2,3] (by norm_num [fits])
  have c3 := h.cover [1,2,2] (by norm_num [fits])
  have c4 := h.cover [1,1,1,2] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2 c3 c4
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_6 (p : ℕ → ℝ) (h : Rules 8 6 27 p) :
    (3365856:ℝ) ≤ total 8 6 27 p := by
  have c0 := h.cover [6] (by norm_num [fits])
  have c1 := h.cover [1,5] (by norm_num [fits])
  have c2 := h.cover [3,3] (by norm_num [fits])
  have c3 := h.cover [1,1,4] (by norm_num [fits])
  have c4 := h.cover [2,2,2] (by norm_num [fits])
  have c5 := h.cover [1,1,1,3] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2 c3 c4 c5
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,c5,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_7 (p : ℕ → ℝ) (h : Rules 8 7 26 p) :
    (3365856:ℝ) ≤ total 8 7 26 p := by
  have c0 := h.cover [7] (by norm_num [fits])
  have c1 := h.cover [1,6] (by norm_num [fits])
  have c2 := h.cover [1,1,5] (by norm_num [fits])
  have c3 := h.cover [2,2,3] (by norm_num [fits])
  have c4 := h.cover [1,1,1,4] (by norm_num [fits])
  have c5 := h.cover [1,1,2,3] (by norm_num [fits])
  have c6 := h.cover [1,2,2,2] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2 c3 c4 c5 c6
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,c5,c6,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_8 (p : ℕ → ℝ) (h : Rules 8 8 25 p) :
    (3365856:ℝ) ≤ total 8 8 25 p := by
  have c0 := h.cover [1,7] (by norm_num [fits])
  have c1 := h.cover [4,4] (by norm_num [fits])
  have c2 := h.cover [1,1,6] (by norm_num [fits])
  have c3 := h.cover [1,1,1,5] (by norm_num [fits])
  have c4 := h.cover [1,1,2,4] (by norm_num [fits])
  have c5 := h.cover [1,1,3,3] (by norm_num [fits])
  have c6 := h.cover [2,2,2,2] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2 c3 c4 c5 c6
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,c5,c6,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_9 (p : ℕ → ℝ) (h : Rules 8 9 24 p) :
    (3365856:ℝ) ≤ total 8 9 24 p := by
  have c0 := h.cover [1,1,7] (by norm_num [fits])
  have c1 := h.cover [3,3,3] (by norm_num [fits])
  have c2 := h.cover [1,1,1,6] (by norm_num [fits])
  have c3 := h.cover [1,1,2,5] (by norm_num [fits])
  have c4 := h.cover [1,2,2,4] (by norm_num [fits])
  have c5 := h.cover [1,2,3,3] (by norm_num [fits])
  have c6 := h.cover [2,2,2,3] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2 c3 c4 c5 c6
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,c5,c6,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_10 (p : ℕ → ℝ) (h : Rules 8 10 23 p) :
    (3365856:ℝ) ≤ total 8 10 23 p := by
  have c0 := h.cover [5,5] (by norm_num [fits])
  have c1 := h.cover [1,1,1,7] (by norm_num [fits])
  have c2 := h.cover [1,1,2,6] (by norm_num [fits])
  have c3 := h.cover [1,1,4,4] (by norm_num [fits])
  have c4 := h.cover [1,2,2,5] (by norm_num [fits])
  have c5 := h.cover [1,3,3,3] (by norm_num [fits])
  have c6 := h.cover [2,2,2,4] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2 c3 c4 c5 c6
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,c5,c6,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

end ManickamMiklosSinghi.Profile
