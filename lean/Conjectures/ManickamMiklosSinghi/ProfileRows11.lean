import Conjectures.ManickamMiklosSinghi.ProfileCount

/-! Explicit cover and tangent inequalities for the possible sign profiles.
The last step in each case is a linear combination over the rationals. -/
namespace ManickamMiklosSinghi.Profile
open Finset

set_option maxHeartbeats 600000

theorem row_33_11 (p : ℕ → ℝ) (h : Rules 8 11 22 p) :
    (3365856:ℝ) ≤ total 8 11 22 p := by
  have c0 := h.cover [1,1,2,7] (by norm_num [fits])
  have c1 := h.cover [1,1,3,6] (by norm_num [fits])
  have c2 := h.cover [1,1,4,5] (by norm_num [fits])
  have c3 := h.cover [1,2,3,5] (by norm_num [fits])
  have c4 := h.bonus 4 [1,2] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c5 := h.cover [2,2,3,4] (by norm_num [fits])
  have c6 := h.cover [2,3,3,3] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2 c3 c4 c5 c6
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,c5,c6,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_12 (p : ℕ → ℝ) (h : Rules 8 12 21 p) :
    (3365856:ℝ) ≤ total 8 12 21 p := by
  have c0 := h.cover [5,7] (by norm_num [fits])
  have c1 := h.cover [2,5,5] (by norm_num [fits])
  have c2 := h.cover [4,4,4] (by norm_num [fits])
  have c3 := h.bonus 5 [1,1] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c4 := h.cover [2,2,2,6] (by norm_num [fits])
  have c5 := h.cover [2,2,4,4] (by norm_num [fits])
  have c6 := h.cover [3,3,3,3] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2 c3 c4 c5 c6
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,c5,c6,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_13 (p : ℕ → ℝ) (h : Rules 8 13 20 p) :
    (3365856:ℝ) ≤ total 8 13 20 p := by
  have c0 := h.bonus 5 [1,2] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c1 := h.cover [1,4,4,4] (by norm_num [fits])
  have c2 := h.cover [2,2,2,7] (by norm_num [fits])
  have c3 := h.cover [2,2,3,6] (by norm_num [fits])
  have c4 := h.cover [2,3,3,5] (by norm_num [fits])
  have c5 := h.bonus 4 [2,3] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c6 := h.cover [3,3,3,4] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2 c3 c4 c5 c6
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,c5,c6,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_14 (p : ℕ → ℝ) (h : Rules 8 14 19 p) :
    (3365856:ℝ) ≤ total 8 14 19 p := by
  have c0 := h.bonus 6 [1,1] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c1 := h.cover [2,2,3,7] (by norm_num [fits])
  have c2 := h.cover [2,2,4,6] (by norm_num [fits])
  have c3 := h.bonus 5 [2,2] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c4 := h.cover [2,4,4,4] (by norm_num [fits])
  have c5 := h.cover [3,3,3,5] (by norm_num [fits])
  have c6 := h.bonus 4 [3,3] (by norm_num [fits]) (by decide) (by decide) (by decide)
  norm_num [bill] at c0 c1 c2 c3 c4 c5 c6
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,c5,c6,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_15 (p : ℕ → ℝ) (h : Rules 8 15 18 p) :
    (3365856:ℝ) ≤ total 8 15 18 p := by
  have c0 := h.bonus 6 [1,2] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c1 := h.bonus 5 [1,4] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c2 := h.cover [2,2,5,6] (by norm_num [fits])
  have c3 := h.cover [2,3,3,7] (by norm_num [fits])
  have c4 := h.bonus 5 [2,3] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c5 := h.cover [3,3,3,6] (by norm_num [fits])
  have c6 := h.cover [3,4,4,4] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2 c3 c4 c5 c6
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,c5,c6,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_16 (p : ℕ → ℝ) (h : Rules 8 16 17 p) :
    (3365856:ℝ) ≤ total 8 16 17 p := by
  have c0 := h.bonus 6 [1,3] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c1 := h.bonus 6 [2,2] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c2 := h.bonus 5 [2,4] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c3 := h.cover [3,3,3,7] (by norm_num [fits])
  have c4 := h.cover [3,3,5,5] (by norm_num [fits])
  have c5 := h.bonus 5 [3,3] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c6 := h.cover [4,4,4,4] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2 c3 c4 c5 c6
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,c5,c6,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_17 (p : ℕ → ℝ) (h : Rules 8 17 16 p) :
    (3365856:ℝ) ≤ total 8 17 16 p := by
  have c0 := h.bonus 7 [1,2] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c1 := h.bonus 6 [2,3] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c2 := h.cover [3,3,4,7] (by norm_num [fits])
  have c3 := h.cover [3,4,4,6] (by norm_num [fits])
  have c4 := h.bonus 5 [3,4] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c5 := h.cover [4,4,4,5] (by norm_num [fits])
  norm_num [bill] at c0 c1 c2 c3 c4 c5
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,c5,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_18 (p : ℕ → ℝ) (h : Rules 8 18 15 p) :
    (3365856:ℝ) ≤ total 8 18 15 p := by
  have c0 := h.bonus 7 [1,3] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c1 := h.bonus 7 [2,2] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c2 := h.bonus 6 [2,4] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c3 := h.bonus 6 [3,3] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c4 := h.bonus 5 [3,5] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c5 := h.bonus 5 [4,4] (by norm_num [fits]) (by decide) (by decide) (by decide)
  norm_num [bill] at c0 c1 c2 c3 c4 c5
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,c5,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

theorem row_33_19 (p : ℕ → ℝ) (h : Rules 8 19 14 p) :
    (3365856:ℝ) ≤ total 8 19 14 p := by
  have c0 := h.bonus 7 [2,3] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c1 := h.bonus 6 [3,4] (by norm_num [fits]) (by decide) (by decide) (by decide)
  have c2 := h.cover [4,4,4,7] (by norm_num [fits])
  have c3 := h.cover [4,4,5,6] (by norm_num [fits])
  have c4 := h.bonus 5 [4,5] (by norm_num [fits]) (by decide) (by decide) (by decide)
  norm_num [bill] at c0 c1 c2 c3 c4
  norm_num [total,sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial]
  linarith only [c0,c1,c2,c3,c4,h.nn 0,h.nn 1,h.nn 2,h.nn 3,h.nn 4,h.nn 5,h.nn 6,h.nn 7]

end ManickamMiklosSinghi.Profile
