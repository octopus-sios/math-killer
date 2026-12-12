import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor



/-- P₃₀₇₂ from the source. -/
def poly (g d : ℝ) :=
  5184*g^4*d^2 - 27648*g^4*d - 20736*g^3*d^2 + 350208*g^4 + 442368*g^3*d +
  88128*g^2*d^2 + 1323*d^4 - 2482176*g^3 - 165888*g^2*d - 41472*g*d^2 -
  11664*d^3 + 59830272*g^2 + 7409664*g*d + 1065312*d^2 - 72032256*g -
  6165504*d + 896673792

/- Taylor expansion, with the higher terms assigned either to x² or to y². -/
private def a (x y : ℝ) :=
  568837903326973102196279666756877922689024 / 10^34 +
  5184*x^2*y^2 -
  17766143876736 / 10^9*x^2*y -
  915834636288 / 10^8*x*y^2 +
  328565637164780288732736 / 10^18*x^2 +
  36316267036186495537152 / 10^17*x*y +
  630913689310241120256 / 10^16*y^2 -
  134558716348753797850111284529152 / 10^26*x +
  6436342446032094711023948414976 / 10^25*y

private def b (x y : ℝ) :=
  104038398847369787197431394709499838464 / 10^32 +
  1323*y^2 +
  41154602392865768069597626368 / 10^24*x -
  6620135937084 / 10^9*y

private theorem estimate (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    3072^3*(30138877991/10^12) <
    poly (558335920/10^9+x) (953111123/10^9+y) := by
  have bound (i j : ℕ) : -1 ≤ x^i*y^j ∧ x^i*y^j ≤ 1 := by
    apply abs_le.mp
    rw [abs_mul, abs_pow, abs_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg y) j)
      (pow_le_one₀ (abs_nonneg x) hx)).trans (pow_le_one₀ (abs_nonneg y) hy)
  have ha : 54000000 ≤ a x y := by
    unfold a
    linarith only [(bound 2 2).1, (bound 2 1).2, (bound 1 2).2, (bound 2 0).1, (bound 1 1).1, (bound 0 2).1, (bound 1 0).2, (bound 0 1).1]
  have hb : 990000 ≤ b x y := by
    unfold b
    linarith only [(bound 0 2).1, (bound 1 0).1, (bound 0 1).2]
  have ht : poly (558335920/10^9+x) (953111123/10^9+y) =
      87375709337354616852865120842703969205565444032390330105856 / 10^50 +
      28160787492790297492526088573549405929472 / 10^42 * x + 148115880219469688495090027805483270144 / 10^41 * y +
      7697332334156426380567489464355477782528 / 10^33 * x*y + a x y * x^2 + b x y * y^2 := by
    unfold poly a b; ring
  rw [ht]
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg x),
    mul_le_mul_of_nonneg_right hb (sq_nonneg y), sq_nonneg (8*x+y),
    sq_nonneg x, sq_nonneg y, (abs_le.mp hx).1, (abs_le.mp hy).1]

theorem floor (g d : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) :
    3072^3*(30138877991/10^12) < poly g d := by
  have h := estimate (g-558335920/10^9) (d-953111123/10^9)
    (abs_le.mpr (by constructor <;> linarith)) (abs_le.mpr (by constructor <;> linarith))
  rwa [show 558335920/10^9+(g-558335920/10^9) = g by ring,
    show 953111123/10^9+(d-953111123/10^9) = d by ring] at h

end RamseyTensor
