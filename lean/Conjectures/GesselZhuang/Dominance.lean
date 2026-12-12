import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Numerical inequalities for first mixed rows. These estimates are independent
of the (not formalized here) permutation-to-pole identity. They use y = n*v,
n ≥ 5, and the extra decay of the first kernel, avoiding a long finite
initial check. All interval comparisons are rational.
-/
namespace GesselZhuang
open Real
noncomputable section

private def lower (x : ℝ) := (1 + x/128)^128

private theorem lower_le {x : ℝ} (hx : 0 ≤ x) : lower x ≤ exp x := by
  have h : 1 + x/128 ≤ exp (x/128) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hh := pow_le_pow_left₀ (by positivity) h 128
  rwa [← Real.exp_nat_mul, show (128:ℕ)*(x/128) = x by push_cast; ring] at hh

private theorem extend {a b L Y y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hY : Y ≤ y) (ht : 1 ≤ L * Y) (h : a+b*Y < lower (L*Y)) :
    a + b*y < exp (L*y) := by
  have h' := lt_of_lt_of_le h (lower_le (le_trans zero_le_one ht))
  have hd : 0 ≤ y-Y := sub_nonneg.mpr hY
  calc
    _ ≤ (a+b*Y) * (L*(y-Y)+1) := by
      have hh := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr ht)) hd
      linarith [mul_nonneg (mul_nonneg ha hL) hd]
    _ < exp (L*Y) * (L*(y-Y)+1) := mul_lt_mul_of_pos_right h' (by positivity)
    _ ≤ exp (L*Y) * exp (L*(y-Y)) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

private theorem quad {p q v c D : ℝ} (hp : p ≤ v) (hq : v ≤ q)
    (hl : 1-c*p+p^2 ≤ D) (hr : 1-c*q+q^2 ≤ D) : 1-c*v+v^2 ≤ D := by
  rcases le_total (p+v) c with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr h)]

/-- Bound for the error in the inverse-peak column at index 3, after
multiplication by rho^(n-1). -/
def peakErr (v y : ℝ) := 1/2 + (1-v+v^2) *
  (6 * √v / (1 + v^3) + (3.3 * v / exp (1.6*y*v^2) / (1+v^3)^2) * y)

private theorem peak_interval {v y : ℝ} (h : 5*v ≤ y) (h' : 2.8 ≤ y)
    (p q D S Y : ℝ) (hp : p ≤ v) (hq : v ≤ q) (h0 : 0 ≤ p)
    (hl : 1-p+p^2 ≤ D) (hr : 1-q+q^2 ≤ D)
    (hs : 0 ≤ S) (hs' : q ≤ S^2)
    (hy : Y ≤ 5*p ∨ Y ≤ 2.8) (hy0 : 0 ≤ Y) (ht : 1 ≤ 0.8/(1+q^2)*Y)
    (cert : (1/2 + D*(6*S/(1+p^3))) +
        (D*(3.3*q / lower (1.6*Y*p^2) / (1+p^3)^2))*Y < lower (0.8/(1+q^2)*Y)) :
    peakErr v y < exp (0.8/(1+v^2)*y) := by
  have hv := h0.trans hp
  have hq0 := hv.trans hq
  have hD : 0 ≤ 1-v+v^2 := by nlinarith [sq_nonneg (v-1/2)]
  have he : 1-v+v^2 ≤ D := by
    simpa using quad (D := D) (c := 1) hp hq (by simpa using hl) (by simpa using hr)
  have hd := hD.trans he
  have hY : Y ≤ y := by rcases hy with hy | hy <;> linarith
  have hy' := hy0.trans hY
  have hsqrt : √v ≤ S := (Real.sqrt_le_iff).mpr ⟨hs,hq.trans hs'⟩
  have hb : 0 < lower (1.6*Y*p^2) := by unfold lower; positivity
  have hle : lower (1.6*Y*p^2) ≤ exp (1.6*y*v^2) :=
    (lower_le (by positivity)).trans (by gcongr)
  calc
    _ ≤ 1/2 + D*(6*S/(1+p^3) + (3.3*q/lower (1.6*Y*p^2)/(1+p^3)^2)*y) := by
      unfold peakErr
      gcongr
    _ = (1/2 + D*(6*S/(1+p^3))) +
        (D*(3.3*q / lower (1.6*Y*p^2) / (1+p^3)^2))*y := by ring
    _ < exp (0.8/(1+q^2)*y) := extend (by positivity) (by positivity) (by positivity)
      hY ht cert
    _ ≤ _ := by gcongr

/-- Left-peak version with multiplier rho^n. -/
def leftErr (v y : ℝ) := 1/2 + √(1-v+v^2) *
  (6*v/(1+v^3) + (3.3 / exp (1.6*y*v^2) / (1+v^3))*y)

private theorem left_interval {v y : ℝ} (h : 5*v ≤ y) (h' : 3.7 ≤ y)
    (p q S Y : ℝ) (hp : p ≤ v) (hq : v ≤ q) (h0 : 0 ≤ p)
    (hl : 1-p+p^2 ≤ S^2) (hr : 1-q+q^2 ≤ S^2) (hs : 0 ≤ S)
    (hy : Y ≤ 5*p ∨ Y ≤ 3.7) (hy0 : 0 ≤ Y) (ht : 1 ≤ 1/(1+q^2)*Y)
    (cert : (1/2 + S*(6*q/(1+p^3))) +
        (S*(3.3/lower (1.6*Y*p^2)/(1+p^3)))*Y < lower (1/(1+q^2)*Y)) :
    leftErr v y < exp (1/(1+v^2)*y) := by
  have hv := h0.trans hp
  have hq0 := hv.trans hq
  have he : 1-v+v^2 ≤ S^2 := by
    simpa using quad (D := S^2) (c := 1) hp hq (by simpa using hl) (by simpa using hr)
  have hY : Y ≤ y := by rcases hy with hy | hy <;> linarith
  have hy' := hy0.trans hY
  have hsqrt : √(1-v+v^2) ≤ S := (Real.sqrt_le_iff).mpr ⟨hs,he⟩
  have hb : 0 < lower (1.6*Y*p^2) := by unfold lower; positivity
  have hle : lower (1.6*Y*p^2) ≤ exp (1.6*y*v^2) :=
    (lower_le (by positivity)).trans (by gcongr)
  calc
    _ ≤ 1/2 + S*(6*q/(1+p^3) + (3.3/lower (1.6*Y*p^2)/(1+p^3))*y) := by
      unfold leftErr
      gcongr
    _ = (1/2 + S*(6*q/(1+p^3))) +
        (S*(3.3/lower (1.6*Y*p^2)/(1+p^3)))*y := by ring
    _ < exp (1/(1+q^2)*y) := extend (by positivity) (by positivity) (by positivity)
      hY ht cert
    _ ≤ _ := by gcongr

/-- Both columns at index 4, with multiplier rho^(n-1). -/
def fourthErr (v y : ℝ) := 1 + (4 * (1-1.414*v+v^2) / (1+v^4))*y

private theorem fourth_interval {v y : ℝ} (h : 5*v ≤ y) (h' : 2.8 ≤ y)
    (p q D Y : ℝ) (hp : p ≤ v) (hq : v ≤ q) (h0 : 0 ≤ p)
    (hl : 1-1.414*p+p^2 ≤ D) (hr : 1-1.414*q+q^2 ≤ D)
    (hy : Y ≤ 5*p ∨ Y ≤ 2.8) (hy0 : 0 ≤ Y) (ht : 1 ≤ 1.1312/(1+q^2)*Y)
    (cert : 1+(4*D/(1+p^4))*Y < lower (1.1312/(1+q^2)*Y)) :
    fourthErr v y < exp (1.1312/(1+v^2)*y) := by
  have hv := h0.trans hp
  have hq0 := hv.trans hq
  have hD : 0 ≤ 1-1.414*v+v^2 := by nlinarith [sq_nonneg (v-0.707)]
  have he := quad hp hq hl hr
  have hd := hD.trans he
  have hY : Y ≤ y := by rcases hy with hy | hy <;> linarith
  have hy' := hy0.trans hY
  calc
    _ ≤ 1+(4*D/(1+p^4))*y := by unfold fourthErr; gcongr
    _ < exp (1.1312/(1+q^2)*y) := extend (by positivity) (by positivity) (by positivity)
      hY ht cert
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
theorem peak_dominance {v y : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) (h : 5*v ≤ y) (h' : 2.8 ≤ y) :
    peakErr v y < exp (0.8/(1+v^2)*y) := by
  rcases le_total v 0.33 with hub | h2
  · apply peak_interval h h' 0 0.33 1 0.575 2.8 h0 hub <;>
      norm_num [lower]
  rcases le_total v 0.5 with hub | h3
  · apply peak_interval h h' 0.33 0.5 0.7789 0.708 2.8 h2 hub <;>
      norm_num [lower]
  rcases le_total v 0.61 with hub | h4
  · apply peak_interval h h' 0.5 0.61 0.7621 0.782 2.8 h3 hub <;>
      norm_num [lower]
  rcases le_total v 0.73 with hub | h5
  · apply peak_interval h h' 0.61 0.73 0.8029 0.855 3.05 h4 hub <;>
      norm_num [lower]
  rcases le_total v 0.9 with hub | h6
  · apply peak_interval h h' 0.73 0.9 0.91 0.949 3.65 h5 hub <;>
      norm_num [lower]
  apply peak_interval h h' 0.9 1 1 1 4.5 h6 h1 <;>
    norm_num [lower]

set_option maxHeartbeats 800000 in
theorem left_dominance {v y : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) (h : 5*v ≤ y) (h' : 3.7 ≤ y) :
    leftErr v y < exp (1/(1+v^2)*y) := by
  rcases le_total v 0.55 with hub | h2
  · apply left_interval h h' 0 0.55 1 3.7 h0 hub <;>
      norm_num [lower]
  rcases le_total v 0.88 with hub | h3
  · apply left_interval h h' 0.55 0.88 0.946 3.7 h2 hub <;>
      norm_num [lower]
  apply left_interval h h' 0.88 1 1 4.4 h3 h1 <;>
    norm_num [lower]

set_option maxHeartbeats 800000 in
theorem fourth_dominance {v y : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) (h : 5*v ≤ y) (h' : 2.8 ≤ y) :
    fourthErr v y < exp (1.1312/(1+v^2)*y) := by
  rcases le_total v 0.48 with hub | h2
  · apply fourth_interval h h' 0 0.48 1 2.8 h0 hub <;>
      norm_num [lower]
  rcases le_total v 0.75 with hub | h3
  · apply fourth_interval h h' 0.48 0.75 0.55168 2.8 h2 hub <;>
      norm_num [lower]
  apply fourth_interval h h' 0.75 1 0.586 3.75 h3 h1 <;>
    norm_num [lower]

end
end GesselZhuang
