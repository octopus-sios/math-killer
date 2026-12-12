import Conjectures.PetrTemperateIntersecting

/-! Numerical accounting for the unrestricted high-dimensional bound.
All quantities are unnormalized. We interpolate the two estimates on
witness and free-endpoint mass, rather than splitting at a threshold. -/
namespace PetrTemperateIntersecting

namespace Gradient

/-- Linear combination of the three accounts. Here x=1/k,
s=L₂/k² and v=V/k²; e₀ and e₁ are the two classes of unoccupied
complementary pairs. -/
theorem accounts {x v s e₀ e₁ L Q I A I₁ u W t : ℚ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/1000)
    (hv : 0 ≤ v) (hs : 0 ≤ s) (hsv : 1000*s ≤ v)
    (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁) (hw : 0 ≤ W)
    (h₀ : L+Q+I+A ≤ e₀) (h₁ : I₁ ≤ e₁)
    (hu : u ≤ 2*W+I₁+I+(21/10)*x*e₁+2*s)
    (ht : t ≤ A+Q+2*s)
    (ht' : t ≤ (51/100+20*x)*(e₀+e₁) + 12*s) :
    (1-6*x)*u-2*W + 4*x*(e₁-I₁)+t + (94/100)*v +
      (1-6*x)*L + (21/10)*x*e₀ + 4*s ≤ e₀+e₁ + (99/100)*v := by
  have hc : 0 ≤ 1-6*x := by linarith
  have hd : 0 ≤ 1-6*x-4*x := by linarith
  have he := add_nonneg he₀ he₁
  have hweak : t ≤ (53/100)*(e₀+e₁)+12*s := by
    exact ht'.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) he) _)
  have heither : t ≤ (1-6*x)*(A+Q+2*s) + 6*x*((53/100)*(e₀+e₁)+12*s) := by
    linarith only [mul_le_mul_of_nonneg_left ht hc,
      mul_le_mul_of_nonneg_left hweak hx]
  have hhigh : (1-6*x)*u - 2*W ≤ (1-6*x)*(I₁+I)+(21/10)*x*e₁+2*s := by
    linarith only [mul_le_mul_of_nonneg_left hu hc, mul_nonneg hx hw,
      mul_nonneg (sq_nonneg x) he₁, mul_nonneg hx hs]
  linarith only [heither, hhigh, hsv, hv, mul_le_mul_of_nonneg_left h₀ hc,
    mul_le_mul_of_nonneg_left h₁ hd, mul_nonneg hx he,
    mul_le_mul_of_nonneg_right hx' hs]

/-- A forced face receives at most w witness tokens for each T extending
it. Of its H opposite faces, all but J are available immediately. -/
theorem forced_account {a r h j w l : ℚ}
    (ha : 0 ≤ a) (har : a ≤ r) (hr : 0 < r) (hh : 0 < h)
    (hw : 0 ≤ w) (hj : r*w ≤ h-j) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    l*a/r + (r-a)*w/h ≤
      l*((h-j)/h + j*a/(r*h)) + (1-l)*r*w/h := by
  have h₁ := mul_nonneg (mul_nonneg hl (sub_nonneg.mpr har)) (sub_nonneg.mpr hj)
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl') ha) (mul_nonneg hr.le hw)
  field_simp
  linarith only [h₁,h₂]

/-- Static accounting with the single switch. The second account is the
free pair contribution including the corresponding high weight; the third
is its forced analogue. Each of the last two estimates concerns the same
nonnegative mass of degree-one endpoints on free faces. -/
theorem static_account {x v s e₀ e₁ L Q M W f w t : ℚ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/1000)
    (hv : 0 ≤ v) (hs : 0 ≤ s) (hsv : 1000*s ≤ v)
    (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁) (hw : 0 ≤ W)
    (h₀ : L+Q+M ≤ e₀)
    (hf : f ≤ (1-6*x)*e₁)
    (hwit : w ≤ (1-6*x)*(M+2*s+W+(21/10)*x*e₁) +
      (6*x)*(20*x*(e₀+e₁)+12*s))
    (ht : t ≤ Q) (ht' : t ≤ 51/100*(e₀+e₁)) :
    (1-6*x)*W - 2*W + f+w+t + (94/100)*v +
      (1-6*x)*L + (21/10)*x*e₀ + 4*s ≤ e₀+e₁ + (99/100)*v := by
  have hc : 0 ≤ 1-6*x := by linarith
  have he := add_nonneg he₀ he₁
  have heither : t ≤ (1-6*x)*Q + 6*x*(51/100*(e₀+e₁)) := by
    linarith only [mul_le_mul_of_nonneg_left ht hc,
      mul_le_mul_of_nonneg_left ht' hx]
  linarith only [heither, hf, hwit, hsv, hv, mul_le_mul_of_nonneg_left h₀ hc,
    mul_nonneg hx hw, mul_nonneg (sq_nonneg x) he₁, mul_nonneg hx he,
    mul_le_mul_of_nonneg_right hx' hs,
    mul_le_mul_of_nonneg_right hx' (mul_nonneg hx he)]

/-- The measured degree and mirror budgets suffice even if a small
fraction of rows was discarded. -/
theorem pair_budget {a b y : ℚ} (ha : 0 ≤ a)
    (h₁ : y ≤ a^2) (h₂ : y ≤ b) (h₃ : y ≤ 67/100) :
    2*y ≤ (92/100)*(a+b) := by
  have hy : y ≤ (82/100)*a := by
    rcases le_total a (82/100) with h|h
    · nlinarith
    · linarith
  linarith

theorem row_squares (a b : ℚ) :
    (1-a+b)^2 ≥ (1/8 - a^2/6) - b^2 := by
  nlinarith only [sq_nonneg (1-a+2*b), sq_nonneg (4*a-3)]

theorem face_squares (v : ℚ) :
    (1-v)^2 ≥ 1/10 - v^2/9 := by
  nlinarith only [sq_nonneg (10*v-9)]

theorem mark_squares (v : ℚ) :
    (1-v)^2 ≥ 999/1000 - 1000*v^2 := by
  nlinarith only [sq_nonneg (1000*v-1), sq_nonneg v]


/-- Gradient cost per middle set K. The q rows give a crude edge budget,
and z collects the small rows plus their mirrors. We only mark small rows
at K with q at least k/10000. -/
theorem local_cost {k q a m c d : ℚ} (hk : (10:ℚ)^18 ≤ k)
    (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hsmall : c ≤ q^2)
    (hpairs : d ≤ a^2) (hmirror : d ≤ m) (hcap : d ≤ (67/100)*k^2)
    (hrest : c ≤ d + k^2 / 10^9) :
    2*c ≤ (if k/10000 ≤ q then
        922/1000 * (999/1000*(k*a+m) - (2*10^9+4000)*k) else 0)
      + k*q/5000 := by
  have hkp : 0 < k := by linarith
  split_ifs with h
  · have hd : d ≤ (82/100)*(k*a) := by
      rcases le_total a (82/100*k) with h'|h'
      · linarith only [hpairs, mul_le_mul_of_nonneg_right h' ha]
      · linarith only [hcap, mul_le_mul_of_nonneg_left h' hkp.le, sq_nonneg k]
    have hcoeff : 2*d ≤ (922/1000)*(999/1000)*(k*a+m) := by
      linarith only [hd,hmirror,mul_nonneg hkp.le ha]
    linarith only [hcoeff,hrest, mul_le_mul_of_nonneg_left h hkp.le,
      mul_le_mul_of_nonneg_right hk hkp.le, hkp]
  · linarith only [hsmall,mul_le_mul_of_nonneg_right (not_le.mp h).le hq]

/-- Summation interface for the two gradient estimates. -/
theorem aggregate_cost {v rows marks cost : ℚ} (hv : 0 ≤ v)
    (hr : rows ≤ 50*v) (hm : marks ≤ v)
    (hc : 2*cost ≤ 922/1000 * marks + rows/5000) :
    2*cost ≤ 94/100 * v := by
  linarith

end Gradient
end PetrTemperateIntersecting
