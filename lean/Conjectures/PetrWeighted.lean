import Conjectures.PetrGradientBalance

/-! Numerical estimates for the weighted split, k ≥ 65536. -/
namespace PetrTemperateIntersecting.Weighted

theorem static_account {x v s e₀ e₁ L Q M W f w t : ℚ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/1000)
    (hv : 0 ≤ v) (hs : 0 ≤ s) (hsv : 240*s ≤ v)
    (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁) (hw : 0 ≤ W)
    (h₀ : L+Q+M ≤ e₀)
    (hf : f ≤ (1-6*x)*e₁)
    (hwit : w ≤ (1-6*x)*(M+2*s+W+(21/10)*x*e₁) +
      (6*x)*(20*x*(e₀+e₁)+12*s))
    (ht : t ≤ Q) (ht' : t ≤ 51/100*(e₀+e₁)) :
    (1-6*x)*W - 2*W + f+w+t + (962/1000)*v +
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

/-- q counts eligible rows, h counts rows of shadow size at most 2.
C is total endpoint cost at K, s the part from divisors at most 2.
R counts mirror labels, A all eligible primary energy, B the energy
of tiny primaries and the complementary (non-tiny) mirror faces. -/
theorem local_weight {k q h C s R A B : ℚ}
    (hk : 65536 ≤ k) (hh : 0 ≤ h) (hr : 0 ≤ R)
    (hz : q < 2 → C ≤ 0) (hc : C ≤ q^2)
    (hs : s ≤ h^2) (hcap : s ≤ 67/100*k^2) (hsr : s ≤ R)
    (hm : 3*C ≤ 2*s+R)
    (ha₀ : 0 ≤ A) (hb₀ : 0 ≤ B)
    (haq : 2 ≤ q → k*q ≤ 50*A)
    (ha : 4/10*k*q-8*k ≤ A)
    (ha' : 98/100*k*h-100*k ≤ A)
    (hb : 80/100*(k*h+R)-20*k ≤ B)
    (hb' : 98/100*(k*h+R)-200*k ≤ B) :
    2*C ≤ 962/1000*(75/1000*A + 925/1000*B) := by
  have hkp : 0 ≤ k := by linarith
  by_cases hq : q < 2
  · linarith only [hz hq,ha₀,hb₀]
  have hq₀ : 0 ≤ q := by linarith
  have he := mul_le_mul_of_nonneg_right hk hq₀
  rcases le_total q 40 with h₁|h₁
  · linarith only [hc,haq (not_lt.mp hq),he,mul_le_mul_of_nonneg_right h₁ hq₀,hb₀,hq₀]
  have hhq := mul_le_mul_of_nonneg_left h₁ hkp
  rcases le_total q 80 with h₂|h₂
  · linarith only [hc,ha,he,hhq,mul_le_mul_of_nonneg_right h₂ hq₀,hb₀,hq₀]
  have hhq' := mul_le_mul_of_nonneg_left h₂ hkp
  rcases le_total q 650 with h₃|h₃
  · linarith only [hc,ha,he,hhq',mul_le_mul_of_nonneg_right h₃ hq₀,hb₀,hq₀]
  rcases le_total h (k/2) with h₄|h₄
  · have hs' : s ≤ k*h/2 := by linarith only [hs,mul_le_mul_of_nonneg_right h₄ hh]
    linarith only [ha,hb,hm,hs',mul_le_mul_of_nonneg_left h₃ hkp,hkp,
      mul_nonneg hkp hh,hr]
  have hs' : s ≤ 82/100*k*h := by
    rcases le_total h (82/100*k) with h₅|h₅
    · linarith only [hs,mul_le_mul_of_nonneg_right h₅ hh]
    · linarith only [hcap,mul_le_mul_of_nonneg_left h₅ hkp,sq_nonneg k]
  have hcost : 2*C ≤ 935/1000*(k*h+925/1000*R) := by
    linarith only [hm,hs',hsr,mul_nonneg hkp hh]
  linarith only [hcost,ha',hb',mul_le_mul_of_nonneg_left h₄ hkp,
    mul_le_mul_of_nonneg_right hk hkp,hkp,hr]

theorem edge_loss_four (x y : ℚ) :
    80/100 - 8*(x^2+y^2) ≤ (1+x-y)^2 := by
  nlinarith only [sq_nonneg (1+5*(x-y)),sq_nonneg (x+y)]

theorem edge_loss_fortynine (x y : ℚ) :
    98/100 - 98*(x^2+y^2) ≤ (1+x-y)^2 := by
  nlinarith only [sq_nonneg (1+50*(x-y)),sq_nonneg (x+y)]

end PetrTemperateIntersecting.Weighted
