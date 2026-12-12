import Conjectures.BalancedArrays.U24Low
import Conjectures.BalancedArrays.Corank
import Conjectures.BalancedArrays.U24Torus

/-! Complete consecutive interlacing through width four. -/

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

theorem unnormalized {u : ℝ} (hu : 0 < u) (m : ℕ) :
    (peak u^m * mean mask u m).re = 2*π^3*val m (4*u^4) := by
  linarith only [mean_re hu m,cube_average u m]

theorem middle {n : ℕ} {u : ℝ} (h : Band n u) (hz : val n (4*u^4) = 0) : Turan n (4*u^4) := by
  have H := adjacent h mask_cut
  dsimp only at H
  have G := H.negative (by rw [unnormalized h.pos,hz,mul_zero])
  rw [unnormalized h.pos,unnormalized h.pos] at G
  unfold Turan
  rw [hz,zero_pow (by decide : 2 ≠ 0)]
  apply neg_of_mul_neg_right (a:=(2*π^3)^2) _ (by positivity)
  convert G using 1
  ring

end
end BalancedArrays.U24.Shell

namespace BalancedArrays
open U24

theorem four_cap_two (m : ℕ) : Alternates m 4 2 (D (m+1) 4 2) := by
  apply Low.reduce_middle
  intro n hn _ t ht hl hu hz
  let u := t/Real.sqrt 2
  have hp : 0 < u := by unfold u; positivity
  have he : Real.sqrt 2*u = t := mul_div_cancel₀ _ (by positivity)
  have he' : u ≤ 15/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hx : t^4 = 4*u^4 := by
    conv_lhs => rw [← he,mul_pow,show Real.sqrt 2 ^ 4 = 4 by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num)];norm_num]
  rw [hx] at hz ⊢
  exact Shell.middle (Shell.band hn hp he' (by rw [he];exact hl)) hz

/-- All heights and all admissible caps in widths two through four.
The new row starts, in increasing order of root modulus. -/
theorem through_four {d r : ℕ} (hd : 2 ≤ d) (hd' : d ≤ 4) (hr : 1 ≤ r) (hr' : r ≤ d)
    (n : ℕ) : Alternates n d r (D (n+1) d r) := by
  by_cases h : d = 4 ∧ r = 2
  · obtain ⟨rfl,rfl⟩ := h
    exact four_cap_two n
  exact small hd hd' hr hr' (by omega) n

end BalancedArrays
