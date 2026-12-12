import Conjectures.GesselZhuang.Bounded
import Conjectures.GesselZhuang.FullPair

/-!
# Eventual signs on the entire phase grid

The coefficient sequence may vary arbitrarily inside the fixed box.
Only at the join between the two regimes do we require the value of
the combination at zero to vanish.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

theorem large_sign {r : ℕ} (hr : 3 ≤ r) (L : Bool) {C : ℝ} (hC : 0 ≤ C) :
    ∃ Y : ℝ, ∀ (m : ℕ) (a : ℕ → ℝ),
      (∀ s ∈ Ico 1 r, |a s| ≤ C * (m+1:ℝ)^((r-s)/2)) →
      ∀ v ∈ Set.Ioc (0:ℝ) 1, Y ≤ (m+1:ℝ)*v →
      ∀ j : ℕ, fullPhase m L r v = j*π →
      0 < (-1:ℝ)^j * combination m r L a v := by
  obtain ⟨Y,hY⟩ := large_remainder hr L hC zero_lt_one
  refine ⟨Y, ?_⟩
  intro m a ha v hv hy j hs
  obtain ⟨hp,he⟩ := pair_direction hr m L hv hs
  let z := spike m L r (principal r v)
  have hh : |(-1:ℝ)^j * (r*combination m r L a v - 2*z.re)| ≤ ‖z‖ := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simpa only [one_mul] using hY m a v hv.1 hv.2 hy ha
  apply (mul_pos_iff_of_pos_left (show 0 < (r:ℝ) by positivity)).mp
  change (-1:ℝ)^j * z.re = ‖z‖ at he
  change 0 < ‖z‖ at hp
  linarith only [hp, he, (abs_le.mp hh).1]

theorem all_signs {r : ℕ} (hr : 3 ≤ r) (L : Bool)
    {C : ℝ} (hC : 0 ≤ C) (a : ℕ → ℕ → ℝ)
    (ha : ∀ᶠ m : ℕ in atTop, ∀ s ∈ Ico 1 r, |a m s| ≤ C * (m+1:ℝ)^((r-s)/2))
    (hz : ∀ᶠ m : ℕ in atTop, combination m r L (a m) 0 = 0) :
    ∀ᶠ m : ℕ in atTop, ∀ v ∈ Set.Ioc (0:ℝ) 1, ∀ j : ℕ, 2 ≤ j →
      fullPhase m L r v = j*π → 0 < (-1:ℝ)^j * combination m r L (a m) v := by
  obtain ⟨Y,hY⟩ := large_sign hr L hC
  filter_upwards [ha, hz, bounded_sign hr L Y hC a ha] with m hm h0 hb
  intro v hv j hj hs
  rcases le_total Y ((m+1:ℝ)*v) with hy | hy
  · exact hY m (a m) hm v hv hy j hs
  simpa only [h0, sub_zero] using hb v hv.1 hy j hj hs

end
end GesselZhuang.Joint
