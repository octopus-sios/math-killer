import Conjectures.ManickamMiklosSinghi.MilojevicSudakov
import Conjectures.ManickamMiklosSinghi.OneException
import Conjectures.ManickamMiklosSinghi.PeakBounds
import Conjectures.ManickamMiklosSinghi.SmallSeven
import Conjectures.ManickamMiklosSinghi.Fair
import Conjectures.ManickamMiklosSinghi.Eighteen
import Conjectures.ManickamMiklosSinghi.Fifteen
import Conjectures.ManickamMiklosSinghi.BernoulliBoundary
import Conjectures.ManickamMiklosSinghi.Quadratic
import Conjectures.ManickamMiklosSinghi.BlockLift
import Conjectures.ManickamMiklosSinghi.Transfer
import Conjectures.ManickamMiklosSinghi.ThirtyThree
import Conjectures.ManickamMiklosSinghi.Foundation
import Conjectures.ManickamMiklosSinghi.BernoulliOneSeventh
import Conjectures.ManickamMiklosSinghi.SevenKFinal
import Conjectures.ManickamMiklosSinghi.SevenKEquality

/-!
# Manickam–Miklós–Singhi Conjecture (Flagship Formalization)

Umbrella module exporting:
- `MilojevicSudakov`: full Bernoulli bound, strict capped surplus and restricted MMS
  via three-coordinate conditioning and 446 kernel-checked quadratic tests.
- `SmallSeven`: support length ≤7 for the inclusive statement,
  strict surplus under the cap, and restricted MMS with ≤7 nonnegative sites.
- `Fair`: capped strict surplus at every unit fraction below one third;
  `BiasDescent`: reduction to [1/4, 1/3).
- `Eighteen`: sharp non-star minimum `g_18_8` via two replacements.
- `Fifteen`: seven negative rows for `mms_15_4`, hence `g_30_8` via block lift.
- `BernoulliBoundary`: sharpness above 1/3 and reduction to capped surplus.
- `ManickamMiklosSinghi.BlockLift` and `Quadratic`: block averaging, exact
  bases at 28 and 32, and independent elementary quadratic backup.
- `ManickamMiklosSinghi.Transfer`: restricted MMS from the capped surplus
  assumption (only on biases ≥ 1/7).
- `ManickamMiklosSinghi.ThirtyThree`: `g_33_8` (exact minimum 3,365,856)
  and `mms_33_add_eights`.
- `ManickamMiklosSinghi.Foundation`: core MMS definitions (`MMSHolds`), Chowdhury's
  inductive step `mms_add_k`, divisible case `mms_of_dvd`, exact `k = 8` counterexample
  `not_mms_25_8` / `threshold_eight_ge` (`f(8) ≥ 26`), and rational Farkas / branch-and-cut
  soundness (`Certificate.mms_of_tree`).
- `ManickamMiklosSinghi.BernoulliOneSeventh`: unconditional analytic proofs of the
  Milojević–Sudakov Conjecture 1 exceedance inequality `p ≤ exceedance w p` for all
  `p ∈ [0, 1/7]` and all unit fractions `p = 1/q` (`q ≥ 3`, including the sharp endpoint `p = 1/3`).
- `ManickamMiklosSinghi.SevenKEquality`: sharpness and rigidity at the minimum
  (`exact_seven_k`, `mms_seven_k_equality`).
- `ManickamMiklosSinghi.SevenKFinal`: unconditional universal linear theorem
  `ManickamMiklosSinghi.mms_seven_k : ∀ n k, 0 < k → 7 * k ≤ n → MMSHolds n k`,
  along with the intermediate density bounds `centered_five_k`, `centered_six_k`,
  and `centered_seven_k`.
-/
