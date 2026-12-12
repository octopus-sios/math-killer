import Conjectures.ManickamMiklosSinghi.TripleEstimate
import Conjectures.ManickamMiklosSinghi.TripleRows

/-! Unconditional closure of the final bias band and both conjectures. -/
namespace ManickamMiklosSinghi

theorem last_band : LastBand := by
  obtain ⟨_,h⟩ := Triple.Boxes.covered
  exact last_band_of_shell (Triple.shell_of_cover h)

theorem milojevicSudakovOne : milojevicSudakovConjectureOne :=
  (milojevicSudakov_of_last_band last_band).1

theorem milojevicSudakovThree : milojevicSudakovConjectureThree :=
  (milojevicSudakov_of_last_band last_band).2

/-- Strict victory, with strict surplus under the coordinate cap. -/
theorem strict_bernoulli {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 < p) (hu : p < 1/3)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i = 1) :
    p ≤ strictExceedance w p ∧ ((∀ i,w i ≤ p) → p < strictExceedance w p) :=
  strict_bernoulli_of_surplus (surplus_of_last_band last_band) w hp hu hw hs

/-- Inclusive Bernoulli bound allowing zero coordinates. -/
theorem inclusive_bernoulli {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/3)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i = 1) : p ≤ exceedance w p :=
  inclusive_bernoulli_of_surplus (surplus_of_last_band last_band) w hp hu hw hs

/-- Nonnegative total and an n-only cutoff, for any fixed bound M. -/
theorem restricted_mms (M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 0 < k → (3+ε)*k ≤ n →
      ∀ x : Fin n → ℝ, 0 ≤ ∑ i,x i →
      (Finset.univ.filter fun i => 0 ≤ x i).card ≤ M →
      (∀ i j, x i < 0 → x j < 0 → x i = x j) →
      (n-1).choose (k-1) ≤ (nonnegKSubsets n k x).card :=
  restricted_mms_of_surplus M ε hε (fun _ _ =>
    surplus_of_last_band last_band _ _
      (one_div_lt_one_div_of_lt (by norm_num) (by linarith)))

end ManickamMiklosSinghi
