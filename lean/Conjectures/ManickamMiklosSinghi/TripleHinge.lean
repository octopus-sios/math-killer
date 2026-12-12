import Conjectures.ManickamMiklosSinghi.TripleCredit

/-! Quadratic splines for testing the eight head thresholds together.
The ramp in each estimate has width *one side* of a centered step,
not the full step, and has no discontinuities. -/
namespace ManickamMiklosSinghi.Triple
open Finset Bernoulli Stein
noncomputable section

def ramp (k x : ℝ) := min k (max 0 x)

def hinge (k x : ℝ) := k * max 0 (x-k)

def rightCost (k t z : ℝ) := z*hinge k (z-t) - ramp k (z-t)
def leftCost (k t z : ℝ) := -z*hinge k (t-z) - ramp k (t-z)

/-- The only nontrivial case has x below the top of the ramp, y above.
There we use (1-p)h ≤ k. -/
theorem ramp_step {k x y p h : ℝ} (hh : 0 ≤ h) (he : y = x+h)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hk : (1-p)*h ≤ k) :
    hinge k y - hinge k x ≤ h*((1-p)*ramp k x + p*ramp k y) := by
  have hk0 := (mul_nonneg (sub_nonneg.mpr hq) hh).trans hk
  have nn (z) : 0 ≤ ramp k z := le_min hk0 (le_max_left _ _)
  have lim (z) (hz : k ≤ z) : ramp k z = k :=
    min_eq_left (hz.trans (le_max_right _ _))
  rcases le_or_gt k x with hx|hx
  · have hy : k ≤ y := by linarith
    simp only [hinge,lim x hx,lim y hy,max_eq_right (sub_nonneg.mpr hx),
      max_eq_right (sub_nonneg.mpr hy)]
    rw [he]
    exact le_of_eq (by ring)
  rw [show hinge k x = 0 by simp [hinge,max_eq_left (sub_nonpos.mpr hx.le)]]
  rcases le_or_gt y k with hy|hy
  · rw [show hinge k y = 0 by simp [hinge,max_eq_left (sub_nonpos.mpr hy)],sub_zero]
    exact mul_nonneg hh (add_nonneg (mul_nonneg (sub_nonneg.mpr hq) (nn x))
      (mul_nonneg hp (nn y)))
  rw [lim y hy.le,sub_zero,hinge,max_eq_right (sub_nonneg.mpr hy.le)]
  have he' : x ≤ ramp k x := le_min hx.le (le_max_right _ _)
  rw [he]
  linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hx.le),
    mul_le_mul_of_nonneg_left he' (mul_nonneg hh (sub_nonneg.mpr hq))]

variable {n : ℕ} {p c k : ℝ} {w : Fin n → ℝ}

private theorem reverse_gap (hp : 0 ≤ p) (hu : p ≤ 1)
    (f g : ℝ → ℝ) (test : ∀ x h : ℝ, 0 ≤ h → h ≤ c →
      f (x+h)-f x ≤ h*((1-p)*g x+p*g (x+h)))
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ c) (t : ℝ) :
    gap p w t f g ≤ 0 := by
  induction n generalizing t with
  | zero => simp [gap,term,Z,W,E_zero_cube]
  | succ n ih =>
    let u := fun i : Fin n => w i.succ
    have hu' (i) : 0 ≤ u i ∧ u i ≤ c := hw _
    rw [gap_split]
    apply add_nonpos
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) (ih hu' _))
        (mul_nonpos_of_nonneg_of_nonpos hp (ih hu' _))
    apply sum_nonpos
    intro v _
    exact mul_nonpos_of_nonneg_of_nonpos (mass_nn hp hu _)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hu)) (hw 0).1)
        (sub_nonpos.mpr (test _ _ (hw 0).1 (hw 0).2)))

theorem right_cost (hp : 0 ≤ p) (hu : p ≤ 1)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ c) (hv : p*(1-p)*W w 2 = 1)
    (hk : (1-p)*c ≤ k) (t : ℝ) :
    E p (fun v => rightCost k t (Z w p v)) ≤ 0 := by
  have e := reverse_gap hp hu (fun x => hinge k (x-t)) (fun x => ramp k (x-t))
    (fun x h hh hc => ramp_step hh (by ring) hp hu
      ((mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hu)).trans hk)) hw 0
  simpa only [gap,term,hv,zero_add,one_mul,rightCost] using e

theorem left_cost (hp : 0 ≤ p) (hu : p ≤ 1)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ c) (hv : p*(1-p)*W w 2 = 1)
    (hk : p*c ≤ k) (t : ℝ) :
    E p (fun v => leftCost k t (Z w p v)) ≤ 0 := by
  have e := reverse_gap hp hu (fun x => -hinge k (t-x)) (fun x => ramp k (t-x))
    (by
      intro x h hh hc
      have hh' : (1-(1-p))*h ≤ k := by
        rw [sub_sub_cancel]
        exact (mul_le_mul_of_nonneg_left hc hp).trans hk
      linarith only [ramp_step (x:=t-(x+h)) (y:=t-x) hh (by ring) (sub_nonneg.mpr hu)
        (by linarith) hh']) hw 0
  simpa only [gap,term,hv,zero_add,one_mul,leftCost,mul_neg,neg_mul] using e

end
end ManickamMiklosSinghi.Triple
