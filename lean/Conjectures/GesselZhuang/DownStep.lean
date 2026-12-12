import Conjectures.GesselZhuang.Expansion

/-!
# Passing down one run relation

If a positive multiple of F of index r+1 equals G + H with G of
index r, subtracting G preserves both the positive diagonal and
the polynomial growth bounds for H.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

variable {r : ℕ} {L : Bool} {F G H : ℕ → ℝ → ℝ} {d : ℝ}

theorem Expansion.factor (hf : Expansion r L F) (hd : 0 < d)
    (he : ∀ m : ℕ, 1 ≤ m → ∀ z : ℝ, 1+z ≠ 0 → d * F m z = H m z) :
    Expansion r L H := by
  obtain ⟨c,hc,B,hB,a,ha,hh⟩ := hf
  refine ⟨d*c, mul_pos hd hc, B,hB,a,ha,?_⟩
  intro m hm z hz
  rw [← he m hm z hz, hh m hm z hz, mul_assoc]

theorem Expansion.step (hr : 1 ≤ r)
    (hf : Expansion (r+1) L F) (hg : Expansion r L G) (hd : 0 < d)
    (he : ∀ m : ℕ, 1 ≤ m → ∀ z : ℝ, 1+z ≠ 0 → d * F m z = G m z + H m z) :
    Expansion (r+1) L H := by
  obtain ⟨c,hc,B,hB,a,ha,hh⟩ := hf
  obtain ⟨e,he',D,hD,b,hb,hg'⟩ := hg
  let t := e/(d*c)
  let w (m s : ℕ) := if s = r then (1:ℝ) else b m s
  have ht : 0 < t := by unfold t; positivity
  refine ⟨d*c, mul_pos hd hc, B+t*(D+1), by positivity,
    fun m s => a m s - t * w m s, ?_, ?_⟩
  · intro m hm s hs
    have hu := mem_Ico.mp hs
    have hw : |w m s| ≤ (D+1) * (m+1:ℝ)^((r+1-s)/2) := by
      unfold w
      split
      · rename_i h
        subst s
        simp
        exact hD
      apply (hb m hm s (mem_Ico.mpr (by omega))).trans
      exact mul_le_mul (by linarith) (pow_le_pow_right₀ (by simp) (by omega))
        (by positivity) (by positivity)
    apply (abs_sub ..).trans
    rw [abs_mul, abs_of_pos ht, add_mul, mul_assoc]
    exact add_le_add (ha m hm s hs) (mul_le_mul_of_nonneg_left hw ht.le)
  intro m hm z hz
  have hw : ∑ s ∈ Ico 1 (r+1), w m s * (K m L s).eval z = linearForm m r L (b m) z := by
    rw [sum_Ico_succ_top hr, linearForm, add_comm, show w m r = 1 by simp [w], one_mul]
    congr 1
    apply sum_congr rfl
    intro s hs
    rw [show w m s = b m s by simp [w, (mem_Ico.mp hs).2.ne]]
  have ha' : linearForm m (r+1) L (fun s => a m s - t*w m s) z =
      linearForm m (r+1) L (a m) z - t * linearForm m r L (b m) z := by
    rw [← hw, linearForm, linearForm, Finset.mul_sum]
    simp only [sub_mul, sum_sub_distrib, mul_assoc]
    ring
  have h := he m hm z hz
  rw [hh m hm z hz, hg' m hm z hz] at h
  rw [ha', mul_sub, ← mul_assoc, show d*c*t=e by unfold t; field_simp]
  linarith

end
end GesselZhuang.Joint
