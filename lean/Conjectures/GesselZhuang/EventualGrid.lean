import Conjectures.GesselZhuang.AllSigns
import Conjectures.GesselZhuang.Sampling
import Conjectures.GesselZhuang.Expansion

/-!
# From a normalized expansion to the sharp root count

Signs are proved for uncleared kernels; continuity at v=1 is
needed for the cleared polynomial instead.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

open Polynomial

private theorem linear_eq {m r : ℕ} (L : Bool) (a : ℕ → ℝ)
    {v : ℝ} (hv : 0 ≤ v) :
    linearForm m r L a (-(v^r)) = (1+v^r)^(m+2) * combination m r L a v := by
  have hn : (1+v^r)^(m+2) ≠ 0 := by positivity
  rw [linearForm, combination, mul_add, Finset.mul_sum]
  congr 1
  · rw [H, mul_div_cancel₀ _ hn]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm, H, mul_div_cancel₀ _ hn]

private theorem linear_cont (m r : ℕ) (L : Bool) (a : ℕ → ℝ) :
    Continuous (fun v => linearForm m r L a (-(v^r))) := by
  have hp (P : ℝ[X]) : Continuous (fun x => P.eval x) := by
    induction P using Polynomial.induction_on' with
    | add A B hA hB => simp only [eval_add]; exact hA.add hB
    | monomial n c => simp only [eval_monomial]; exact continuous_const.mul (continuous_id.pow _)
  have he (s : ℕ) : Continuous (fun v => (K m L s).eval (-(v^r))) :=
    (hp _).comp (continuous_id.pow r).neg
  exact (he r).add (continuous_finsetSum _ fun i _ => continuous_const.mul (he i))

theorem eventual_grid (fam : Family) (k : ℕ) (hk : 3 ≤ index fam k)
    (hex : Expansion (index fam k) (left fam) (fun m => normRow m fam k)) :
    ∀ᶠ m : ℕ in atTop, Alternating (row m fam k) (degBound m fam) := by
  let L := left fam
  let r := index fam k
  have hr : 3 ≤ r := hk
  have hr0 : 0 < r := by omega
  obtain ⟨c,hc,B,hB,a,ha,he⟩ := hex
  have hz : ∀ᶠ m : ℕ in atTop, combination m r L (a m) 0 = 0 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hu := he m hm 0 (by norm_num)
    have hh := linear_eq (m := m) (r := r) L (a m) (v := 0) le_rfl
    simp only [zero_pow hr0.ne', neg_zero, add_zero, one_pow, one_mul] at hh
    have h0 : normRow m fam k 0 = 0 := by
      simp [normRow, T, ← coeff_zero_eq_eval_zero, zero_constant m fam k hk]
    rw [← hh]
    exact (mul_eq_zero.mp (hu.symm.trans h0)).resolve_left hc.ne'
  have hb := all_signs hr L hB a
    ((eventually_ge_atTop 1).mono (fun m hm => ha m hm)) hz
  filter_upwards [hb, eventually_ge_atTop r] with m hs hm
  have hne := exists_stat fam k hr0 hm
  have hd : 0 < degBound m fam := by unfold degBound; split <;> omega
  let F (v : ℝ) := c * linearForm m r L (a m) (-(v^r))
  have hf : Continuous F := continuous_const.mul (linear_cont _ _ _ _)
  refine alternating_of_phase (e := m+1+(!L).toNat) hd hr0
    (first_coefficient _ _ _ hk hne) (zero_constant _ _ _ hk) hf ?_
    (fullPhase_cont hr m L) (fullPhase_start hr m L) ?_ ?_
  · intro v hv
    have hu : 1+ -(v^r) ≠ 0 :=
      ne_of_gt (by linarith [pow_lt_one₀ hv.1.le hv.2 hr0.ne'])
    change c * linearForm m (index fam k) (left fam) (a m) (-(v^r)) = _
    have h := he m (by omega) _ hu
    change normRow m fam k (-(v^r)) = _ at h
    rw [← h, normRow, sub_eq_add_neg]
  · rw [fullPhase_end hr m L]
    have hn : 2 * degBound m fam ≤ m+1+(!L).toNat := by
      unfold degBound L
      cases left fam <;> simp <;> omega
    have hu : 2 * (degBound m fam:ℝ) ≤ m+1+(!L).toNat := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right hu pi_pos.le]
  intro v hv i hi _ h
  have hsign := hs v hv (i+1) (by omega) (by simpa using h)
  rw [pow_succ, mul_assoc, neg_one_mul, mul_neg, neg_pos] at hsign
  unfold F
  rw [linear_eq L _ hv.1.le, mul_left_comm, mul_left_comm ((-1:ℝ)^i)]
  have hv0 := hv.1
  exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg (by positivity) hsign)

end
end GesselZhuang.Joint
