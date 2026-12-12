import Conjectures.GesselZhuang.Remainder
import Conjectures.GesselZhuang.Sampling

/-!
# All-order sign grid for the first mixed rows

Use the closed interval for phase estimates and the cleared polynomial
for the limiting sample. The column substitution itself only needs to
be valid on the open interval.
-/
namespace GesselZhuang.Joint
noncomputable section
open Real Set Polynomial

def Admissible (m r : ℕ) (L : Bool) (a b : ℝ) :=
  (r = 3 ∧ |a| ≤ cap L ∧ |b| ≤ 2.2*(m+1:ℝ)) ∨
  (r = 4 ∧ a = 2*(m+1:ℝ) ∧ b = 0)

theorem sample_sign {m r : ℕ} (hm : 4 ≤ m) {L : Bool} {a b : ℝ}
    (h : Admissible m r L a b) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) {i : ℕ}
    (hi : 1 ≤ i) (hs : phase m L r v = (i+1:ℝ)*π) :
    (-1:ℝ)^i * combo m L r a b (v^r) < 0 := by
  have hr : r = 3 ∨ r = 4 := h.imp And.left And.left
  have hrem : |combo m L r a b (v^r) -
      amp r L v * rho r v ^ order r L m * cos (phase m L r v)| ≤
      amp r L v * errBound r L v ((m+1:ℝ)*v) := by
    rcases h with ⟨rfl,ha,hb⟩ | ⟨rfl,rfl,rfl⟩
    · exact third_remainder hm L ha hb hv
    · exact fourth_remainder m L hv
  have he : 2*π ≤ phase m L r v := by
    have hu : (1:ℝ) ≤ i := by exact_mod_cast hi
    rw [hs]
    exact mul_le_mul_of_nonneg_right (by linarith) pi_pos.le
  have hg := sample_dominance hm hr L ⟨hv.1.le, hv.2⟩ he (rho_pos hr hv) (rho_sq hv.1.le r)
  have ho : (if L && decide (r = 3) then m+1 else m) = order r L m := by
    rcases hr with rfl | rfl <;> cases L <;> rfl
  rw [ho] at hg
  have hh := hrem.trans_lt (mul_lt_mul_of_pos_left hg (amp_pos hr L hv))
  have hc : cos (phase m L r v) = -((-1:ℝ)^i) := by
    rw [hs, add_mul, one_mul, Real.cos_add_pi, Real.cos_nat_mul_pi]
  rw [hc] at hh
  have hu : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by
    rw [← sq, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have ha : |(-1:ℝ)^i| = 1 := by simp
  have ht := mul_lt_mul_of_pos_left hh (show 0 < |(-1:ℝ)^i| by rw [ha]; norm_num)
  rw [← abs_mul, ha, one_mul, mul_sub,
    show (-1:ℝ)^i * (amp r L v * rho r v ^ order r L m * -((-1:ℝ)^i)) =
      -(amp r L v * rho r v ^ order r L m) by
        linear_combination -(amp r L v * rho r v ^ order r L m) * hu] at ht
  linarith only [(abs_lt.mp ht).2]

private theorem arm_cont {c : ℝ} (hc : c < 1) (s : ℝ) :
    ContinuousOn (arm c s) (Icc (0:ℝ) 1) := by
  refine Real.continuous_arctan.comp_continuousOn (ContinuousOn.div
    (continuousOn_const.mul continuousOn_id) (continuousOn_const.sub
      (continuousOn_const.mul continuousOn_id)) ?_)
  intro x hx
  change 1 - c*x ≠ 0
  rcases hx.1.eq_or_lt with h | h
  · simp [← h]
  · linarith [mul_lt_mul_of_pos_right hc h, hx.2]

theorem phase_cont (m : ℕ) (L : Bool) {r : ℕ} (hr : r = 3 ∨ r = 4) :
    ContinuousOn (phase m L r) (Icc (0:ℝ) 1) := by
  obtain ⟨h0,h1⟩ := cos_range hr
  have hd := arm_cont h1 (sin (π/r))
  have hp : ContinuousOn (angle (cos (π/r)) (sin (π/r))) (Icc (0:ℝ) 1) :=
    hd.add (arm_cont (by linarith) _)
  unfold phase
  cases L <;> by_cases he : r = 3 <;> simp only [he, ite_true, Bool.false_eq_true,
    ite_false] at * <;> fun_prop

def clearedCombo (m r : ℕ) (L : Bool) (a b z : ℝ) :=
  (K m L r).eval z - a*(K m L 2).eval z + b*(K m L 1).eval z

private theorem poly_cont (P : ℝ[X]) : Continuous (fun x => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add A B hA hB => simp only [eval_add]; exact hA.add hB
  | monomial n a => simp only [eval_monomial]; exact continuous_const.mul (continuous_id.pow _)

theorem mixed_grid {m : ℕ} (hm : 4 ≤ m) {fam : Family} {k r : ℕ} {a b c : ℝ}
    (hk : 3 ≤ index fam k) (hne : ∃ p : Perm m, stat fam p = k)
    (h : Admissible m r (left fam) a b) (hc : 0 < c)
    (he : ∀ z : ℝ, 1+z ≠ 0 → normRow m fam k z =
      c * clearedCombo m r (left fam) a b z) :
    Alternating (row m fam k) (degBound m fam) := by
  have hr : r = 3 ∨ r = 4 := h.imp And.left And.left
  have hr0 : 0 < r := by omega
  let L := left fam
  let F (v : ℝ) := c * clearedCombo m r L a b (-(v^r))
  have hf : Continuous F := by
    have hh (s : ℕ) : Continuous (fun v => (K m L s).eval (-(v^r))) :=
      (poly_cont _).comp (continuous_id.pow r).neg
    exact continuous_const.mul (((hh r).sub (continuous_const.mul (hh 2))).add
      (continuous_const.mul (hh 1)))
  have hd : 0 < degBound m fam := by unfold degBound; split <;> omega
  refine alternating_of_phase (e := m+1+(!L).toNat) hd hr0
    (first_coefficient _ _ _ hk hne) (zero_constant _ _ _ hk) hf ?_
    (phase_cont m L hr) ?_ ?_ ?_
  · intro v hv
    have hz : 1+ -(v^r) ≠ 0 :=
      ne_of_gt (by linarith [pow_lt_one₀ hv.1.le hv.2 hr0.ne'])
    unfold F L
    rw [← he _ hz, normRow, sub_eq_add_neg]
  · rcases hr with rfl | rfl <;> cases L <;> norm_num [phase, angle, arm] <;> linarith [pi_pos]
  · rw [phase_end m L hr]
    have hn : 2 * degBound m fam ≤ m+1+(!L).toNat := by
      unfold degBound L
      cases left fam <;> simp <;> omega
    have hu : 2 * (degBound m fam:ℝ) ≤ m+1+(!L).toNat := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right hu pi_pos.le]
  · intro v hv i hi _ hs
    have hsign := sample_sign hm h hv hi hs
    have heq : F v = c * ((1+v^r)^(m+2) * combo m L r a b (v^r)) := by
      have hv0 := hv.1
      unfold F clearedCombo combo H
      congr 1
      field_simp
    rw [heq, mul_left_comm, mul_left_comm ((-1:ℝ)^i)]
    have hv0 := hv.1
    exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg (by positivity) hsign)

end
end GesselZhuang.Joint
