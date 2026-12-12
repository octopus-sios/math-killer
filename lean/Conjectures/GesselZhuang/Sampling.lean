import Conjectures.GesselZhuang.Grid
import Conjectures.GesselZhuang.Mixed

/-!
# Sampling by phase, including a possible endpoint at minus infinity

No monotonicity of the phase is needed. Walk backwards, using the
intermediate value theorem up to the sample just found, and perturb
to the left inside each strict sign region.
-/
namespace GesselZhuang.Joint
open Real Set Filter Topology Polynomial
noncomputable section

private theorem walk {F ψ : ℝ → ℝ} (hf : Continuous F)
    (hc : ContinuousOn ψ (Icc 0 1))
    (h0 : ψ 0 < 2*π)
    {d : ℕ} (h1 : d*π ≤ ψ 1)
    (hs : ∀ v ∈ Ioc (0:ℝ) 1, ∀ i : ℕ, 1 ≤ i → i < d →
      ψ v = (i+1 : ℝ)*π → (-1:ℝ)^i * F v < 0)
    (hstart : ∀ u : ℝ, 0 < u → ∃ t, 0 < t ∧ t < u ∧ F t < 0) :
    ∃ v : ℕ → ℝ, (∀ i, i < d → v i ∈ Ioo (0:ℝ) 1 ∧ (-1:ℝ)^i * F (v i) < 0) ∧
      ∀ i, i+1 < d → v i < v (i+1) := by
  suffices hh : ∀ k : ℕ, k ≤ d → ∀ u ∈ Ioc (0:ℝ) 1, k*π ≤ ψ u →
      ∃ v : ℕ → ℝ, (∀ i, i < k → v i ∈ Ioo 0 u ∧ (-1:ℝ)^i * F (v i) < 0) ∧
        ∀ i, i+1 < k → v i < v (i+1) from hh d le_rfl 1 ⟨zero_lt_one, le_rfl⟩ h1
  intro k
  induction k with
  | zero =>
    intro _ _ _ _
    exact ⟨fun _ => 0, by simp⟩
  | succ k ih =>
    intro hd u hu hk
    by_cases h : k = 0
    · obtain ⟨t,hp,ht,he⟩ := hstart _ hu.1
      refine ⟨fun _ => t, ?_, by simp [h]⟩
      intro i hi
      have : i = 0 := by omega
      simp [this, hp, ht, he]
    have hn : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hl : ψ 0 < (k+1:ℝ)*π := by nlinarith [Real.pi_pos]
    have hsub : Icc (0:ℝ) u ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hu.2
    rw [Nat.cast_succ] at hk
    obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc hu.1.le (hc.mono hsub)
      (show (k+1:ℝ)*π ∈ Icc (ψ 0) (ψ u) from ⟨hl.le,hk⟩)
    have hp : 0 < w := lt_of_le_of_ne hw.1 (by intro e; rw [← e] at hw'; linarith)
    have hs' := hs w ⟨hp, hw.2.trans hu.2⟩ k (by omega) hd hw'
    have hcont : ContinuousWithinAt ψ (Icc 0 1) w := hc w (hsub hw)
    have he : ∀ᶠ x in 𝓝[<] w, (k:ℝ)*π < ψ x := by
      have hwc : Icc (0:ℝ) 1 ∈ 𝓝[<] w := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Ioi_mem_nhds hp)] with x hx hx'
        exact ⟨le_of_lt hx', le_trans (le_of_lt hx) (hsub hw).2⟩
      have ht : Tendsto ψ (𝓝[<] w) (𝓝 (ψ w)) :=
        hcont.tendsto.mono_left (nhdsWithin_le_of_mem hwc)
      exact ht.eventually (Ioi_mem_nhds (by rw [hw']; linarith [Real.pi_pos] :
        (k:ℝ)*π < ψ w))
    have hsign : ∀ᶠ x in 𝓝[<] w, (-1:ℝ)^k * F x < 0 :=
      ((continuous_const.mul hf).continuousWithinAt).eventually (Iio_mem_nhds hs')
    have hb : ∀ᶠ t in 𝓝[<] w, t < w ∧ 0 < t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds hp)] with x hx hx'
      exact ⟨hx,hx'⟩
    obtain ⟨t, ⟨ht, ht'⟩, he', ht0⟩ := ((he.and hsign).and hb).exists
    have htu : t < u := lt_of_lt_of_le he' hw.2
    obtain ⟨v,hv,hm⟩ := ih (by omega) t ⟨ht0, (htu.le.trans hu.2)⟩ ht.le
    refine ⟨fun i => if i = k then t else v i, ?_, ?_⟩
    · intro i hi
      dsimp only
      split
      · subst i; exact ⟨⟨ht0, htu⟩, ht'⟩
      · obtain ⟨⟨hpos,hlt⟩,hsign'⟩ := hv i (by omega)
        exact ⟨⟨hpos,hlt.trans htu⟩,hsign'⟩
    · intro i hi
      dsimp only
      rw [ite_eq_right (by omega : i ≠ k)]
      split
      · exact (hv i (by omega)).1.2
      · exact hm i (by omega)

private theorem tangent_near {P : ℝ[X]} (hp : P.coeff 1 > 0) (hz : P.coeff 0 = 0)
    {r : ℕ} (hr : 0 < r) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), P.eval (T (-(v^r))) < 0 := by
  obtain ⟨Q,hq⟩ := (Polynomial.X_dvd_iff.mpr hz)
  have he : 0 < Q.eval 0 := by
    rw [hq] at hp
    simpa [coeff_X_mul, coeff_zero_eq_eval_zero] using hp
  have hc : Continuous (fun x => Q.eval x) := by
    clear hq he
    induction Q using Polynomial.induction_on' with
    | add A B hA hB => simp only [eval_add]; exact hA.add hB
    | monomial n a => simp only [eval_monomial]; exact continuous_const.mul (continuous_id.pow _)
  have ht : ContinuousAt (fun v => T (-(v^r))) 0 := by
    unfold T
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simp [zero_pow hr.ne']
  have ht' : Tendsto (fun v => T (-(v^r))) (𝓝[>] 0) (𝓝 0) := by
    simpa [T, zero_pow hr.ne'] using (ht.continuousWithinAt (s := Ioi 0)).tendsto
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1)), (hc.continuousAt.tendsto.comp ht').eventually
      (Ioi_mem_nhds he)] with v hv h1 hv'
  rw [hq, eval_mul, eval_X]
  have hv0 : 0 < v := hv
  have hl := pow_lt_one₀ hv0.le (show v < 1 from h1) hr.ne'
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
    (neg_neg_of_pos (pow_pos hv0 r))) (sq_pos_of_pos (by linarith))) hv'

/-- The phase argument may use the closed endpoint v=1 even if T(-1)
is not a finite sample. -/
theorem alternating_of_phase {P : ℝ[X]} {d r e : ℕ}
    (hd : 0 < d) (hr : 0 < r) (hp : 0 < P.coeff 1) (hz : P.coeff 0 = 0)
    {F ψ : ℝ → ℝ} (hf : Continuous F)
    (eval : ∀ v ∈ Ioo (0:ℝ) 1, F v = (1-v^r)^e * P.eval (T (-(v^r))))
    (hc : ContinuousOn ψ (Icc 0 1))
    (h0 : ψ 0 < 2*π) (h1 : d*π ≤ ψ 1)
    (hs : ∀ v ∈ Ioc (0:ℝ) 1, ∀ i : ℕ, 1 ≤ i → i < d →
      ψ v = (i+1 : ℝ)*π → (-1:ℝ)^i * F v < 0) :
    Alternating P d := by
  have start (u : ℝ) (hu : 0 < u) : ∃ t, 0 < t ∧ t < u ∧ F t < 0 := by
    have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < u ∧ t < 1 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with x hx hx' hx''
      exact ⟨hx,hx',hx''⟩
    obtain ⟨t,ht,ht',hlo,hhi⟩ := ((tangent_near hp hz hr).and hb).exists
    have hpos : 0 < t := ht'
    have hlt : t < 1 := hhi
    refine ⟨t,hpos,hlo,?_⟩
    rw [eval _ ⟨hpos,hlt⟩]
    exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr (pow_lt_one₀ hpos.le hlt hr.ne')) _) ht
  obtain ⟨v,hv,hm⟩ := walk hf hc h0 h1 hs start
  refine ⟨fun i => T (-(v i ^ r)), ?_, ?_, ?_⟩
  · have h := (hv 0 hd).1
    have hlt := pow_lt_one₀ h.1.le h.2 hr.ne'
    unfold T
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
      (neg_neg_of_pos (pow_pos h.1 r))) (sq_pos_of_pos (by linarith))
  · intro i hi
    have hi' := (hv i (by omega)).1
    have hj := (hv (i+1) hi).1
    have hp' := pow_lt_pow_left₀ (hm i hi) hi'.1.le hr.ne'
    have hj' := pow_lt_one₀ hj.1.le hj.2 hr.ne'
    have hpos := pow_pos hi'.1 r
    unfold T
    rw [div_lt_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))]
    have hmul := mul_lt_mul_of_pos_right hp' (show 0 < 1 - (v i)^r * (v (i+1))^r by
      nlinarith [mul_lt_mul_of_pos_left hj' hpos])
    linarith
  · intro i hi
    obtain ⟨h,hh⟩ := hv i hi
    rw [eval _ h, mul_left_comm] at hh
    exact neg_of_mul_neg_right hh (pow_pos (sub_pos.mpr (pow_lt_one₀ h.1.le h.2 hr.ne')) _).le

end
end GesselZhuang.Joint
