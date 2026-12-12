import Conjectures.BalancedArrays.U24Positive

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! Translation of an integrable periodic function over a
half-open cube, with an explicit one-coordinate wrap. -/
open MeasureTheory Set

def box : Set Space := {v | ∀ i : Fin 3, -(π/2) ≤ v i ∧ v i < π/2}

lemma measurable_box : MeasurableSet box := by
  have he : box = ⋂ i : Fin 3, {v : Space | -(π/2) ≤ v i ∧ v i < π/2} := by
    ext; simp [box]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  exact (measurableSet_le measurable_const (by fun_prop : Measurable (fun v : Space => v i))).inter
    (measurableSet_lt (by fun_prop : Measurable (fun v : Space => v i)) measurable_const)

lemma box_measure : volume box = ENNReal.ofReal π ^ 3 := by
  let a (_ : Fin 3) := -(π/2)
  let b (_ : Fin 3) := π/2
  have he : box = WithLp.ofLp ⁻¹' (univ.pi (fun i => Ico (a i) (b i))) := by
    ext; simp [box,a,b,Set.mem_pi]
  rw [he,(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico]
  simp [a,b,show π/2- -(π/2) = π by ring]

lemma real_box : volume.real box = π^3 := by
  rw [Measure.real,box_measure,ENNReal.toReal_pow,ENNReal.toReal_ofReal pi_pos.le]

lemma box_finite : volume box ≠ ⊤ := by rw [box_measure]; finiteness

lemma box_integrable {f : Space → ℝ} (hf : Continuous f) : IntegrableOn f box := by
  apply (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:Space) π)).mono_set
  intro v hv
  have he (i : Fin 3) : v i^2 ≤ (π/2)^2 := by
    have hh := hv i
    nlinarith
  rw [Metric.mem_closedBall,dist_zero_right]
  apply le_of_sq_le_sq _ pi_pos.le
  rw [length_sq,len2]
  linarith only [he 0,he 1,he 2,sq_nonneg π]

def shift (i : Fin 3) (a : ℝ) : Space := WithLp.toLp 2 fun j => if j=i then a else 0

lemma shift_i (i : Fin 3) (a : ℝ) : shift i a i = a := by simp [shift]

lemma shift_ne {i j : Fin 3} (h : j ≠ i) (a : ℝ) : shift i a j = 0 := by
  simp [shift,h]

def Period (f : Space → ℝ) := ∀ (v : Space) (i : Fin 3), f (v+shift i π) = f v

variable {f : Space → ℝ} {a : ℝ}

lemma Period.translate (hp : Period f) (z : Space) : Period (fun v => f (v+z)) := by
  intro v i
  dsimp only
  rw [add_right_comm]; exact hp _ _

private lemma inside (v : Space) (i : Fin 3) (a : ℝ) :
    v+shift i a ∈ box ↔ ((∀ j, j ≠ i → -(π/2) ≤ v j ∧ v j < π/2) ∧
      -(π/2) ≤ v i + a ∧ v i + a < π/2) := by
  simp only [box,mem_ofPred_eq,PiLp.add_apply]
  constructor
  · intro h
    exact ⟨fun j hj => by simpa [shift_ne hj] using h j,by simpa [shift_i] using h i⟩
  rintro ⟨h,h'⟩ j
  by_cases hj : j = i
  · subst j; simpa [shift_i] using h'
  simpa [shift_ne hj] using h j hj

set_option maxHeartbeats 800000 in
lemma Period.axis (hp : Period f) (hf : IntegrableOn f box) (i : Fin 3)
    (ha : 0 ≤ a) (ha' : a ≤ π) :
    IntegrableOn (fun v => f (v+shift i a)) box ∧
    (∫ v in box, f (v+shift i a)) = ∫ v in box, f v := by
  let B := box ∩ {v : Space | v i < a-π/2}
  have hm : MeasurableSet B := measurable_box.inter
    (measurableSet_lt (by fun_prop : Measurable (fun v : Space => v i)) measurable_const)
  let F := box.indicator f
  let G := B.indicator f
  let s := shift i a
  let t := shift i (a-π)
  have he : box.indicator (fun v => f (v+s)) =
      fun v => F (v+s) - G (v+s) + G (v+t) := by
    funext v
    have hst : f (v+t) = f (v+s) := by
      have hh : t+shift i π = s := by
        ext j
        by_cases hj : j = i
        · subst j; simp [s,t,shift_i]
        simp [s,t,shift_ne hj]
      rw [← hp (v+t) i,add_assoc,hh]
    have hv : v ∈ box ↔ ((∀ j, j ≠ i → -(π/2) ≤ v j ∧ v j < π/2) ∧
        -(π/2) ≤ v i ∧ v i < π/2) := by
        have hh : shift i 0 = 0 := by ext j; simp [shift]
        simpa [hh] using inside v i 0
    have hg (z : Space) : z ∈ B ↔ z ∈ box ∧ z i < a-π/2 := Iff.rfl
    by_cases h : ∀ j, j ≠ i → -(π/2) ≤ v j ∧ v j < π/2
    · simp only [F,G,indicator,hg,hst,s,t,hv,inside,PiLp.add_apply,shift_i]
      split_ifs <;> first | ring1 | exfalso; grind only
    simp only [F,G,indicator,hg,s,t,hv,inside,h,false_and,ite_false,sub_zero,add_zero]
  have hF : Integrable F := (integrable_indicator_iff measurable_box).mpr hf
  have hG : Integrable G := (integrable_indicator_iff hm).mpr (hf.mono_set inter_subset_left)
  have h₁ := hF.comp_add_right s
  have h₂ := hG.comp_add_right s
  have h₃ := hG.comp_add_right t
  constructor
  · rw [← integrable_indicator_iff measurable_box,he]
    exact (h₁.sub h₂).add h₃
  rw [← integral_indicator measurable_box,he]
  have h₄ : Integrable (fun v => F (v+s) - G (v+s)) := h₁.sub h₂
  rw [integral_add h₄ h₃,
    integral_sub h₁ h₂,
    integral_add_right_eq_self F s,integral_add_right_eq_self G s,integral_add_right_eq_self G t,sub_add_cancel]
  exact integral_indicator measurable_box

theorem Period.three (hp : Period f) (hf : IntegrableOn f box)
    (z : Space) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ π) :
    IntegrableOn (fun v => f (v+z)) box ∧ (∫ v in box, f (v+z)) = ∫ v in box, f v := by
  let x := shift 0 (z 0)
  let y := shift 1 (z 1)
  let t := shift 2 (z 2)
  obtain ⟨h₁,H₁⟩ := hp.axis hf 0 (hz 0).1 (hz 0).2
  obtain ⟨h₂,H₂⟩ := (hp.translate x).axis h₁ 1 (hz 1).1 (hz 1).2
  obtain ⟨h₃,H₃⟩ := ((hp.translate x).translate y).axis h₂ 2 (hz 2).1 (hz 2).2
  have he : t+y+x = z := by
    ext j; fin_cases j <;> simp [x,y,t,shift]
  have hh : (fun v => f (v+z)) = fun v => f (v+t+y+x) := by
    funext v; rw [← he, ← add_assoc,← add_assoc]
  rw [hh]
  exact ⟨h₃,H₃.trans (H₂.trans H₁)⟩

end
end BalancedArrays.U24.Shell
