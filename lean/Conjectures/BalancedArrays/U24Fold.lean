import Conjectures.BalancedArrays.U24Box
import Conjectures.BalancedArrays.U24Moment

namespace BalancedArrays.U24.Shell
noncomputable section
open Real

variable {x r u C Q P s H : ℝ} {n : ℕ}

/-! The exact half of the torus, with half weight on the
part where the two orientations coincide. -/
open MeasureTheory Set
open scoped ComplexConjugate

def freq (v : Space) := sine2 (v 0) (v 1) (v 2)
def cosine (v : Space) := cp (v 0) (v 1) (v 2)
def sine (v : Space) := sp (v 0) (v 1) (v 2)

def portion (v : Space) : ℝ :=
  if freq v < 3/2 then 1 else if 3/2 < freq v then 0 else 1/2

def mask := box.indicator portion
def half : Space := WithLp.toLp 2 fun _ => π/2

lemma freq_period (v : Space) (i : Fin 3) : freq (v+shift i π) = freq v := by
  fin_cases i <;> simp [freq,sine2,len2,shift,sin_add_pi]

lemma cosine_period (v : Space) (i : Fin 3) : cosine (v+shift i π) = -cosine v := by
  fin_cases i <;> simp [cosine,cp,shift,cos_add_pi]

lemma sine_period (v : Space) (i : Fin 3) : sine (v+shift i π) = -sine v := by
  fin_cases i <;> simp [sine,sp,shift,sin_add_pi]

lemma freq_half (v : Space) : freq (v+half) = 3-freq v := by
  simp [freq,sine2,len2,half,sin_add,cos_sq'];ring

lemma portion_half (v : Space) : portion (v+half) = 1-portion v := by
  unfold portion
  rw [freq_half]
  split_ifs <;> linarith

lemma portion_range (v : Space) : 0 ≤ portion v ∧ portion v ≤ 1 := by
  unfold portion; split_ifs <;> norm_num

lemma portion_meas : Measurable portion := by
  have he : Measurable freq := by unfold freq sine2 len2; fun_prop
  unfold portion
  exact Measurable.ite (measurableSet_lt he measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const he) measurable_const measurable_const)

lemma portion_int : IntegrableOn portion box := by
  apply Integrable.mono' (integrableOn_const (C:=(1:ℝ)) box_finite)
    portion_meas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs,abs_of_nonneg (portion_range v).1]
    exact (portion_range v).2

lemma fold {f : Space → ℝ} (hf : Period f) (hc : Continuous f)
    (hh : ∀ v, f (v+half) = f v) :
    2*(∫ v, mask v*f v) = ∫ v in box, f v := by
  let g (v : Space) := portion v*f v
  have hg : Period g := by intro v i;unfold g portion;rw [freq_period,hf]
  have hi : IntegrableOn g box := by
    apply Integrable.mono' (box_integrable hc).norm
      (portion_meas.mul hc.measurable).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro v
    change ‖portion v * f v‖ ≤ ‖f v‖
    rw [norm_mul,Real.norm_eq_abs (portion v),abs_of_nonneg (portion_range v).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (portion_range v).2
  have hp (i : Fin 3) : 0 ≤ half i ∧ half i ≤ π := by
    change 0 ≤ π/2 ∧ π/2 ≤ π; constructor <;> linarith [pi_pos]
  have H := (hg.three hi half hp).2
  have he (v : Space) : g (v+half) = f v-g v := by unfold g;rw [portion_half,hh];ring
  simp_rw [he] at H
  rw [integral_sub (box_integrable hc) hi] at H
  have hd : (fun v => mask v*f v) = box.indicator g := by
    funext v
    by_cases h : v ∈ box <;> simp [mask,h,g]
  rw [hd,integral_indicator measurable_box]
  linarith

lemma mask_cut : Cut mask := by
  refine ⟨?_,?_,?_,(integrable_indicator_iff measurable_box).mpr portion_int,?_⟩
  · intro v
    by_cases h : v ∈ box
    · simpa [mask,h] using portion_range v
    simp [mask,h]
  · intro v he
    have h : v ∈ box := by by_contra hh; simp [mask,hh] at he
    have hh (i : Fin 3) := abs_le.mpr ⟨(h i).1,(h i).2.le⟩
    refine ⟨hh 0,hh 1,hh 2,?_⟩
    change freq v ≤ 3/2
    by_contra! hq
    have hn : ¬freq v < 3/2 := by linarith
    simp [mask,h,portion,hq,hn] at he
  · intro v hv
    have h : v ∈ box := by
      intro i
      have hh : |v i| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
      have he : ‖v‖ < π/2 := by nlinarith [pi_gt_three]
      exact ⟨(abs_lt.mp (hh.trans_lt he)).1.le,(abs_lt.mp (hh.trans_lt he)).2⟩
    rw [length_sq] at hv
    have hh : freq v < 3/2 :=
      (sine_bounds (show len2 (v 0) (v 1) (v 2) ≤ 3/2 by linarith)).2.1.trans_lt (by linarith)
    simp [mask,h,portion,hh]
  have H := fold (f:=fun _ => 1) (fun _ _ => rfl) continuous_const (fun _ => rfl)
  simp only [mul_one,setIntegral_const,smul_eq_mul,real_box] at H
  linarith

def atom (u : ℝ) (m : ℕ) (e C H : ℝ) := (point u e C H ^ m).re

def four (u : ℝ) (m : ℕ) (v : Space) :=
  let e := modeQ (freq v)
  let c := cosine v
  let h := sine v
  atom u m e c h + atom u m e c (-h) + (atom u m e (-c) h + atom u m e (-c) (-h))

lemma four_per (u : ℝ) (m : ℕ) : Period (four u m) := by
  intro v i
  simp only [four,freq_period,cosine_period,sine_period,neg_neg]
  ring

lemma four_cont (u : ℝ) (m : ℕ) : Continuous (four u m) := by
  unfold four atom point modeQ freq cosine sine cp sp sine2 len2
  dsimp only
  fun_prop

lemma four_half (u : ℝ) (m : ℕ) (v : Space) : four u m (v+half) = four u m v := by
  have hc : cosine (v+half) = -sine v := by simp [cosine,cp,sine,sp,half,cos_add]
  have hs : sine (v+half) = cosine v := by simp [cosine,cp,sine,sp,half,sin_add]
  have he : modeQ (freq (v+half)) = -modeQ (freq v) := by rw [freq_half];unfold modeQ;ring
  have ht (e c h : ℝ) : atom u m (-e) c h = atom u m e h c := by
    have h' : point u (-e) c h = conj (point u e h c) := by
      unfold point ray
      apply Complex.ext <;> simp [pow_two] <;> ring
    simp only [atom,h',← map_pow,Complex.conj_re]
  simp only [four,he,hc,hs,neg_neg,ht]
  ring

lemma mean_re (hu : 0 < u) (m : ℕ) :
    2*(peak u^m * mean mask u m).re = ∫ v in box, four u m v := by
  rw [← fold (four_per u m) (four_cont u m) (four_half u m)]
  have hi := mask_cut.int (continuous_row u m)
  have he : (∫ v, (peak u^m * (mask v • row u m v)).re) =
      (∫ v, peak u^m * (mask v • row u m v)).re := integral_re (hi.const_mul _)
  rw [mean,← integral_const_mul,← he]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  dsimp only
  rw [mul_smul_comm,Complex.real_smul,Complex.re_ofReal_mul]
  have h (z : ℂ) : peak u^m * (z / peak u)^m = z^m := by
    rw [← mul_pow,mul_div_cancel₀ _ (norm_pos_iff.mp (norm_pos hu))]
  simp only [row,symbol,lift,one_mul,neg_mul,mul_add,h,Complex.add_re,four,atom,freq,cosine,sine]

end
end BalancedArrays.U24.Shell
