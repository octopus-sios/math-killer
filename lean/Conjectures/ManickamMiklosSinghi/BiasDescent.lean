import Conjectures.ManickamMiklosSinghi.BernoulliBoundary

/-! Disjoint masking reduces both targets to the last bias band. -/
namespace ManickamMiklosSinghi
open Finset Bernoulli Sampling
noncomputable section

/-- Strict exceedance with a cap, including zero weights. -/
def CappedAt (m : ℕ) (p : ℝ) : Prop :=
  ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∑ i,w i = 1 → (∀ i,w i ≤ p) →
    p < strictExceedance w p

namespace Sampling

variable {m : ℕ} {p r : ℝ}

private theorem remaining_total (w : Fin m → ℝ) (a : Cube m) :
    (∑ i, rest w a i) + ∑ i ∈ support a,w i = ∑ i,w i := by
  rw [support,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases hi : a i <;> simp [rest,hi]

private theorem remaining_win (w : Fin m → ℝ) (a v : Cube m) :
    ∑ i ∈ support v,rest w a i = ∑ i ∈ support (mask a v),w i := by
  simp only [support,sum_filter]
  exact sum_congr rfl fun i _ => by
    cases hi : a i <;> cases hj : v i <;> simp [rest,mask,hi,hj]

private theorem conditional (hp : 0 < p) (hr : 0 < r) (hr' : r ≤ 1) (he : (1-p)*r=p)
    (ih : CappedAt m r) (w : Fin m → ℝ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i=1)
    (hcap : ∀ i,w i ≤ p) (a : Cube m) (ha : a ∉ winSet p w) :
    r < E r (fun v => ind (mask a v ∈ winSet p w)) := by
  let M := ∑ i,rest w a i
  have hl : ∑ i ∈ support a,w i ≤ p := le_of_not_gt fun h =>
    ha (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hc : 1-p ≤ M := by
    unfold M
    linarith only [remaining_total w a,hs,hl]
  have hM : p ≤ r*M := by nlinarith only [he,mul_le_mul_of_nonneg_left hc hr.le]
  have hm : 0 < M := pos_of_mul_pos_right (hp.trans_le hM) hr.le
  let u := fun i => rest w a i/M
  have h0 (i) : 0 ≤ u i := by
    apply div_nonneg _ hm.le
    unfold rest
    split <;> simp [hw]
  have h1 (i) : u i ≤ r := by
    apply (div_le_iff₀ hm).mpr
    apply le_trans _ hM
    unfold rest
    split
    · exact hp.le
    · exact hcap i
  have hwin := ih u h0 (by unfold u; rw [← sum_div]; exact div_self hm.ne') h1
  rw [← pr_eq] at hwin
  apply hwin.trans_le
  unfold pr
  apply E_mono hr.le hr'
  intro v
  by_cases hv : v ∈ winSet r u
  · have hh : r < ∑ i ∈ support v,u i := (mem_filter.mp hv).2
    unfold u at hh
    rw [← sum_div,lt_div_iff₀ hm,remaining_win] at hh
    have hh' : mask a v ∈ winSet p w := mem_filter.mpr ⟨mem_univ _,hM.trans_lt hh⟩
    simp [ind,hv,hh']
  · simp only [ind,hv,ite_false]
    exact (ind_bounds _).1

/-- When A loses, rescale the remaining weights by their total, at least
1-p. Thus they satisfy the new cap r=p/(1-p). Strictness follows already
from the empty pattern, of positive mass. -/
theorem descend (hp : 0 < p) (hp' : p < 1) (hr : 0 < r) (hr' : r ≤ 1)
    (he : (1-p)*r=p) (ih : CappedAt m r) : CappedAt m p := by
  intro w hw hs hcap
  let f := fun a => ind (a ∈ winSet p w)
  let g := fun a => r*(1-f a)
  have ha (a : Cube m) (hl : a ∉ winSet p w) : g a < T r f a := by
    have hf : g a = r := by simp [g,f,ind,hl]
    rw [hf]
    exact conditional hp hr hr' he ih w hw hs hcap a hl
  have hb (a : Cube m) : g a ≤ T r f a := by
    by_cases h : a ∈ winSet p w
    · have h0 : g a = 0 := by simp [g,f,ind,h]
      rw [h0]
      exact E_nn hr.le hr' (fun _ => (ind_bounds _).1)
    · exact (ha _ h).le
  have hlt : E p g < E p (T r f) := by
    unfold E
    apply sum_lt_sum
    · exact fun a _ => mul_le_mul_of_nonneg_left (hb a) (mass_nn hp.le hp'.le a)
    · let z : Cube m := fun _ => false
      refine ⟨z,mem_univ _,mul_lt_mul_of_pos_left (ha z ?_) ?_⟩
      · intro hz
        have ht := (mem_filter.mp hz).2
        simp [z,support] at ht
        linarith
      · simp only [Bernoulli.mass,z,Bool.false_eq_true,ite_false]
        exact prod_pos fun _ _ => sub_pos.mpr hp'
  rw [E_T he] at hlt
  unfold g at hlt
  rw [E_mul,E_sub,E_const] at hlt
  rw [← pr_eq]
  change p < E p f
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+r by positivity)
  nlinarith only [hlt,he]

theorem bias_step {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 1/4) (h : ∀ y, s ≤ y → y < 1/3 → CappedAt m y) :
    ∀ y, s/(1+s) ≤ y → y < 1/3 → CappedAt m y := by
  intro y hl hu
  by_cases hyg : s ≤ y
  · exact h y hyg hu
  have hy : 0 < y := (div_pos hs (by positivity)).trans_le hl
  have hd : 0 < 1-y := by linarith
  let z := y/(1-y)
  have hz : s ≤ z := by
    apply (le_div_iff₀ hd).mpr
    nlinarith only [(div_le_iff₀ (by positivity : 0 < 1+s)).mp hl]
  have hzu : z < 1/3 := by
    apply (div_lt_iff₀ hd).mpr
    linarith
  exact descend hy (by linarith) (hs.trans_le hz) (by linarith)
    (mul_div_cancel₀ _ hd.ne') (h z hz hzu)

end Sampling

def LastBand : Prop := ∀ m p, 1/4 ≤ p → p < 1/3 → CappedAt m p

theorem surplus_of_last_band (h : LastBand) (m : ℕ) (q : ℝ) (hq : q < 1/3) :
    Surplus m q := by
  have b5 := bias_step (by norm_num : (0:ℝ) < 1/4) le_rfl (h m)
  norm_num at b5
  have b6 := bias_step (by norm_num : (0:ℝ) < 1/5) (by norm_num) b5
  norm_num at b6
  have b7 := bias_step (by norm_num : (0:ℝ) < 1/6) (by norm_num) b6
  norm_num at b7
  exact fun p w hl hu => b7 p hl (hu.trans_lt hq) w

theorem milojevicSudakov_of_last_band (h : LastBand) :
    milojevicSudakovConjectureOne ∧ milojevicSudakovConjectureThree :=
  ⟨milojevicSudakovOne_of_surplus (surplus_of_last_band h),
    milojevicSudakovThree_of_surplus (surplus_of_last_band h)⟩

end
end ManickamMiklosSinghi
