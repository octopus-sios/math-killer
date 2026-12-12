import Conjectures.ManickamMiklosSinghi.TripleCover
import Conjectures.ManickamMiklosSinghi.TripleShell

/-! The finite box cover implies the dimension-free shell estimate. -/
namespace ManickamMiklosSinghi.Triple
open Bernoulli Finset

theorem shell_of_cover {T : Cover} (hT : Cover.valid initial T) : Shell := by
  intro p a b c hp hu hc hb ha h8 hd hb' n w hw hv _hcap h
  let t := p*(a+b+c)
  let d := a-t
  let r := p/(1-p)
  have he : b-c ≤ 3*d := by
    unfold d t
    linarith only [mul_le_mul_of_nonneg_right hu.le (show 0 ≤ a+b+c by linarith),ha]
  have h0 : 0 < p := by linarith
  have h1 : p < 1 := by linarith
  have hq : 0 < 1-p := by linarith
  have hr : 0 < r := div_pos h0 hq
  have hr' : (1-p)*r = p := mul_div_cancel₀ _ hq.ne'
  have hl : 1/3 ≤ r := (le_div_iff₀ hq).mpr (by linarith)
  have hh : r ≤ 1/2 := (div_le_iff₀ hq).mpr (by linarith)
  have h7 : 7/10 < b := by
    have hu' : 1 ≤ 1+p*(1-p)*(b^2+c^2) := le_add_of_nonneg_right (by positivity)
    have hf := Real.sqrt_le_sqrt hu'
    rw [Real.sqrt_one] at hf
    linarith only [hf,hb']
  have o : Inside initial d b c r := by
    change d < 33/8 at hd
    constructor <;> norm_num [initial] <;> linarith only [he,hc,hb,hd,h8,h7,hl,hh]
  obtain ⟨B,hB,A,hA⟩ := Cover.sound o hT
  have hp' := Box.of_test hp hu hw hv hc hB.ch hA
  have ht : t = r*(d+b+c) := by
    apply mul_left_cancel₀ hq.ne'
    rw [← mul_assoc (1-p) r,hr']
    unfold d t
    ring
  have hle (x) : tail w p x ≤ 1 :=
    (E_ind_bounds h0.le h1.le (fun v => x < Z w p v)).2
  have hcr := credit_pair h hp hu hc hb ha (show t = p*(a+b+c) by rfl)
    (show d = a-t by rfl) hr'
  exact win_of_odds h0 h1 rfl rfl rfl
    (hp'.trans_le (hB.odds hc hh hr ht hr' hu h hle hcr hA))

end ManickamMiklosSinghi.Triple
