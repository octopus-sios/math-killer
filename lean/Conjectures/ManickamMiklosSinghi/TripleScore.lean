import Conjectures.ManickamMiklosSinghi.TripleBox

/-! Interpretation of the swept payoff. The two drift terms have
zero expectation, and all signed hinges have nonpositive expectation. -/
namespace ManickamMiklosSinghi.Triple.Box
open Curve Bernoulli Finset

noncomputable section

def score (b : Box) (a : Test) (F : ℝ → ℝ) :=
  let x := (b.r:ℝ)/192
  let y := (b.R:ℝ)/192
  let s := (a.s:ℝ)/1920
  let u := (a.u:ℝ)/640
  let d := F (pt (-192*b.l))
  (4-4*y)*F (pt b.top) + (1-s)*F (pt b.mid) + F (pt b.low) + x*F (pt b.pair) +
    (1-x*s)*d + y*F (pt (-192*(b.l+b.v))) + y*F (pt (-192*(b.l+b.e))) +
    y^2*F (pt (-192*(b.l+b.v+b.e))) - (1+y)^2 + s*x + u*(2*x/3-d)

variable {n : ℕ} {p c : ℝ} {w : Fin n → ℝ} {b : Box} {a : Test}

private theorem exp_drift (hv : p*(1-p)*W w 2 = 1) (m v g : ℤ) :
    E p (fun y => (drift m v g).ev (Z w p y)) = g := by
  obtain ⟨h0,h1,_⟩ := moments w p
  rw [hv] at h1
  simp only [ev_drift,E_add,E_mul,E_sub,E_const]
  rw [h0,h1]
  ring

private theorem exp_step (w : Fin n → ℝ) (p : ℝ) (t g : ℤ) :
    E p (fun y => (step t g).ev (Z w p y)) = (g:ℝ)*tail w p (pt t) := by
  simp only [ev_step,E_mul,tail]

set_option maxHeartbeats 800000 in
private theorem exp_payoff (hv : p*(1-p)*W w 2 = 1) (b : Box) (a : Test) :
    E p (fun y => (b.payoff a).ev (Z w p y)) =
      368640000*b.score a (tail w p) := by
  simp only [payoff,ev_plus,E_add,exp_drift hv,exp_step,credit,score]
  push_cast
  ring

theorem of_test (hp : 1/4 < p) (hu : p < 1/3)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ c) (hv : p*(1-p)*W w 2 = 1)
    (hc : 0 < c) (hf : 192*c ≤ b.f) (ht : b.test a) :
    0 < b.score a (tail w p) := by
  simp only [test,Bool.and_eq_true] at ht
  have hn : 0 ≤ b.f := by exact_mod_cast (le_trans (by positivity : 0 ≤ 192*c) hf)
  have hj : (1-p)*c ≤ pt (144*b.f) := by
    norm_num [pt,U]
    linarith only [hf,mul_le_mul_of_nonneg_right hp.le hc.le]
  have hk : p*c ≤ pt (64*b.f) := by
    norm_num [pt,U]
    linarith only [hf,mul_le_mul_of_nonneg_right hu.le hc.le]
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have hh := sweep_expect hp0 hp1 w
    (s := plus (b.payoff a) (costs (144*b.f) (64*b.f) a.knots)) ht.2
  simp only [ev_plus,E_add,exp_payoff hv] at hh
  have he := costs_expect hp0.le hp1.le hw hv (by omega : 0 ≤ 144*b.f)
    (by omega : 0 ≤ 64*b.f) hj hk a.knots
  linarith only [hh,he]

end
end ManickamMiklosSinghi.Triple.Box
