import Conjectures.ManickamMiklosSinghi.OneException

/-!
Expose three coordinates in a minimal counterexample at a fixed bias.
Two auxiliary tests on the remaining sum are then free: its central
probability, and a comparison at *any* pair of opposite thresholds.
The latter uses one new coordinate and so is still a smaller instance.
-/
namespace ManickamMiklosSinghi
open Finset Bernoulli
noncomputable section
namespace Triple

variable {n : ℕ} {p : ℝ}

def tail (w : Fin n → ℝ) (p t : ℝ) := E p (fun v => ind (t < Z w p v))

theorem tail_anti (hp : 0 ≤ p) (hp' : p ≤ 1) (w : Fin n → ℝ) :
    Antitone (tail w p) := by
  intro x y hxy
  apply E_mono hp hp'
  intro v
  unfold ind
  split_ifs <;> norm_num1
  all_goals linarith

theorem tail_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (w : Fin n → ℝ) (t : ℝ) :
    0 ≤ tail w p t :=
  E_nn hp hp' fun _ => (ind_bounds _).1

theorem tail_cons (w : Fin n → ℝ) (p t a : ℝ) :
    tail (Fin.cons a w) p t =
      (1-p)*tail w p (t+p*a) + p*tail w p (t+p*a-a) := by
  unfold tail
  rw [E_succ,← E_mul,← E_mul,← E_add]
  apply E_congr
  intro v
  have h0 : (t < a*(0-p)+Z w p v) ↔ t+p*a < Z w p v := by
    constructor <;> intro <;> linarith
  have h1 : (t < a*(1-p)+Z w p v) ↔ t+p*a-a < Z w p v := by
    constructor <;> intro <;> linarith
  simp only [Z_cons,atom,Fin.cons_zero,Fin.cons_succ,Bool.false_eq_true,ite_true,ite_false,h0,h1]

def mix (F : ℝ → ℝ) (p a b c : ℝ) : ℝ :=
  let t := p*(a+b+c)
  let q := 1-p
  q^3*F t + p*q^2*(F (t-a)+F (t-b)+F (t-c)) +
    p^2*q*(F (t-b-c)+F (t-a-c)+F (t-a-b)) + p^3*F (t-a-b-c)

theorem win_mix (w : Fin n → ℝ) (p a b c : ℝ) :
    win (Fin.cons a (Fin.cons b (Fin.cons c w))) p = mix (tail w p) p a b c := by
  change tail _ p 0 = _
  simp only [tail_cons,mix]
  ring_nf

theorem of_capped (hp : 0 < p) (hp' : p < 1) (ih : CappedAt n p)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i,w i) :
    p ≤ win w p := by
  let s := ∑ i,w i
  let u := fun i => w i/s
  have hu : ∀ i, 0 ≤ u i := fun i => div_nonneg (hw _) hs.le
  have he : ∑ i,u i = 1 := by unfold u; rw [← sum_div]; exact div_self hs.ne'
  rw [← win_div _ _ s hs,← Small.eq_win u p he]
  by_cases hc : ∀ i, u i ≤ p
  · exact (ih u hu he hc).le
  obtain ⟨i,hi⟩ := not_forall.mp hc
  exact strict_of_heavy u p hp.le hp'.le hu i (lt_of_not_ge hi)

/-- Denote by F the tail at strict thresholds. The two inequalities
are necessary for a minimal counterexample, independently of any
regularity of the weights. -/
structure Credit (p : ℝ) (F : ℝ → ℝ) : Prop where
  mono : Antitone F
  nn : ∀ t, 0 ≤ F t
  central : p ≤ F 0
  opposite : ∀ d : ℝ, 0 ≤ d → p ≤ (1-p)*F (p*d)+p*F (p*d-d)

theorem credit (hp : 0 < p) (hp' : p < 1)
    (ih : CappedAt n p) (ih' : CappedAt (n+1) p)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i,w i) : Credit p (tail w p) := by
  refine ⟨tail_anti hp.le hp'.le w,tail_nonneg hp.le hp'.le w,
    of_capped hp hp' ih w hw hs,?_⟩
  intro d hd
  have h : p ≤ tail (Fin.cons d w) p 0 :=
    of_capped hp hp' ih' _ (by intro i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [hd,hw])
      (by rw [Fin.sum_univ_succ]; simpa using add_pos_of_nonneg_of_pos hd hs)
  rwa [tail_cons,zero_add] at h

variable {F : ℝ → ℝ} {a b c : ℝ}

theorem first_two (h : Credit p F) (hp : 0 < p) (hu : p < 1/3)
    (hc : 0 ≤ c) (hb : c ≤ b) (ha : b ≤ a) :
    let t := p*(a+b+c)
    2*p ≤ F (t-a) + F (t-b) := by
  let t := p*(a+b+c)
  have hq : 0 < 1-p := by linarith
  have hx : t ≤ a := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_right hu.le (show 0 ≤ a+b+c by linarith),ha,hb]
  have h1 := h.central.trans (h.mono (sub_nonpos.mpr hx))
  by_cases hy : t ≤ b
  · exact (two_mul p).trans_le (add_le_add h1 (h.central.trans (h.mono (sub_nonpos.mpr hy))))
  let d := (t-b)/p
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr (le_of_not_ge hy)) hp.le
  have hd' : p*d = t-b := mul_div_cancel₀ _ hp.ne'
  have he : t-a ≤ p*d-d := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_sub p (p*d),hd']
    unfold t
    linarith only [mul_le_mul_of_nonneg_right hu.le (show 0 ≤ 2*b+c by linarith),hb]
  have h2 := h.opposite d hd
  have h3 := mul_le_mul_of_nonneg_left (h.mono he) hp.le
  rw [hd'] at h2 h3
  dsimp only
  apply le_of_mul_le_mul_left _ hq
  change (1-p)*(2*p) ≤ (1-p)*(F (t-a)+F (t-b))
  linarith only [h2,h3,mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-2*p by linarith)]

end Triple
end
end ManickamMiklosSinghi
