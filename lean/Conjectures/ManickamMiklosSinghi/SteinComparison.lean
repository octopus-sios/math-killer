import Conjectures.ManickamMiklosSinghi.SteinScalar

/-!
A finite-difference comparison implies a probability estimate for any
finite weighted Bernoulli sum with bounded standardized increments.
-/
namespace ManickamMiklosSinghi.Stein
open Finset Bernoulli
noncomputable section

def term (v z t : ℝ) (F G : ℝ → ℝ) := z*F (t+z) - v*G (t+z)
def err (p a x : ℝ) (F G : ℝ → ℝ) :=
  p*(1-p)*a*(F (x+a)-F x - a*((1-p)*G x+p*G (x+a)))

def gap {n} (p : ℝ) (w : Fin n → ℝ) (t : ℝ) (F G : ℝ → ℝ) :=
  E p (fun v => term (p*(1-p)*W w 2) (Z w p v) t F G)

private theorem split_scalar (p a v t z : ℝ) (F G : ℝ → ℝ) :
    (1-p)*term (p*(1-p)*(a^2+v)) (a*(0-p)+z) t F G +
      p*term (p*(1-p)*(a^2+v)) (a*(1-p)+z) t F G =
    ((1-p)*term (p*(1-p)*v) z (t-p*a) F G +
      p*term (p*(1-p)*v) z (t-p*a+a) F G) +
      err p a (t-p*a+z) F G := by
  unfold term err
  rw [show t+(a*(0-p)+z)=t-p*a+z by ring,
    show t+(a*(1-p)+z)=t-p*a+z+a by ring, show t-p*a+a+z=t-p*a+z+a by ring]
  ring

theorem gap_split {n} (p : ℝ) (w : Fin (n+1) → ℝ) (t : ℝ) (F G : ℝ → ℝ) :
    let a := w 0
    let u := fun i : Fin n => w i.succ
    gap p w t F G =
      ((1-p)*gap p u (t-p*a) F G + p*gap p u (t-p*a+a) F G) +
        E p (fun v => err p a (t-p*a+Z u p v) F G) := by
  dsimp only [gap]
  rw [E_succ,← E_mul,← E_mul,← E_add,← E_add]
  apply E_congr
  intro v
  simp only [W_succ w,Z_cons,atom,Bool.false_eq_true,ite_true,ite_false]
  exact split_scalar _ _ _ _ _ _ _

/-- Sufficient test for strict comparison. No division by probabilities
of individual events; the two functions can also depend on the bias. -/
theorem compare {n} (p b : ℝ) (hp : 0 < p) (hq : p < 1)
    (F G : ℝ → ℝ) (test : ∀ x a : ℝ, 0 < a → a ≤ b →
      a*((1-p)*G x+p*G (x+a)) < F (x+a)-F x)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ b) (t : ℝ) :
    0 ≤ gap p w t F G ∧ ((∃ i, 0 < w i) → 0 < gap p w t F G) := by
  induction n generalizing t with
  | zero =>
    simp [gap,term,Z,W,E_zero_cube]
  | succ n ih =>
    let a := w 0
    let u := fun i : Fin n => w i.succ
    have hu (i : Fin n) : 0 ≤ u i ∧ u i ≤ b := hw _
    have hq' := sub_pos.mpr hq
    have hl := ih u hu (t-p*a)
    have hr := ih u hu (t-p*a+a)
    have h0 := mul_nonneg hq'.le hl.1
    have h1 := mul_nonneg hp.le hr.1
    have hsum := add_nonneg h0 h1
    rw [gap_split]
    rcases (hw 0).1.eq_or_lt with ha|ha
    · have he : E p (fun v => err p a (t-p*a+Z u p v) F G) = 0 := by
        simpa [err,show a = 0 from ha.symm] using E_const (n:=n) p 0
      rw [he,add_zero]
      refine ⟨hsum,?_⟩
      rintro ⟨i,hi⟩
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero
        (show i ≠ 0 from fun e => by rw [e,← ha] at hi; exact lt_irrefl _ hi)
      exact add_pos_of_pos_of_nonneg (mul_pos hq' (hl.2 ⟨j,hi⟩)) h1
    · have he : 0 < E p (fun v => err p a (t-p*a+Z u p v) F G) := by
        apply sum_pos
        · intro v _
          have hv : 0 < mass p v := by
            apply prod_pos
            intro i _
            split <;> assumption
          exact mul_pos hv (mul_pos (mul_pos (mul_pos hp hq') ha)
            (sub_pos.mpr (test _ a ha (hw 0).2)))
        · exact univ_nonempty
      have hh := add_pos_of_nonneg_of_pos hsum he
      exact ⟨hh.le, fun _ => hh⟩

/-- Arbitrary dimension, standardized variance one. -/
theorem standardized {n} (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1/3) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 7/10) (hv : p*(1-p)*W w 2 = 1) :
    p < win w p := by
  have he : ∃ i, 0 < w i := by
    by_contra! h
    have hw' : ∀ i,w i = 0 := fun i => le_antisymm (h i) (hw i).1
    simp [W,hw'] at hv
  have h := (compare p (7/10) hp (by linarith) (f p) (score p)
    (fun x a ha hb => finite_difference x a p ha hb hp hp') w hw 0).2 he
  have hid (z : ℝ) : term 1 z 0 (f p) (score p) = ind (0 < z)-p := by
    unfold term score
    rw [zero_add]
    ring
  simp only [gap,hv,hid,E_sub,E_const] at h
  exact sub_pos.mp h

end
end ManickamMiklosSinghi.Stein
