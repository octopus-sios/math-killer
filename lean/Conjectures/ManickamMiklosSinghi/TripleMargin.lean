import Conjectures.ManickamMiklosSinghi.TripleBound

/-! Scale the residual sum to variance one. In a minimal counterexample
the first-hit margin after three exposures is bounded: otherwise the
mask contraction applies even after ignoring both other exposed hits. -/
namespace ManickamMiklosSinghi.Triple
open Finset Bernoulli
noncomputable section

variable {n : ℕ} {a b c p : ℝ} {w : Fin n → ℝ}

theorem lower (hp : 0 ≤ p) (hu : p ≤ 1) (hv : p*(1-p)*W w 2 = 1) :
    Lower (tail w p) 1 := by
  intro x u hu0 hx
  obtain ⟨hm,hv',_⟩ := moments w p
  rw [hv] at hv'
  let X := Z w p
  have ha (v) : (1+u^2)^2*(1-ind (-x < X v)) ≤ 1+(-2*u)*X v+u^2*X v^2 := by
    by_cases h : -x < X v
    · simp only [ind,h,ite_true]
      linarith only [sq_nonneg (1-u*X v)]
    have he : 1+u^2 ≤ 1-u*X v := by
      nlinarith only [mul_le_mul_of_nonneg_left (show X v ≤ -u by linarith) hu0]
    simp only [ind,h,ite_false]
    linarith only [pow_le_pow_left₀ (by positivity) he 2]
  have H := E_mono hp hu ha
  rw [E_mul,E_sub,E_const,E_add,E_add,E_const,E_mul,E_mul] at H
  change (1+u^2)^2*(1-tail w p (-x)) ≤
    1+(-2*u)*E p X+u^2*E p (fun v => X v ^ 2) at H
  rw [hm,hv'] at H
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 1+u^2 by positivity)
  linarith only [H]

theorem miss (hp : 0 ≤ p) (hu : p ≤ 1) (b c x : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (w : Fin n → ℝ) :
    E p (fun v => ind (Z (Fin.cons b (Fin.cons c w)) p v ≤ x)) ≤
      E p (fun v => ind (Z w p v ≤ x+p*(b+c))) := by
  have step {m} (t y : ℝ) (ht : 0 ≤ t) (u : Fin m → ℝ) :
      E p (fun v => ind (Z (Fin.cons t u) p v ≤ y)) ≤
        E p (fun v => ind (Z u p v ≤ y+p*t)) := by
    rw [E_succ]
    apply E_mono hp hu
    intro v
    simp only [Z_cons,atom,Fin.cons_zero,Fin.cons_succ,Bool.false_eq_true,ite_true,ite_false]
    unfold ind
    split_ifs <;> linarith
  rw [show x+p*(b+c) = x+p*b+p*c by ring]
  exact (step b _ hb _).trans (step c _ hc _)

theorem scale_Z (s : ℝ) (v) :
    Z (fun i => w i/s) p v = Z w p v / s := by
  simp only [Z,sum_div,div_mul_eq_mul_div]

theorem large_margin (hp : 1/4 ≤ p) (hu : p < 1/3)
    (hw : ∀ i, 0 ≤ w i) (hv : p*(1-p)*W w 2 = 1)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcap : a ≤ p*(a+b+c+∑ i,w i))
    (hd : 33/8 ≤ a-p*(a+b+c)) : p < mix (tail w p) p a b c := by
  let v : Fin (n+2) → ℝ := Fin.cons b (Fin.cons c w)
  let u := fun i => v i/a
  have h0 : 0 < p := by linarith
  have h1 : p < 1 := by linarith
  have hn : ∀ i, 0 ≤ u i := by
    intro i
    apply div_nonneg _ ha.le
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hb
    refine Fin.cases ?_ (fun k => ?_) j
    · exact hc
    · exact hw _
  have ht : p < (∑ i,u i)*(1-p) := by
    simp only [u,v,← sum_div,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [div_mul_eq_mul_div,lt_div_iff₀ ha]
    linarith only [hcap,mul_le_mul_of_nonneg_right hu.le
      (show 0 ≤ a+b+c+∑ i,w i by linarith [sum_nonneg (s:=univ) (fun i _ => hw i)]),
      ha, mul_le_mul_of_nonneg_right hu.le ha.le]
  have hL : E p (fun z => ind (Z u p z ≤ -(1-p))) < 1/500 := by
    let r : ℝ := 11/2
    have hr : 0 < r := by norm_num [r]
    have hvar : p*(1-p)*W (fun i => w i/r) 2 ≤ 4/121 := by
      rw [show W (fun i => w i/r) 2 = W w 2/r^2 by simp [W,div_pow,sum_div],
        ← mul_div_assoc,hv]
      norm_num [r]
    apply lt_of_le_of_lt _ (Stein.lower_small _ (fun i => div_nonneg (hw i) hr.le) h0 hu.le hvar)
    apply le_trans _ ((miss h0.le h1.le b c (-(1-p)*a) hb hc w).trans ?_)
    · exact le_of_eq (E_congr _ fun z => by
        change ind (Z (fun i => v i/a) p z ≤ _) = ind (Z v p z ≤ _)
        simp only [scale_Z,div_le_iff₀ ha])
    apply E_mono h0.le h1.le
    intro z
    simp only [scale_Z,div_le_iff₀ hr]
    unfold r ind
    split_ifs <;> linarith
  rw [← win_mix,← win_div _ _ a ha]
  have e : (fun i => (Fin.cons a v : Fin (n+3) → ℝ) i/a) = Fin.cons (1 : ℝ) u := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    simp [ha.ne']
  rw [e]
  exact win_of_rare_loss u hn hp hu.le hL ht

end
end ManickamMiklosSinghi.Triple
