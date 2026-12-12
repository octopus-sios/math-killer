import Conjectures.BalancedArrays.Full

/-! Operations on the tied-degree interlacing case. -/
namespace BalancedArrays
noncomputable section
open Finset Polynomial
variable {p q : ℝ[X]} {u v : ℕ → ℝ} {a b : ℝ} {n : ℕ}

theorem Around.lists_all (h : Around p q) :
    ∃ u v, Initial p p.natDegree u ∧ Initial q q.natDegree v ∧
      (∀ i < p.natDegree, v i < u i) ∧ (∀ i, i+1 < q.natDegree → u i < v (i+1)) := by
  obtain ⟨hp,hq,hl,hr,v,hv,hs⟩ := h
  have H (i : ℕ) (hi : i < p.natDegree) :
      ∃ t, v i < t ∧ (i+1 < q.natDegree → t < v (i+1)) ∧ p.eval (-t) = 0 := by
    by_cases hi' : i+1 < q.natDegree
    · obtain ⟨t,ha,hb,hc⟩ := root_between (hv.inc i (i+1) (by omega) hi').le
        (hs _ (by omega)) (hs _ hi')
      exact ⟨t,ha,fun _ => hb,hc⟩
    obtain ⟨b,hb,hf⟩ := hp.far (v i)
    rw [show p.natDegree = i+1 by omega] at hf
    obtain ⟨t,ha,_,hc⟩ := root_between hb.le (hs i (by omega)) hf
    exact ⟨t,ha,fun hn => (hi' hn).elim,hc⟩
  choose! u hu using H
  refine ⟨u,v,hp.full ?_ ?_ (fun _ hi => (hu _ hi).2.2),hv,fun _ hi => (hu _ hi).1,
    fun i hi => (hu i (by omega)).2.1 hi⟩
  · intro i hi
    exact (hv.pos _ (by omega)).trans (hu i hi).1
  intro i j hij hj
  apply lt_trans ((hu i (by omega)).2.1 (by omega))
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ j from hij) with rfl|h'
  · exact (hu _ hj).1
  exact (hv.inc _ _ h' (by omega)).trans (hu _ hj).1

theorem Around.faces (h : Around p q) (hu : Initial p p.natDegree u) : Faces p q u := by
  obtain ⟨z,v,hz,hv,h₁,h₂⟩ := h.lists_all
  have hl := h.2.2.1
  intro i hi
  rw [hu.unique hz i hi]
  apply h.2.1.sign hv (by omega)
  constructor
  · intro j hj
    rcases Nat.eq_or_lt_of_le (show j ≤ i by omega) with rfl|hji
    · exact h₁ _ hi
    exact (hv.inc _ _ hji (by omega)).trans (h₁ _ hi)
  intro j hij hj
  rcases Nat.eq_or_lt_of_le hij with rfl|hij'
  · exact h₂ i hj
  exact (h₂ i (by omega)).trans (hv.inc _ _ hij' hj)

theorem Around.flip (h : Around p q) (hd : q.natDegree = p.natDegree) :
    Around (revP q) (revP p) := by
  obtain ⟨z,_,hz,_⟩ := h.lists_all
  have hp := h.1
  have hq := h.2.1
  have he := hp.revP_deg
  have he' := hq.revP_deg
  let j := fun i => p.natDegree-1-i
  let u := fun i => (z (j i))⁻¹
  have hj (i : ℕ) (hi : i < (revP p).natDegree) : j i < p.natDegree := by
    unfold j; omega
  refine ⟨hq.rev,hp.rev,by omega,by omega,u,hp.rev.full ?_ ?_ ?_,?_⟩
  · exact fun i hi => inv_pos.mpr (hz.pos _ (hj i hi))
  · intro i k hik hk
    apply (inv_lt_inv₀ (hz.pos _ (hj _ (hik.trans hk))) (hz.pos _ (hj k hk))).mpr
    exact hz.inc _ _ (by unfold j; omega) (hj _ (hik.trans hk))
  · intro i hi
    unfold u
    rw [← inv_neg,revP_eval _ _ (neg_ne_zero.mpr (hz.pos _ (hj i hi)).ne'),hz.root _ (hj i hi),
      mul_zero]
  intro i hi
  have ht := hz.pos _ (hj i hi)
  have heq : q.natDegree = i + (j i+1) := by unfold j; omega
  have he₁ : (-1:ℝ)^i * (-z (j i))⁻¹^q.natDegree =
      (z (j i))⁻¹^q.natDegree * (-1:ℝ)^(j i+1) := by
    rw [inv_neg,neg_pow (z (j i))⁻¹, heq,pow_add (-1:ℝ)]
    have HH : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by rw [← mul_pow]; simp
    rw [← mul_assoc,← mul_assoc,HH]
    ring
  unfold u
  rw [← inv_neg,revP_eval _ _ (neg_ne_zero.mpr ht.ne'),← mul_assoc,he₁,mul_assoc]
  exact mul_pos (by positivity) (h.faces hz _ (hj i hi))

theorem Around.same (h : Around p q) (hd : q.natDegree ≤ n) :
    Around (raiseP n p) (raiseP n q) := by
  have H := h
  obtain ⟨hp,hq,h₁,h₂,u,hu,_⟩ := h
  have hn := h₁.trans hd
  have hp' := hp.lift_deg hn
  have hq' := hq.lift_deg hd
  cases n with
  | zero =>
    have he := hq.lifted hd
    exact ⟨hp.lifted hn,he, by omega,by omega,fun _ => 1,
      he.full (by simp) (fun _ _ _ _ => by omega) (fun _ _ => by omega),fun _ _ => by omega⟩
  | succ n =>
    obtain ⟨he,v,hv⟩ := lift_induct n ⟨hq,u,hu⟩ hd
    refine ⟨hp.lifted hn,he, by omega, by omega,v,hv,?_⟩
    intro i hi
    have hpos : 0 < q.natDegree := by omega
    obtain ⟨c,b,f,_,hb,hf,heq⟩ := residues H hu hpos
    rw [heq,lift_sum,eval_add,eval_mul,hv.root i hi,mul_zero,zero_add,eval_finsetSum,mul_sum]
    apply sum_pos _ ⟨⟨0,hpos⟩,mem_univ _⟩
    intro j _
    rw [eval_mul,eval_C,mul_left_comm]
    exact mul_pos (hb j) (lift_minor n hq hu hd hv j.isLt (hf j) i hi).1

def divideFact (p : ℝ[X]) := revP (raiseP p.natDegree (revP p))

theorem Around.divide (h : Around p q) : Around (divideFact p) (divideFact q) := by
  have hp := h.1
  have hq := h.2.1
  have he := hp.revP_deg
  have he' := hq.revP_deg
  have hf := (hp.rev.lift_deg he.le).trans he
  have hf' := (hq.rev.lift_deg he'.le).trans he'
  have := h.2.2
  unfold divideFact
  by_cases hd : q.natDegree = p.natDegree
  · have H := (h.flip hd).same he.le
    rw [hd] at hf' ⊢
    exact H.flip (hf.trans hf'.symm)
  have hh : q.natDegree = p.natDegree+1 := by omega
  have H := (h.reverse hh).lifted he.le (he'.trans hh).le
  rw [hh] at hf' ⊢
  exact H.reverse (by omega)

theorem Ends.div_deg (hp : Ends p) : (divideFact p).natDegree = p.natDegree := by
  exact ((hp.rev.lifted hp.revP_deg.le).revP_deg.trans
    (hp.rev.lift_deg hp.revP_deg.le)).trans hp.revP_deg

theorem Ends.div_coeff (hp : Ends p) (i : ℕ) :
    (i.factorial:ℝ) * (divideFact p).coeff i = (p.natDegree.factorial:ℝ)*p.coeff i := by
  by_cases hi : i ≤ p.natDegree
  · have he := (hp.rev.lift_deg hp.revP_deg.le).trans hp.revP_deg
    unfold divideFact
    rw [revP_coeff _ (by omega),he,coeff_lift,
      revP_coeff p (Nat.sub_le _ _),
      Nat.sub_sub_self hi,← mul_assoc,← Nat.cast_mul]
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le p.natDegree i)
    rw [Nat.sub_sub_self hi] at h
    rw [h]
  rw [coeff_eq_zero_of_natDegree_lt (p:=divideFact p) (by rw [hp.div_deg]; omega),
    coeff_eq_zero_of_natDegree_lt (not_le.mp hi),mul_zero,mul_zero]

end
end BalancedArrays
