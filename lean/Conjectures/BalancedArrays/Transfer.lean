import Conjectures.BalancedArrays.Tie

/-! Interlacing transfer via the positive residues at simple negative roots. -/
namespace BalancedArrays
noncomputable section
open Finset Polynomial
variable {p q : ℝ[X]} {u v : ℕ → ℝ} {n : ℕ}

theorem Initial.inj (h : Initial p p.natDegree u) :
    Function.Injective (fun i : Fin p.natDegree => -u i) := by
  intro i j he
  change -u i.val = -u j.val at he
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h'|h'|h'
  · linarith [h.inc _ _ h' j.isLt]
  · exact h'
  linarith [h.inc _ _ h' i.isLt]

theorem residues (h : Around p q) (hu : Initial q q.natDegree u) (hn : 0 < q.natDegree) :
    ∃ (c : ℝ) (b : Fin q.natDegree → ℝ) (f : Fin q.natDegree → ℝ[X]),
      0 ≤ c ∧ (∀ j, 0 < b j) ∧ (∀ j : Fin q.natDegree, q = (X-C (-u j))*f j) ∧
      p = C c * q + ∑ j, C (b j) * f j := by
  obtain ⟨hp,hq,hl,_,v,hv,hs⟩ := h
  have H (j : Fin q.natDegree) : ∃ f, q = (X-C (-u j))*f :=
    dvd_iff_isRoot.mpr (show q.IsRoot _ from hu.root j j.isLt)
  choose f hf using H
  let c := p.coeff q.natDegree / q.coeff q.natDegree
  let b := fun j : Fin q.natDegree => p.eval (-u j) / (f j).eval (-u j)
  have hc : 0 ≤ c := by
    refine div_nonneg ?_ hq.top.le
    rcases hl.eq_or_lt with he|he
    · rw [← he]; exact hp.top.le
    rw [coeff_eq_zero_of_natDegree_lt he]
  have hb (j : Fin q.natDegree) : 0 < b j := by
    have H := hs j j.isLt
    rw [hv.unique hu j j.isLt] at H
    have H' := (hq.remove hu j.isLt (hf j)).2.2
    simpa [b,mul_div_mul_left _ _ (by simp : (-1:ℝ)^j.val ≠ 0)] using div_pos H H'
  refine ⟨c,b,f,hc,hb,hf,?_⟩
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hu.inj
  · intro j
    rw [eval_sub,eval_add,eval_mul,hu.root j j.isLt,mul_zero,zero_add,eval_finsetSum,
      sum_eq_single j]
    · have hne : (f j).eval (-u j) ≠ 0 := by
        intro he
        have := (hq.remove hu j.isLt (hf j)).2.2
        simp [he] at this
      rw [eval_mul,eval_C,show b j = p.eval (-u j) / (f j).eval (-u j) from rfl, div_mul_cancel₀ _ hne,sub_self]
    · intro l _ hl
      have hh := hu.root j j.isLt
      have he := (congrArg (eval (-u j)) (hf l)).symm.trans hh
      rw [eval_mul,eval_sub,eval_X,eval_C] at he
      have hne : -u j - -u l ≠ 0 := sub_ne_zero.mpr (fun he => hl (hu.inj he).symm)
      rw [eval_mul,(mul_eq_zero.mp he).resolve_left hne,mul_zero]
    simp
  rw [Fintype.card_fin]
  suffices hh : (p - (C c*q + ∑ j, C (b j)*f j)).natDegree ≤ q.natDegree-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have he : (∑ j, C (b j)*f j).coeff k = 0 := by
    rw [finsetSum_coeff]
    apply sum_eq_zero
    intro j _
    have hd := (hq.remove hu j.isLt (hf j)).2.1
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (p:=f j) (by omega),mul_zero]
  rw [coeff_sub,coeff_add,he,add_zero,coeff_C_mul]
  rcases Nat.eq_or_lt_of_le (show q.natDegree ≤ k by omega) with rfl|hk'
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hq.top.ne').symm
  rw [coeff_eq_zero_of_natDegree_lt (hl.trans_lt hk'),coeff_eq_zero_of_natDegree_lt hk']; simp

theorem lift_sum {ι : Type} [Fintype ι] (n : ℕ) (c : ℝ)
    (b : ι → ℝ) (f : ι → ℝ[X]) (q : ℝ[X]) :
    raiseP n (C c * q + ∑ j, C (b j) * f j) =
    C c * raiseP n q + ∑ j, C (b j) * raiseP n (f j) := by
  ext i
  simp only [coeff_lift,coeff_add,coeff_C_mul,finsetSum_coeff,mul_add,mul_sum]
  congr 1
  · ring
  apply sum_congr rfl
  intro j _
  ring

theorem Around.lifted (h : Around p q) (hn : p.natDegree ≤ n) (hd : q.natDegree ≤ n+1) :
    Around (raiseP n p) (raiseP (n+1) q) := by
  have H := h
  obtain ⟨hp,hq,h₁,h₂,u,hu,_⟩ := h
  obtain ⟨he,v,hv⟩ := lift_induct n ⟨hq,u,hu⟩ hd
  have hp' := hp.lift_deg hn
  have hq' := hq.lift_deg hd
  refine ⟨hp.lifted hn,he, by omega, by omega,v,hv,?_⟩
  intro i hi
  have hpos : 0 < q.natDegree := by omega
  obtain ⟨c,b,f,hc,hb,hf,heq⟩ := residues H hu hpos
  have hh : 0 < (-1:ℝ)^i * (raiseP n q).eval (-v i) := by
    have hstep := congrArg (eval (-v i)) (lift_step n q)
    simp only [eval_sub,eval_mul,eval_C,eval_X,hv.root i hi,mul_zero,zero_sub,neg_mul,
      neg_neg] at hstep
    apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ n+1 by positivity)
    linarith [mul_pos (hv.pos i hi) (he.deriv_sign hv hi),
      congrArg (fun z => (-1:ℝ)^i * z) hstep]
  rw [heq,lift_sum,eval_add,eval_mul,eval_C,eval_finsetSum,mul_add,mul_sum]
  apply add_pos_of_nonneg_of_pos
  · rw [mul_left_comm]; exact mul_nonneg hc hh.le
  apply sum_pos _ ⟨⟨0,hpos⟩,mem_univ _⟩
  intro j _
  rw [eval_mul,eval_C,mul_left_comm]
  exact mul_pos (hb j) (lift_minor n hq hu hd hv j.isLt (hf j) i hi).2

end
end BalancedArrays
