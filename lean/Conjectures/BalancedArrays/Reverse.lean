import Conjectures.BalancedArrays.Transfer

/-! Interlacing operations when the degree goes up by one. -/
namespace BalancedArrays
noncomputable section
open Finset Polynomial
variable {p q : ℝ[X]} {u v : ℕ → ℝ} {a b : ℝ}

theorem Around.lists (h : Around p q) (hd : q.natDegree = p.natDegree+1) :
    ∃ u v, Initial p p.natDegree u ∧ Initial q q.natDegree v ∧
      (∀ i < p.natDegree, v i < u i) ∧ (∀ i < p.natDegree, u i < v (i+1)) := by
  obtain ⟨hp,hq,_,_,v,hv,hs⟩ := h
  have H (i : ℕ) (hi : i < p.natDegree) :
      ∃ t, v i < t ∧ t < v (i+1) ∧ p.eval (-t) = 0 :=
    root_between (hv.inc i (i+1) (by omega) (by omega)).le
      (hs _ (by omega)) (hs _ (by omega))
  choose! u hu using H
  refine ⟨u,v,hp.full ?_ ?_ (fun _ hi => (hu _ hi).2.2),hv,fun _ hi => (hu _ hi).1,
    fun _ hi => (hu _ hi).2.1⟩
  · intro i hi
    exact (hv.pos _ (by omega)).trans (hu i hi).1
  intro i j hij hj
  apply lt_trans (hu i (by omega)).2.1
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ j from hij) with rfl|h'
  · exact (hu _ hj).1
  exact (hv.inc _ _ h' (by omega)).trans (hu _ hj).1

def revP (p : ℝ[X]) :=
  ∑ i ∈ range (p.natDegree+1), C (p.coeff (p.natDegree-i)) * X^i

theorem revP_coeff (p : ℝ[X]) {i : ℕ} (hi : i ≤ p.natDegree) :
    (revP p).coeff i = p.coeff (p.natDegree-i) := by
  simp [revP,finsetSum_coeff,hi]

theorem Ends.revP_deg (hp : Ends p) : (revP p).natDegree = p.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [revP,finsetSum_coeff,not_le.mpr hi]
  rw [revP_coeff _ le_rfl, Nat.sub_self]
  exact hp.start.ne'

theorem Ends.rev (hp : Ends p) : Ends (revP p) := by
  constructor
  · rw [revP_coeff _ (Nat.zero_le _), Nat.sub_zero]; exact hp.top
  rw [hp.revP_deg,revP_coeff _ le_rfl,Nat.sub_self]; exact hp.start

theorem revP_eval (p : ℝ[X]) (a : ℝ) (ha : a ≠ 0) :
    (revP p).eval a⁻¹ = a⁻¹^p.natDegree * p.eval a := by
  rw [revP,eval_finsetSum,eval_eq_sum_range,mul_sum,← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [show p.natDegree+1-1-i = p.natDegree-i by omega,eval_mul,eval_C,eval_pow,eval_X,
    show p.natDegree-(p.natDegree-i) = i by omega,pow_sub₀ _ (inv_ne_zero ha) (by omega)]
  field_simp
  rw [mul_assoc, ← mul_pow,one_div, inv_mul_cancel₀ ha,one_pow,mul_one]

theorem Around.reverse (h : Around p q) (hd : q.natDegree = p.natDegree+1) :
    Around (revP p) (revP q) := by
  obtain ⟨hp,hq,_,_,v,hv,hs⟩ := h
  let j := fun i => p.natDegree-i
  let u := fun i => (v (j i))⁻¹
  have hj (i : ℕ) (hi : i < (revP q).natDegree) : j i < q.natDegree := by
    unfold j; omega
  have he := hp.revP_deg
  have he' := hq.revP_deg
  refine ⟨hp.rev,hq.rev,by omega,by omega,u,hq.rev.full ?_ ?_ ?_,?_⟩
  · exact fun i hi => inv_pos.mpr (hv.pos _ (hj i hi))
  · intro i k hik hk
    apply (inv_lt_inv₀ (hv.pos _ (hj _ (hik.trans hk))) (hv.pos _ (hj k hk))).mpr
    exact hv.inc _ _ (by unfold j; omega) (hj _ (hik.trans hk))
  · intro i hi
    unfold u
    rw [← inv_neg,revP_eval _ _ (neg_ne_zero.mpr (hv.pos _ (hj i hi)).ne'),hv.root _ (hj i hi),
      mul_zero]
  intro i hi
  have ht := hv.pos _ (hj i hi)
  have heq : p.natDegree = i + j i := by unfold j; omega
  have he₁ : (-1:ℝ)^i * (-v (j i))⁻¹^p.natDegree =
      (v (j i))⁻¹^p.natDegree * (-1:ℝ)^(j i) := by
    rw [inv_neg,neg_pow (v (j i))⁻¹, heq,pow_add (-1:ℝ)]
    have HH : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by rw [← mul_pow]; simp
    rw [← mul_assoc,← mul_assoc,HH]
    ring
  unfold u
  rw [← inv_neg,revP_eval _ _ (neg_ne_zero.mpr ht.ne'),← mul_assoc,he₁,mul_assoc]
  exact mul_pos (by positivity) (hs _ (hj i hi))

end
end BalancedArrays
