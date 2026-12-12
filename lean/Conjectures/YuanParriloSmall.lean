import Conjectures.YuanParriloBlocks
import Conjectures.YuanParriloRank

/-! Small orders. We only normalize nonzero columns. -/
open Finset ComplexConjugate
open scoped InnerProductSpace Nat
noncomputable section
namespace YuanParriloPermanentSphere

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Nontrivial E] {n : ℕ}

private lemma reduceUnit (h : ∀ w : Fin n → E, (∀ i, ‖w i‖ = 1) →
    ‖(gram w).permanent‖ ≤ sphereR w) (v : Fin n → E) :
    ‖(gram v).permanent‖ ≤ sphereR v := by
  by_cases hz : ∃ i, v i = 0
  · obtain ⟨i,hi⟩ := hz
    rw [gram_zero_column v i hi, norm_zero]
    exact sphereR_nonneg _
  push Not at hz
  choose w hw he using fun i => rescale (v i) (hz i)
  let t (i : Fin n) := (‖v i‖ : ℂ)
  have he' : v = fun i => t i • w i := funext he
  have hp : (gram v).permanent = conj (∏ i, t i) * (∏ i, t i) * (gram w).permanent := by
    conv_lhs => rw [he']
    simp only [gram, cross, Matrix.permanent, Matrix.of_apply, inner_smul_left, inner_smul_right,
      prod_mul_distrib, map_prod, mul_sum]
    apply sum_congr rfl
    intro σ _
    rw [Equiv.prod_comp σ (fun i => conj (t i))]
    ring
  obtain ⟨x, hx, e⟩ := (sphereR_max w).1
  have ep : prodForm v x = conj (∏ i, t i) * prodForm w x := by
    conv_lhs => rw [he']
    simp only [prodForm, inner_smul_left, prod_mul_distrib, map_prod]
  rw [hp, norm_mul, norm_mul, Complex.norm_conj, ← sq]
  apply le_trans (mul_le_mul_of_nonneg_left (h _ hw) (sq_nonneg _))
  rw [← e]
  apply (sphereR_max v).2
  exact ⟨x,hx,by dsimp only; rw [ep, norm_mul, Complex.norm_conj, mul_pow]⟩

private lemma mid (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1+(a+b))^2 ≤ ((1+a)*(1+b))^2 :=
  pow_le_pow_left₀ (by positivity) (by nlinarith) _

private lemma threshold (s h r : ℝ) (hp : (1+s)^2 ≤ r)
    (hb : 4*h^2 ≤ 9*r) (hs : 0 ≤ s)
    (he : s+s^2 ≤ 1 → h ≤ (1+s)^2) : h ≤ r := by
  rcases le_or_gt s (1/2) with hl | hl
  · exact (he (by nlinarith)).trans hp
  · by_cases h' : h ≤ 9/4 <;> nlinarith

private lemma unit3 (v : Fin 3 → E) (hv : ∀ i, ‖v i‖ = 1) :
    ‖(gram v).permanent‖ ≤ sphereR v := by
  let a := ‖⟪v 0,v 1⟫_ℂ‖
  have ha : (1+a)^2 ≤ sphereR v := by
    obtain ⟨u,hu,eu⟩ := pair (v 0) (v 1) (hv _) (hv _)
    let w := v 2
    have hw := hv 2
    have ew : ‖⟪v 2,w⟫_ℂ‖ = 1 := by unfold w; rw [inner_self_eq_norm_sq_to_K, hw]; simp
    have hp := combine v u w (by norm_num [hu,w,hw])
      (fun r => r = 0 ∨ r = 1)
    norm_num [Fin.prod_univ_three] at hp
    have hr : (‖⟪v 0,u⟫_ℂ‖ * ‖⟪v 1,u⟫_ℂ‖ * ‖⟪v 2,w⟫_ℂ‖ )^2 ≤ sphereR v := by
      convert hp using 1 <;> ring
    rw [eu, ew, mul_one] at hr
    exact hr
  let b := ‖⟪v 0,v 2⟫_ℂ‖
  have hb : (1+b)^2 ≤ sphereR v := by
    obtain ⟨u,hu,eu⟩ := pair (v 0) (v 2) (hv _) (hv _)
    let w := v 1
    have hw := hv 1
    have ew : ‖⟪v 1,w⟫_ℂ‖ = 1 := by unfold w; rw [inner_self_eq_norm_sq_to_K, hw]; simp
    have hp := combine v u w (by norm_num [hu,w,hw])
      (fun r => r = 0 ∨ r = 2)
    norm_num [Fin.prod_univ_three] at hp
    have hr : (‖⟪v 0,u⟫_ℂ‖ * ‖⟪v 2,u⟫_ℂ‖ * ‖⟪v 1,w⟫_ℂ‖ )^2 ≤ sphereR v := by
      convert hp using 1 <;> ring
    rw [eu, ew, mul_one] at hr
    exact hr
  let c := ‖⟪v 1,v 2⟫_ℂ‖
  have hc : (1+c)^2 ≤ sphereR v := by
    obtain ⟨u,hu,eu⟩ := pair (v 1) (v 2) (hv _) (hv _)
    let w := v 0
    have hw := hv 0
    have ew : ‖⟪v 0,w⟫_ℂ‖ = 1 := by unfold w; rw [inner_self_eq_norm_sq_to_K, hw]; simp
    have hp := combine v u w (by norm_num [hu,w,hw])
      (fun r => r = 1 ∨ r = 2)
    norm_num [Fin.prod_univ_three] at hp
    have hr : (‖⟪v 1,u⟫_ℂ‖ * ‖⟪v 2,u⟫_ℂ‖ * ‖⟪v 0,w⟫_ℂ‖ )^2 ≤ sphereR v := by
      convert hp using 1 <;> ring
    rw [eu, ew, mul_one] at hr
    exact hr
  let s := max a (max b c)
  have hsa : a ≤ s := le_max_left _ _
  have hsb : b ≤ s := le_max_of_le_right (le_max_left _ _)
  have hsc : c ≤ s := le_max_of_le_right (le_max_right _ _)
  have hs : 0 ≤ s := le_trans (by unfold a; positivity) hsa
  have hp : (1+s)^2 ≤ sphereR v := by
    unfold s
    rcases max_choice a (max b c) with h|h
    · rw [h]; exact ha
    rw [h]
    rcases max_choice b c with h|h
    · rw [h]; exact hb
    rw [h]; exact hc
  apply threshold s _ _ hp _ hs
  · intro h
    apply permanent_three_matching (gram v) _ _ hsa hsb hsc h
    · intro i; simp [gram,cross, inner_self_eq_norm_sq_to_K, hv]
    · intro i j
      exact norm_inner_symm (𝕜 := ℂ) _ _
  · have hm := banach_sq v v hv
    change (Fintype.card (Fin 3) : ℝ)^Fintype.card (Fin 3) * ‖(gram v).permanent‖^2 ≤ _ at hm
    norm_num [Nat.factorial] at hm
    nlinarith [sphereR_nonneg v]

private lemma unit4 (v : Fin 4 → E) (hv : ∀ i, ‖v i‖ = 1) :
    ‖(gram v).permanent‖ ≤ sphereR v := by
  let a := ‖⟪v 0,v 1⟫_ℂ‖ + ‖⟪v 2,v 3⟫_ℂ‖
  have ha : (1+a)^2 ≤ sphereR v := by
    obtain ⟨u,hu,eu⟩ := pair (v 0) (v 1) (hv _) (hv _)
    obtain ⟨w,hw,ew⟩ := pair (v 2) (v 3) (hv _) (hv _)
    have hp := combine v u w (by norm_num [hu,hw])
      (fun r => r = 0 ∨ r = 1)
    norm_num [Fin.prod_univ_four] at hp
    have hr : (‖⟪v 0,u⟫_ℂ‖ * ‖⟪v 1,u⟫_ℂ‖ * ‖⟪v 2,w⟫_ℂ‖ * ‖⟪v 3,w⟫_ℂ‖)^2 ≤ sphereR v := by
      convert hp using 1 <;> ring
    rw [mul_assoc (‖⟪v 0,u⟫_ℂ‖ * ‖⟪v 1,u⟫_ℂ‖), eu, ew] at hr
    exact (mid _ _ (norm_nonneg _) (norm_nonneg _)).trans hr
  let b := ‖⟪v 0,v 2⟫_ℂ‖ + ‖⟪v 1,v 3⟫_ℂ‖
  have hb : (1+b)^2 ≤ sphereR v := by
    obtain ⟨u,hu,eu⟩ := pair (v 0) (v 2) (hv _) (hv _)
    obtain ⟨w,hw,ew⟩ := pair (v 1) (v 3) (hv _) (hv _)
    have hp := combine v u w (by norm_num [hu,hw])
      (fun r => r = 0 ∨ r = 2)
    norm_num [Fin.prod_univ_four] at hp
    have hr : (‖⟪v 0,u⟫_ℂ‖ * ‖⟪v 2,u⟫_ℂ‖ * ‖⟪v 1,w⟫_ℂ‖ * ‖⟪v 3,w⟫_ℂ‖)^2 ≤ sphereR v := by
      convert hp using 1 <;> ring
    rw [mul_assoc (‖⟪v 0,u⟫_ℂ‖ * ‖⟪v 2,u⟫_ℂ‖), eu, ew] at hr
    exact (mid _ _ (norm_nonneg _) (norm_nonneg _)).trans hr
  let c := ‖⟪v 0,v 3⟫_ℂ‖ + ‖⟪v 1,v 2⟫_ℂ‖
  have hc : (1+c)^2 ≤ sphereR v := by
    obtain ⟨u,hu,eu⟩ := pair (v 0) (v 3) (hv _) (hv _)
    obtain ⟨w,hw,ew⟩ := pair (v 1) (v 2) (hv _) (hv _)
    have hp := combine v u w (by norm_num [hu,hw])
      (fun r => r = 0 ∨ r = 3)
    norm_num [Fin.prod_univ_four] at hp
    have hr : (‖⟪v 0,u⟫_ℂ‖ * ‖⟪v 3,u⟫_ℂ‖ * ‖⟪v 1,w⟫_ℂ‖ * ‖⟪v 2,w⟫_ℂ‖)^2 ≤ sphereR v := by
      convert hp using 1 <;> ring
    rw [mul_assoc (‖⟪v 0,u⟫_ℂ‖ * ‖⟪v 3,u⟫_ℂ‖), eu, ew] at hr
    exact (mid _ _ (norm_nonneg _) (norm_nonneg _)).trans hr
  let s := max a (max b c)
  have hsa : a ≤ s := le_max_left _ _
  have hsb : b ≤ s := le_max_of_le_right (le_max_left _ _)
  have hsc : c ≤ s := le_max_of_le_right (le_max_right _ _)
  have hs : 0 ≤ s := le_trans (by unfold a; positivity) hsa
  have hp : (1+s)^2 ≤ sphereR v := by
    unfold s
    rcases max_choice a (max b c) with h|h
    · rw [h]; exact ha
    rw [h]
    rcases max_choice b c with h|h
    · rw [h]; exact hb
    rw [h]; exact hc
  apply threshold s _ _ hp _ hs
  · intro h
    apply permanent_four_matching (gram v) _ _ hsa hsb hsc h
    · intro i; simp [gram,cross, inner_self_eq_norm_sq_to_K, hv]
    · intro i j
      exact norm_inner_symm (𝕜 := ℂ) _ _
  · have hm := banach_sq v v hv
    change (Fintype.card (Fin 4) : ℝ)^Fintype.card (Fin 4) * ‖(gram v).permanent‖^2 ≤ _ at hm
    norm_num [Nat.factorial] at hm
    nlinarith [sphereR_nonneg v]

theorem permanent_small {q : ℕ} (v : Fin (q+1) → E) (h : q+1 ≤ 4) :
    ‖(gram v).permanent‖ ≤ sphereR v := by
  by_cases hq : q ≤ 1
  · apply permanent_twice_rank
    have ht := Matrix.rank_le_card_width (gram v)
    rw [Fintype.card_fin] at ht
    omega
  rcases (show q = 2 ∨ q = 3 by omega) with rfl|rfl
  · exact reduceUnit unit3 v
  · exact reduceUnit unit4 v

theorem permanent_low_rank {q : ℕ} (v : Fin (q+1) → E) (h : (gram v).rank ≤ 3) :
    ‖(gram v).permanent‖ ≤ sphereR v := by
  by_cases hq : q+1 ≤ 4
  · exact permanent_small v hq
  · exact permanent_twice_rank v (by omega)

end YuanParriloPermanentSphere
