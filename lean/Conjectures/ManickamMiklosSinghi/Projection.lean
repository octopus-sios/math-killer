import Conjectures.ManickamMiklosSinghi.Odds

/-! Marginalization of a subset of Bernoulli coordinates. -/
namespace ManickamMiklosSinghi.Small
open Finset Bernoulli Sampling

theorem projection {m n} (p : ℝ) (e : Fin n ↪ Fin m) (f : Cube n → ℝ) :
    E p (fun v => f (v ∘ e)) = E p f := by
  classical
  let A := univ.map e
  have hm (u : Cube n) :
      ∑ v ∈ univ.filter (fun v : Cube m => v ∘ e = u), mass p v = mass p u := by
    let d := Function.extend e u (fun _ => false)
    have hd (i) : d (e i) = u i := Function.Injective.extend_apply e.injective _ _ _
    let g (i : Fin m) (b : Bool) :=
      if i ∈ A → b = d i then (if b = true then p else 1-p) else 0
    have hg (v : Cube m) :
        (if v ∘ e = u then mass p v else 0) = ∏ i,g i (v i) := by
      split
      next h =>
        apply prod_congr rfl
        intro i _
        unfold g
        symm
        apply ite_eq_left
        intro hi
        obtain ⟨j,_,rfl⟩ := mem_map.mp hi
        rw [hd]; exact congrFun h j
      next h =>
        obtain ⟨i,hi⟩ : ∃ i,v (e i) ≠ u i := by
          by_contra! h'
          exact h (funext h')
        symm
        apply prod_eq_zero (mem_univ (e i))
        have he : e i ∈ A := mem_map.mpr ⟨i,mem_univ _,rfl⟩
        simp [g,he,hd,hi]
    rw [sum_filter]
    simp_rw [hg]
    rw [← Fintype.prod_sum g]
    have he (i) : ∑ b,g i b = if i ∈ A then (if d i = true then p else 1-p) else 1 := by
      by_cases h : i ∈ A <;> cases hi : d i <;> simp [Fintype.sum_bool,g,h,hi]
    simp_rw [he]
    rw [← prod_filter,show univ.filter (· ∈ A) = A by ext; simp,show A = univ.map e from rfl,prod_map]
    simp only [hd,mass]
  unfold E
  rw [← sum_fiberwise univ (fun v : Cube m => v ∘ e) (fun v => mass p v*f (v ∘ e))]
  apply sum_congr rfl
  intro u _
  rw [← hm u,sum_mul]
  exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]

theorem monotone {m n} (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (e : Fin n ↪ Fin m) :
    strictExceedance (w ∘ e) p ≤ strictExceedance w p := by
  rw [← pr_eq,← pr_eq]
  unfold pr
  rw [← projection p e]
  apply E_mono hp hq
  intro v
  have hs : (support (v ∘ e)).map e ⊆ support v := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f:=w) hs (fun i _ _ => hw i)
  rw [sum_map] at hh
  by_cases h : v ∘ e ∈ winSet p (w ∘ e)
  · have h' : v ∈ winSet p w := mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp h).2 hh⟩
    simp [ind,h,h']
  · simp only [ind,h,ite_false]
    exact (ind_bounds _).1

end ManickamMiklosSinghi.Small
