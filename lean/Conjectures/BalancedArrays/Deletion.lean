import Conjectures.BalancedArrays.Sturm

/-! Removing an arbitrary root. -/
namespace BalancedArrays
noncomputable section
open Finset Polynomial
variable {p q : ℝ[X]} {u : ℕ → ℝ} {i : ℕ}

def Rooted (p : ℝ[X]) : Prop :=
  Ends p ∧ ∃ u, Initial p p.natDegree u

def Around (p q : ℝ[X]) : Prop :=
  Ends p ∧ Ends q ∧ p.natDegree ≤ q.natDegree ∧ q.natDegree ≤ p.natDegree+1 ∧
  ∃ v, Initial q q.natDegree v ∧ ∀ i < q.natDegree, 0 < (-1:ℝ)^i * p.eval (-v i)

theorem Ends.remove (hp : Ends p) (hu : Initial p p.natDegree u)
    (hi : i < p.natDegree) (he : p = (X-C (-u i))*q) :
    Rooted q ∧ q.natDegree+1 = p.natDegree ∧ 0 < (-1:ℝ)^i * q.eval (-u i) := by
  have hn : q ≠ 0 := by
    intro h; apply hp.nz; rw [he,h,mul_zero]
  have hd : q.natDegree+1 = p.natDegree := by
    rw [he,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C,add_comm]
  have hq : Ends q := by
    constructor
    · have h₀ := hp.start
      rw [coeff_zero_eq_eval_zero,he,eval_mul,eval_sub,eval_X,eval_C] at h₀
      rw [coeff_zero_eq_eval_zero]
      exact pos_of_mul_pos_right h₀ (by linarith [hu.pos i hi])
    have ht := hp.top
    rw [coeff_natDegree, he, leadingCoeff_mul] at ht
    simpa [coeff_natDegree] using ht
  let j := fun k : ℕ => if k < i then k else k+1
  have hj (k) (hk : k < q.natDegree) : j k < p.natDegree := by unfold j; split <;> omega
  have hj' (k l) (hkl : k < l) : j k < j l := by unfold j; split_ifs <;> omega
  let v := u ∘ j
  have hv : Initial q q.natDegree v := by
    apply hq.full (fun k hk => hu.pos _ (hj k hk))
      (fun k l hkl hl => hu.inc _ _ (hj' _ _ hkl) (hj l hl))
    intro k hk
    have H := hu.root _ (hj k hk)
    rw [he,eval_mul,eval_sub,eval_X,eval_C] at H
    apply (mul_eq_zero.mp H).resolve_left
    by_cases h : k < i
    · have hlt : j k < i := by simp [j,h]
      linarith [hu.inc _ _ hlt hi]
    have hlt : i < j k := by unfold j; split <;> omega
    linarith [hu.inc _ _ hlt (hj k hk)]
  refine ⟨⟨hq,v,hv⟩, hd, hq.sign hv (by omega) ?_⟩
  constructor
  · intro k hk
    simpa [v,j,hk] using hu.inc k i hk hi
  intro k hk hkd
  exact hu.inc i (j k) (by unfold j; split <;> omega) (hj k hkd)

theorem Ends.deriv_sign (hp : Ends p) (hu : Initial p p.natDegree u)
    (hi : i < p.natDegree) : 0 < (-1:ℝ)^i * p.derivative.eval (-u i) := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot (-u i) from hu.root i hi)
  have he := (hp.remove hu hi hq).2.2
  simpa [hq,derivative_mul] using he

theorem Initial.gaps {v : ℕ → ℝ}
    (hu : Initial p p.natDegree u) (hv : Initial q q.natDegree v)
    (h₁ : ∀ i < p.natDegree, v i < u i) (h₂ : ∀ i, i+1 < q.natDegree → u i < v (i+1))
    (hi : i < q.natDegree) : GapAt u p.natDegree i (v i) := by
  constructor
  · intro j hj
    rcases Nat.eq_or_lt_of_le (show j+1 ≤ i from hj) with rfl|hl
    · exact h₂ j hi
    exact (h₂ j (hl.trans hi)).trans (hv.inc _ _ hl hi)
  intro j hj hj'
  rcases Nat.eq_or_lt_of_le hj with rfl|hl
  · exact h₁ _ hj'
  exact (h₁ i (hl.trans hj')).trans (hu.inc _ _ hl hj')

end
end BalancedArrays
