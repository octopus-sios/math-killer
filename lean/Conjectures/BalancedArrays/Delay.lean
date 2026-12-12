import Conjectures.BalancedArrays.Equal

/-! A positive d-step recurrence gives a whole window of interlacings. -/
namespace BalancedArrays
noncomputable section
open Polynomial
variable {p q : ℝ[X]} {u : ℕ → ℝ} {a b : ℝ} {d : ℕ}

theorem Around.at_root (h : Around p q) (hu : Initial q q.natDegree u)
    (i : ℕ) (hi : i < q.natDegree) : 0 < (-1:ℝ)^i * p.eval (-u i) := by
  obtain ⟨_,_,_,_,v,hv,hs⟩ := h
  rw [hu.unique hv i hi]
  exact hs i hi

theorem delayed (W : ℕ → ℝ[X]) (hd : 2 ≤ d)
    (he : ∀ i, Ends (W i)) (hg : ∀ i, (W i).natDegree = i/d)
    (hr : ∀ j, d ≤ j → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ x : ℝ, (W j).eval x = a*(W (j-1)).eval x + b*x*(W (j-d)).eval x)
    (j : ℕ) : Rooted (W j) ∧ ∀ i < j, j < i+d → Around (W i) (W j) := by
  have hd' : 0 < d := by omega
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < d
    · have h₀ : (W j).natDegree = 0 := by rw [hg,Nat.div_eq_of_lt hj]
      have hv : Initial (W j) (W j).natDegree (fun _ => 1) :=
        (he j).full (by simp) (by simp [h₀]) (by simp [h₀])
      refine ⟨⟨he _,_,hv⟩,?_⟩
      intro i hij _
      have hi : (W i).natDegree = 0 := by rw [hg,Nat.div_eq_of_lt (hij.trans hj)]
      exact ⟨he _,he _,by omega,by omega,_,hv,fun _ _ => by omega⟩
    suffices H : ∀ i < j, j < i+d → Around (W i) (W j) by
      exact ⟨⟨he _, by
        obtain ⟨v,hv,_⟩ := (H (j-1) (by omega) (by omega)).2.2.2.2
        exact ⟨v,hv⟩⟩,H⟩
    intro i hij hi
    have hl : (W i).natDegree ≤ (W j).natDegree := by
      rw [hg,hg]; exact Nat.div_le_div_right hij.le
    have hu : (W j).natDegree ≤ (W i).natDegree + 1 := by
      rw [hg,hg,← Nat.add_div_right i hd']
      exact Nat.div_le_div_right hi.le
    obtain ⟨u,hI⟩ := (ih i hij).1.2
    have hf : Faces (W i) (W j) u := by
      intro k hk
      obtain ⟨a,b,ha,hb,hx⟩ := hr j (by omega)
      have H := ((ih i hij).2 (j-d) (by omega) (by omega)).at_root hI k hk
      have H' : 0 ≤ (-1:ℝ)^(k+1) * (W (j-1)).eval (-u k) := by
        by_cases h : i = j-1
        · rw [← h,hI.root k hk,mul_zero]
        exact ((ih (j-1) (by omega)).2 i (by omega) (by omega) |>.faces hI k hk).le
      rw [hx,mul_add]
      apply add_pos_of_nonneg_of_pos
      · rw [mul_left_comm]; exact mul_nonneg ha.le H'
      rw [pow_succ]
      linarith [mul_pos (mul_pos hb (hI.pos _ hk)) H]
    obtain ⟨v,hv,hs,_⟩ := next_roots (he _) (he _) hI hu hf
    exact ⟨he _,he _,hl,hu,v,hv,hs⟩

end
end BalancedArrays
