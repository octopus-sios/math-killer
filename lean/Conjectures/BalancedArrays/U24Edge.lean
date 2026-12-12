import Conjectures.BalancedArrays.U24Data

/-! A uniform outer edge estimate for cap two, four columns. -/
namespace BalancedArrays.U24
noncomputable section
open Finset Orient

theorem count_nn (n : ℕ) (v : V) : 0 ≤ count n v := Int.natCast_nonneg _

private theorem bad {n : ℕ} {v : V} (h : v 0 < 0 ∨ v 0 ≠ 0 ∧ n = 0 ∨ v 1 ≠ 0 ∧ n = 0) :
    count n v = 0 := by
  have hn (A : Matrix01 n 4) : ¬valid 2 v A := by
    intro hv
    rcases h with h|⟨h,rfl⟩|⟨h,rfl⟩
    · rw [← hv.1] at h
      apply not_le.mpr h
      apply sum_nonneg
      intro i _
      unfold bits bit
      split <;> decide
    · apply h
      rw [← hv.1]
      simp [column]
    apply h
    rw [← hv.1]
    simp [column]
  simp [count,C,hn]

/-- At fixed last two margins compressing a gap of two cannot hurt. -/
theorem compress (n : ℕ) (v : V) (h : v 0 + 1 = v 1) :
    count n (v+e 1) ≤ count n (v+e 0) := by
  induction n generalizing v with
  | zero =>
    rw [bad (n:=0) (v:=v+e 1) (by simp [e]; omega)]
    exact count_nn _ _
  | succ n ih =>
    by_cases h0 : v 0 < 0
    · rw [bad (Or.inl (show (v+e (1 : Fin 4)) 0 < 0 by simpa [e] using h0))]
      exact count_nn _ _
    have H := ih (v-e 0-e 1) (by simp [e]; omega)
    rw [sub_add_cancel,show v-e 0-e 1+e 0 = v-e 1 by abel] at H
    apply le_of_mul_le_mul_left _ (show 0 < v 1+1 by omega)
    linarith [raise n v 0, raise n v 1,
      mul_le_mul_of_nonneg_left H (show 0 ≤ (n:ℤ)+1 by omega),
      mul_le_mul_of_nonneg_right (show v 0+1 ≤ v 1+1 by omega) (count_nn (n+1) (v+e 0))]

private theorem at_one (n : ℕ) (k : ℤ) :
    (2*(n+1:ℤ)-4*k+1)*L (n+1) 1 k ≤ 2*k*L (n+1) 0 k := by
  let v := margins k 1
  have hm : v+e 0 = margins k 0 := by ext i; simp [v,margins,e]; split_ifs <;> omega
  have hu : v 0+1=k := by simp [v,margins]
  have hs : ∑ i, v i = 4*k-1 := by norm_num [Fin.sum_univ_succ,v,margins]; ring
  have hb : count n (v-e 0) ≤ count n (v-e 1) := by
    have H := compress n (v-e 0-e 1) (by simp [v,margins,e])
    rwa [sub_add_cancel,show v-e 0-e 1+e 0 = v-e 1 by abel] at H
  have h := slack n v
  have h' := raise n v 0
  rw [hs] at h
  rw [hu,hm] at h'
  have ha : 2*count n (v-e 0) ≤ ∑ i : Fin 4, count n (v-e i) := by
    simp only [Fin.sum_univ_succ]
    norm_num
    linarith [count_nn n (v-e 2),count_nn n (v-e 3)]
  change _ * count _ v ≤ _ * count _ (margins k 0)
  linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ (n:ℤ)+1 by omega)]

theorem spare_step (n k : ℕ) :
    let N := (n:ℤ)+2
    let l := N-2*k
    l*(2*l-1)*L (n+2) 0 k ≤ N*(2*N-1)*L (n+1) 0 k := by
  dsimp only
  have h := single (n+1) k
  push_cast at h
  linarith [congrArg (fun z => (2*((n:ℤ)+2-2*k)-1)*z) h,
    mul_le_mul_of_nonneg_left (at_one n k) (show 0 ≤ 2*((n:ℤ)+2) by omega)]

private theorem grow (n k : ℕ) (h : 2*k ≤ n+1) :
    3*L (n+3) 0 k ≤ 2*((n:ℤ)+3)^4 * L (n+1) 0 k := by
  have h₁ := spare_step n k
  have h₂ := spare_step (n+1) k
  dsimp only at h₁ h₂
  push_cast at h₂
  have h₃ : (n:ℤ)+2-2*k ≥ 1 := by omega
  have h₄ : (n:ℤ)+1+2-2*k ≥ 2 := by omega
  have h₅ : L (n+2) 0 k ≤ 2*((n:ℤ)+3)^2 * L (n+1) 0 k := by
    apply le_trans _ (h₁.trans _)
    · apply le_mul_of_one_le_left (count_nn _ _)
      nlinarith
    apply mul_le_mul_of_nonneg_right _ (count_nn _ _)
    nlinarith
  have h₆ : 6*L (n+3) 0 k ≤ 2*((n:ℤ)+3)^2 * L (n+2) 0 k := by
    apply le_trans _ (h₂.trans _)
    · apply mul_le_mul_of_nonneg_right _ (count_nn _ _)
      nlinarith
    apply mul_le_mul_of_nonneg_right _ (count_nn _ _)
    nlinarith
  linarith [mul_le_mul_of_nonneg_left h₅ (show 0 ≤ ((n:ℤ)+3)^2 by positivity)]

private theorem top_step (n k : ℕ) (h : (n+3)/2=k+1) (hn : 10 ≤ n) :
    L (n+1) 0 k ≤ L (n+3) 0 (↑(k+1:ℕ)) := by
  let N := (n:ℤ)+1+2
  let K := ((k+1:ℕ):ℤ)
  let l := N-2*K
  have hk : 6 ≤ K := by unfold K; omega
  have hl : l=0 ∨ l=1 := by unfold l N K; omega
  have H := recurrence (n+1) K
  dsimp only at H
  rw [show K-1=k by unfold K;omega, Nat.cast_succ n] at H
  have H₁ : 0 < K*((l-K)^2+5*K^2) := by positivity
  have H₂ : K*((l-K)^2+5*K^2) ≤ 6*N*(N-1)*(K-2*l-1) := by
    rw [show N = l+2*K by unfold l; ring]
    have h' : 0 ≤ (K-6)*K^2 := by apply mul_nonneg (by omega) (sq_nonneg _)
    rcases hl with hh|hh <;> rw [hh] <;> nlinarith [sq_nonneg K]
  apply le_of_mul_le_mul_left _ H₁
  refine (mul_le_mul_of_nonneg_right H₂ (count_nn _ _)).trans ?_
  have h' : 0 ≤ N*K*l*L (n+2) 0 K :=
    mul_nonneg (by have : 0 ≤ l := by omega
                   unfold N; positivity) (count_nn _ _)
  have h'' : 0 ≤ 18*N*(2*l+1)*(l+1)*L (n+2) 0 k :=
    mul_nonneg (by have : 0 ≤ l := by omega
                   unfold N; positivity) (count_nn _ _)
  change _ * L (n+1) 0 k ≤ _ * L (n+3) 0 K
  rw [show K*((l-K)^2+5*K^2)*L (n+3) 0 K = _ from H]
  exact le_add_of_nonneg_left (add_nonneg h' h'')

theorem top_ratio (N : ℕ) (h : 13 ≤ N) (k : ℕ) (hk : N/2=k+1) :
    3*a N 4 2 k ≤ 2*N^4*a N 4 2 (k+1) := by
  obtain ⟨n,rfl⟩ : ∃ n, N=n+3 := ⟨N-3,by omega⟩
  have H := (grow n k (by omega)).trans (mul_le_mul_of_nonneg_left
    (top_step n k hk (by omega)) (by positivity))
  rw [baseL,baseL] at H
  exact_mod_cast H

end
end BalancedArrays.U24
