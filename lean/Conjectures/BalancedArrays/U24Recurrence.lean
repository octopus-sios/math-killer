import Conjectures.BalancedArrays.U24Rows

/-! A nonsingular three-height recurrence for the four-column cap-two counts. -/
namespace BalancedArrays.U24
noncomputable section
open Finset Orient

private theorem up (n j : ℕ) (k : ℤ) (i : Fin 4) (hi : i.val < j) (hj : j ≤ 4) :
    count n (margins k j + e i) = L n (j-1) k := by
  let t : Fin 4 := ⟨j-1,by omega⟩
  rw [L,← swap n (margins k (j-1)) i t]
  congr 1
  ext l
  have ht : t.val = j-1 := rfl
  by_cases h : l=i
  · subst l; simp [margins,e,hi,ht]
  by_cases h' : l=t
  · subst l
    have hh : i.val ≠ t.val := fun H => h (Fin.ext H.symm)
    simp only [Function.comp_apply, Equiv.swap_apply_right, Pi.add_apply,e,margins]
    split_ifs <;> omega
  have hh : l.val ≠ t.val := fun H => h' (Fin.ext H)
  simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h h',Pi.add_apply,e,margins]
  split_ifs <;> omega

private theorem down (n j : ℕ) (k : ℤ) (i : Fin 4) (hi : j ≤ i.val) :
    count n (margins k j - e i) = L n (j+1) k := by
  let t : Fin 4 := ⟨j,by omega⟩
  rw [L,← swap n (margins k (j+1)) i t]
  congr 1
  ext l
  have ht : t.val = j := rfl
  by_cases h : l=i
  · subst l; simp [margins,e,not_lt.mpr hi,ht]
  by_cases h' : l=t
  · subst l
    have hh : i.val ≠ t.val := fun H => h (Fin.ext H.symm)
    simp only [Function.comp_apply, Equiv.swap_apply_right, Pi.sub_apply,e,margins]
    split_ifs <;> omega
  have hh : l.val ≠ t.val := fun H => h' (Fin.ext H)
  simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h h',Pi.sub_apply,e,margins]
  split_ifs <;> omega

private theorem pieces (j : ℕ) (hj : j ≤ 4) (x y : ℤ) :
    (∑ i : Fin 4, if i.val < j then x else y) = (j:ℤ)*x + (4-j)*y := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [Fin.sum_univ_succ] <;> ring

/-- Eliminate all unbalanced margins other than the two consecutive levels
k-1, k by summing the raising identities over the lowered columns. -/
theorem mixed (n j : ℕ) (k : ℤ) (hj : j ≤ 4) :
    (j:ℤ)*k*L (n+1) (j-1) k =
      (j-1:ℤ)*(2*(n+1)-4*k+j)*L (n+1) j k +
      (2-j:ℤ)*(n+1)*L n j k + (4-j:ℤ)*(n+1)*L n (j+1) k := by
  let v := margins k j
  let S := ∑ i : Fin 4, count n (v-e i)
  have he (i : Fin 4) :
      (if i.val < j then k*L (n+1) (j-1) k else 0) +
        (n+1:ℤ)*count n (v-e i) =
      if i.val < j then (n+1:ℤ)*(L n j k+S) else (n+1:ℤ)*L n (j+1) k := by
    split
    · rename_i h
      have hh := raise n v i
      rw [show v i = k-1 by simp [v,margins,h],sub_add_cancel, up (n+1) j k i h hj] at hh
      change k * _ = (n+1:ℤ)*(L n j k+S-count n (v-e i)) at hh
      linarith
    rename_i h
    rw [zero_add,down n j k i (not_lt.mp h)]
  have H := sum_congr (s₁:=univ) rfl fun i _ => he i
  rw [sum_add_distrib, pieces j hj,← mul_sum,pieces j hj] at H
  have hsl := slack n v
  have he' : (∑ i, v i) = 4*k-j := by
    unfold v margins
    rw [pieces j hj]
    ring
  rw [he'] at hsl
  change _ * L (n+1) j k = (n+1:ℤ)*(2*L n j k + S) at hsl
  unfold S at *
  linear_combination H - ((j:ℤ)-1)*hsl

theorem single (n : ℕ) (k : ℤ) :
    2*(n+1:ℤ)*L n 1 k = (n+1-2*k)*L (n+1) 0 k - (n+1)*L n 0 k := by
  have h := mixed n 0 k (by decide)
  norm_num at h
  linarith

theorem paired (n : ℕ) (k : ℤ) :
    6*(n+1:ℤ)*L n 2 k = (4*k-(n+1))*L (n+1) 0 k + (n+1)*L n 0 k := by
  have h := mixed n 1 k (by decide)
  norm_num at h
  linarith [single n k]

theorem triple (n : ℕ) (k : ℤ) :
    2*k*L (n+1) 3 k = 3*(n+1-2*(k-1))*L (n+1) 0 (k-1) - (n+1)*L n 0 (k-1) := by
  have h := mixed n 4 k (by decide)
  have ht (m) : L m 4 k = L m 0 (k-1) := by
    unfold L
    congr 1
    ext i
    simp [margins,i.isLt]
  rw [ht,ht] at h
  norm_num at h
  linarith

/-- With N=n+2 and l=N-2k the denominator is k((l-k)²+5k²);
in particular there is no exceptional top-degree step. -/
theorem recurrence (n : ℕ) (k : ℤ) :
    let N := (n:ℤ)+2
    let l := N-2*k
    k*((l-k)^2+5*k^2)*L (n+2) 0 k =
      N*k*l*L (n+1) 0 k + 18*N*(2*l+1)*(l+1)*L (n+1) 0 (k-1) +
        6*N*(N-1)*(k-2*l-1)*L n 0 (k-1) := by
  let N := (n:ℤ)+2
  let l := N-2*k
  have h₁ := mixed (n+1) 1 k (by decide)
  have h₂ := mixed n 2 k (by decide)
  have h₃ := mixed n 3 k (by decide)
  have h₄ := paired (n+1) k
  have h₅ := triple n k
  rw [show L n 4 k = L n 0 (k-1) by
    unfold L
    congr 1
    ext i
    simp [margins,i.isLt]] at h₃
  norm_num at h₁ h₂ h₃ h₄
  have h : k^2*L (n+2) 0 k = N*l*L (n+1) 2 k + N*(4*l+2)*L (n+1) 3 k +
      N*(N-1)*L n 0 (k-1) := by
    unfold l N
    linarith [congrArg (fun x => k*x) h₁,
      congrArg (fun x => ((n:ℤ)+2)*x) h₂,congrArg (fun x => ((n:ℤ)+2)*x) h₃]
  dsimp only
  unfold l N at h
  linarith [congrArg (fun x => 6*k*x) h,
    congrArg (fun x => k*((n:ℤ)+2-2*k)*x) h₄,
    congrArg (fun x => 3*((n:ℤ)+2)*(4*((n:ℤ)+2-2*k)+2)*x) h₅]

end
end BalancedArrays.U24
