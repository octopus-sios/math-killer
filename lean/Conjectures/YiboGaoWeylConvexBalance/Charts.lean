import Conjectures.YiboGaoWeylConvexBalance.Star
import Conjectures.YiboGaoWeylConvexBalance.Families
import Mathlib.Tactic.FinCases

namespace YiboGaoWeylConvexBalance.Diagram

/-! Coordinate charts for all possible stars. In type D both
prongs have depth one and they do not have an edge between them. -/

open Peaks

inductive Standard : {n : ℕ} → CoxeterMatrix (Fin n) → Prop where
  | path (n : ℕ) : Standard (CoxeterMatrix.A n)
  | bend (n : ℕ) : Standard (CoxeterMatrix.B n)
  | fork (n : ℕ) (h : 3 ≤ n) : Standard (forkD n)
  | pair (m : ℕ) (h : 0 < m) : Standard (CoxeterMatrix.I m)
  | e6 : Standard CoxeterMatrix.E₆
  | e7 : Standard CoxeterMatrix.E₇
  | e8 : Standard CoxeterMatrix.E₈
  | f4 : Standard CoxeterMatrix.F₄
  | h3 : Standard CoxeterMatrix.H₃
  | h4 : Standard CoxeterMatrix.H₄

def Charts (t : Spec) :=
  ∃ (n : ℕ) (N : CoxeterMatrix (Fin n)), Standard N ∧ ∃ p, Fits t N p

set_option maxHeartbeats 1000000 in
lemma path_chart (a b : ℕ) : Charts ![thin a,thin b,blank] := by
  let p (i : Fin (a+b+1)) : Slots := if i.val ≤ a then (0,a-i.val) else (1,i.val-a)
  refine ⟨_,_,.path (a+b+1),p,?_,?_,?_⟩
  · intro i
    unfold p; split <;> simp [thin] <;> omega
  · intro j
    fin_cases j
    · change ∀ k : Fin (a+1), _
      intro k
      refine ⟨⟨a-k.val,by omega⟩,?_⟩
      simp [p]; omega
    · change ∀ k : Fin (b+1), _
      intro k
      refine ⟨⟨a+k.val,by omega⟩,?_⟩
      by_cases z : k.val = 0
      · simp [p,z]
      · simp [p,show ¬ a + k.val ≤ a by omega]
    · change ∀ k : Fin 1, _
      intro k
      refine ⟨⟨a,by omega⟩,?_⟩
      simp [p]
  · intro i j
    by_cases h : i.val ≤ a <;> by_cases k : j.val ≤ a <;>
      simp [p,h,k,table,CoxeterMatrix.A,thin] <;> split_ifs <;> omega

set_option maxHeartbeats 1000000 in
lemma end_chart (a : ℕ) : Charts ![thin a,(1,4),blank] := by
  let p (i : Fin (a+2)) : Slots := if i.val ≤ a then (0,a-i.val) else (1,1)
  refine ⟨_,_,.bend (a+2),p,?_,?_,?_⟩
  · intro i
    unfold p; split <;> simp [thin]
  · intro j
    fin_cases j
    · change ∀ k : Fin (a+1), _
      intro k
      refine ⟨⟨a-k.val,by omega⟩,?_⟩
      simp [p]; omega
    · change ∀ k : Fin 2, _
      intro k
      refine ⟨⟨a+k.val,by omega⟩,?_⟩
      fin_cases k <;> simp [p]
    · change ∀ k : Fin 1, _
      intro k
      refine ⟨⟨a,by omega⟩,?_⟩
      simp [p]
  · intro i j
    by_cases h : i.val ≤ a <;> by_cases k : j.val ≤ a <;>
      simp [p,h,k,table,CoxeterMatrix.B,thin] <;> split_ifs <;> omega

set_option maxHeartbeats 1000000 in
lemma fork_chart (a : ℕ) (ha : 1 ≤ a) : Charts ![thin a,tip,tip] := by
  let p (i : Fin (a+2+1)) : Slots :=
    if i.val ≤ a then (0,a-i.val) else if i.val = a+1 then (1,1) else (2,1)
  refine ⟨_,_,.fork (a+2) (by omega),p,?_,?_,?_⟩
  · intro i
    unfold p; split_ifs <;> simp [thin,tip]
  · intro j
    fin_cases j
    · change ∀ k : Fin (a+1), _
      intro k
      refine ⟨⟨a-k.val,by omega⟩,?_⟩
      simp [p]; omega
    · change ∀ k : Fin 2, _
      intro k
      refine ⟨⟨a+k.val,by omega⟩,?_⟩
      fin_cases k <;> simp [p]
    · change ∀ k : Fin 2, _
      intro k
      refine ⟨⟨a+2*k.val,by omega⟩,?_⟩
      fin_cases k <;> simp [p]
  · intro i j
    unfold p
    split_ifs <;> simp [table,forkD,folded,thin,tip] <;> split_ifs <;> omega

lemma pair_chart (m : ℕ) (hm : 3 ≤ m) : Charts ![(1,m),blank,blank] := by
  refine ⟨_,_,.pair (m-2) (by omega),fun i => (0,i.val),?_,?_,?_⟩
  · intro i; change i.val ≤ 1; omega
  · intro j
    fin_cases j
    · change ∀ k : Fin 2, _
      exact fun k => ⟨k,rfl,.inr rfl⟩
    · change ∀ k : Fin 1, _
      exact fun k => ⟨0,by simp⟩
    · change ∀ k : Fin 1, _
      exact fun k => ⟨0,by simp⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [CoxeterMatrix.I,table] <;> omega

variable {B : Type} {M : CoxeterMatrix B}

lemma no_zero (q : Budget M) (i j : B) : M i j ≠ 0 := by
  intro e
  have v : c M i j = 2 := by simp [c,e,bond]
  have h := q.single i j
  have g := q.single j i
  unfold Budget.fee at *
  rw [c_symm M j i,v] at g
  rw [v] at h
  linarith

lemma start4_chart : Charts ![(2,4),blank,blank] := by
  refine ⟨_,_,.bend 3,![(0,2),(0,1),(0,0)],?_⟩
  unfold Fits
  refine ⟨by decide +kernel,?_,?_⟩
  · intro j; fin_cases j <;> decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> rfl

lemma f_chart : Charts ![(2,4),tip,blank] := by
  refine ⟨_,_,.f4,![(0,2),(0,1),(0,0),(1,1)],?_⟩
  unfold Fits
  refine ⟨by decide +kernel,?_,?_⟩
  · intro j; fin_cases j <;> decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> rfl

lemma h3_chart : Charts ![tip,(1,5),blank] := by
  refine ⟨_,_,.h3,![(0,1),(0,0),(1,1)],?_⟩
  unfold Fits
  refine ⟨by decide +kernel,?_,?_⟩
  · intro j; fin_cases j <;> decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> rfl

lemma h4_chart : Charts ![thin 2,(1,5),blank] := by
  refine ⟨_,_,.h4,![(0,2),(0,1),(0,0),(1,1)],?_⟩
  unfold Fits
  refine ⟨by decide +kernel,?_,?_⟩
  · intro j; fin_cases j <;> decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> rfl

lemma e6_chart : Charts ![thin 2,thin 2,tip] := by
  refine ⟨_,_,.e6,![(1,2),(2,1),(1,1),(0,0),(0,1),(0,2)],?_⟩
  unfold Fits
  refine ⟨by decide +kernel,?_,?_⟩
  · intro j; fin_cases j <;> decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> rfl

lemma e7_chart : Charts ![thin 3,thin 2,tip] := by
  refine ⟨_,_,.e7,![(1,2),(2,1),(1,1),(0,0),(0,1),(0,2),(0,3)],?_⟩
  unfold Fits
  refine ⟨by decide +kernel,?_,?_⟩
  · intro j; fin_cases j <;> decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> rfl

lemma e8_chart : Charts ![thin 4,thin 2,tip] := by
  refine ⟨_,_,.e8,![(1,2),(2,1),(1,1),(0,0),(0,1),(0,2),(0,3),(0,4)],?_⟩
  unfold Fits
  refine ⟨by decide +kernel,?_,?_⟩
  · intro j; fin_cases j <;> decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> rfl

end YiboGaoWeylConvexBalance.Diagram
