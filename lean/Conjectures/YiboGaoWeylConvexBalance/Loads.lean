import Conjectures.YiboGaoWeylConvexBalance.Cartan
import Conjectures.YiboGaoWeylConvexBalance.Families

namespace YiboGaoWeylConvexBalance.Gaps

/-! Cartan data and column budgets. Type D is indexed as in
Peaks.forkD, with parameter n for rank n+1. -/

open Finset Peaks
noncomputable section

structure Model {B : Type} [Fintype B] (M : CoxeterMatrix B) (extra : ℤ)
    extends System M where
  start : B → ℤ
  d : B → ℤ
  unit : ∀ i, 1 ≤ start i
  pos : ∀ i, 1 ≤ d i
  row : ∀ i, ∑ j, d j * t i j ≤ 0
  excess : ∑ i, d i * start i ≤ ∑ i, d i + extra

private lemma unit_slot {n : ℕ} (g : Fin n → ℕ) (hg : Function.Injective g)
    (k : ℕ) : ∑ j, (if g j = k then (1 : ℤ) else 0) ≤ 1 := by
  classical
  by_cases h : ∃ i, g i = k
  · obtain ⟨i,rfl⟩ := h
    simp [hg.eq_iff]
  push Not at h
  simp [h]

private lemma left (n i : ℕ) :
    ∑ j : Fin n, (if j.val + 1 = i then (1 : ℤ) else 0) ≤ 1 :=
  unit_slot _ (fun j k h => Fin.ext (Nat.add_right_cancel h)) _

private lemma right (n i : ℕ) :
    ∑ j : Fin n, (if j.val = i + 1 then (1 : ℤ) else 0) ≤ 1 :=
  unit_slot _ Fin.val_injective _

private def path (n : ℕ) (bend : Bool) (i j : Fin n) : ℤ :=
  if i = j then -2 else if j.val + 1 = i.val then
    (if bend ∧ i.val+1 = n then 2 else 1)
  else if j.val = i.val+1 then 1 else 0

private lemma path_row (n : ℕ) (bend : Bool) (i : Fin n) :
    ∑ j, path n bend i j ≤ 0 := by
  by_cases e : bend ∧ i.val + 1 = n
  · have g (j : Fin n) : path n bend i j =
        (if j = i then (-2 : ℤ) else 0) + 2 * (if j.val + 1 = i.val then 1 else 0) := by
      unfold path
      rw [ite_eq_left e]
      split_ifs <;> omega
    simp only [g,sum_add_distrib,← mul_sum]
    simp only [sum_ite_eq',mem_univ,ite_true]
    linarith [left n i.val]
  · have g (j : Fin n) : path n bend i j =
        (if j = i then (-2 : ℤ) else 0) + (if j.val + 1 = i.val then 1 else 0) +
          (if j.val = i.val + 1 then 1 else 0) := by
      unfold path
      rw [ite_eq_right e]
      split_ifs <;> omega
    simp only [g,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    linarith [left n i.val,right n i.val]

def modelA (n : ℕ) : Model (CoxeterMatrix.A n) 0 where
  t := path n false
  diag := by simp [path]
  bonds := by
    intro i j h
    simp [path,CoxeterMatrix.A,h,Ne.symm h]
    split_ifs <;> omega
  start := fun _ => 1
  d := fun _ => 1
  unit _ := le_rfl
  pos _ := le_rfl
  row i := by simpa using path_row n false i
  excess := by simp

set_option maxHeartbeats 600000 in
def modelB (n : ℕ) : Model (CoxeterMatrix.B n) 0 where
  t := path n true
  diag := by simp [path]
  bonds := by
    intro i j h
    simp [path,CoxeterMatrix.B,h,Ne.symm h]
    split_ifs <;> omega
  start := fun _ => 1
  d := fun _ => 1
  unit _ := le_rfl
  pos _ := le_rfl
  row i := by simpa using path_row n true i
  excess := by simp

def weight (n : ℕ) (i : Fin (n+1)) : ℤ := if folded n i = n then 1 else 2

def height (n : ℕ) (i : Fin (n+1)) : ℤ := if folded n i = n then 2 else 1

private def branch (n : ℕ) (i j : Fin (n+1)) : ℤ :=
  if i = j then -2 else if folded n i + 1 = folded n j ∨ folded n j + 1 = folded n i
    then 1 else 0

private lemma folded_cap (n k : ℕ) :
    ∑ j : Fin (n+1), (if folded n j = k then weight n j else 0) ≤ 2 := by
  have g (j : Fin (n+1)) : (if folded n j = k then weight n j else 0) ≤
      (if j.val+1 = k then (1 : ℤ) else 0) +
      (if k = n then (if j.val = n then 1 else 0) else
        (if j.val+1 = k then 1 else 0)) := by
    unfold weight folded
    split_ifs <;> omega
  apply (sum_le_sum (s := univ) (fun j _ => g j)).trans
  rw [sum_add_distrib]
  by_cases h : k = n
  · simp only [ite_eq_left h]
    linarith [left (n+1) k,unit_slot (n := n+1) Fin.val Fin.val_injective n]
  · simp only [ite_eq_right h]
    linarith [left (n+1) k]

set_option maxHeartbeats 600000 in
private lemma branch_row (n : ℕ) (i : Fin (n+1)) :
    ∑ j, weight n j * branch n i j ≤ 0 := by
  have l (j : Fin (n+1)) :
      weight n j * branch n i j ≤ (if j = i then -2 * weight n i else 0) +
      (if folded n j = folded n i - 1 then weight n j else 0) +
      (if folded n j = folded n i + 1 then weight n j else 0) := by
    by_cases h : i = j
    · subst j
      simp only [branch,ite_true]
      unfold weight
      split_ifs <;> omega
    · unfold branch
      rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
      unfold weight folded
      split_ifs <;> omega
  apply (sum_le_sum (s := univ) (fun j _ => l j)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
  by_cases e : folded n i = n
  · have nil (j : Fin (n+1)) : folded n j ≠ folded n i + 1 := by
      rw [e]; unfold folded; omega
    have wi : weight n i = 1 := by simp [weight,e]
    simp only [wi,ite_eq_right (nil _),sum_const_zero]
    linarith [folded_cap n (folded n i - 1)]
  · have wi : weight n i = 2 := by simp [weight,e]
    rw [wi]
    linarith [folded_cap n (folded n i - 1),folded_cap n (folded n i+1)]

def modelD (n : ℕ) : Model (forkD n) 2 where
  t := branch n
  diag := by simp [branch]
  bonds := by
    intro i j h
    simp only [forkD,Matrix.of_apply,branch,ite_eq_right h,ite_eq_right (Ne.symm h)]
    split_ifs <;> omega
  start := height n
  d := weight n
  unit i := by unfold height; split <;> omega
  pos i := by unfold weight; split <;> omega
  row := branch_row n
  excess := by
    have eq (i : Fin (n+1)) : weight n i * height n i =
        weight n i + if folded n i = n then weight n i else 0 := by
      unfold weight height
      split_ifs <;> norm_num
    simp only [eq,sum_add_distrib]
    linarith [folded_cap n n]

end

end YiboGaoWeylConvexBalance.Gaps
