import Conjectures.BalancedArrays.Rows
import Mathlib.Tactic.LinearCombination

/-! Four columns, cap two. Count the spare places in a row and the ways
of adding a marked one. These counts close on four mixed margins. -/
namespace BalancedArrays.U24
noncomputable section
open Finset Orient
open scoped Classical

abbrev V := Fin 4 → ℤ
def count (n : ℕ) (v : V) := (C n 2 v : ℤ)
def margins (k : ℤ) (j : ℕ) : V := fun i => if i.val < j then k-1 else k
def L (n j : ℕ) (k : ℤ) := count n (margins k j)

private def row (a b c d : Bool) : Row 4 :=
  fun i => if i=0 then a else if i=1 then b else if i=2 then c else d

private theorem row_sum (F : Row 4 → ℤ) :
    ∑ s, F s = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, F (row a b c d) := by
  let E : Row 4 ≃ Bool × Bool × Bool × Bool :=
    { toFun := fun s => (s 0,s 1,s 2,s 3)
      invFun := fun p => row p.1 p.2.1 p.2.2.1 p.2.2.2
      left_inv := by
        intro s
        ext i
        rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> simp [row]
      right_inv := by intro p; simp [row] }
  rw [← E.symm.sum_comp F]
  simp only [Fintype.sum_prod_type]
  rfl

theorem swap (n : ℕ) (v : V) (i j : Fin 4) :
    count n (v ∘ Equiv.swap i j) = count n v := by
  let f := Equiv.swap i j
  unfold count C
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin n =>
    f.symm.arrowCongr (Equiv.refl Bool))
  intro A
  change (if valid 2 v A then 1 else 0 : ℕ) =
    if valid 2 (v ∘ f) (fun u => A u ∘ f) then 1 else 0
  have hw (u) : weight (A u ∘ f) = weight (A u) := Equiv.sum_comp f (bits (A u))
  have hc (u) : column (fun j => A j ∘ f) u = column A (f u) := rfl
  simp only [valid,hw,hc,Function.comp_apply]
  congr 1
  apply propext
  refine and_congr ⟨fun h i => h (f i), ?_⟩ Iff.rfl
  intro h i
  obtain ⟨j,rfl⟩ := f.surjective i
  exact h j

theorem weight_row (a b c d : Bool) :
    weight (row a b c d) = bit a + bit b + bit c + bit d := by
  simp [weight,Fin.sum_univ_succ,bits,row,add_assoc]

private theorem eb :
    bits (row false false false false) = 0 ∧
    bits (row true false false false) = e 0 ∧
    bits (row false true false false) = e 1 ∧
    bits (row false false true false) = e 2 ∧
    bits (row false false false true) = e 3 ∧
    bits (row true true false false) = e 0 + e 1 ∧
    bits (row true false true false) = e 0 + e 2 ∧
    bits (row true false false true) = e 0 + e 3 := by
  decide +kernel

/-- Each empty row has two spare places; a singleton has one. -/
theorem slack (n : ℕ) (v : V) :
    (2*(n+1:ℤ) - ∑ i, v i) * count (n+1) v =
    (n+1:ℤ) * (2*count n v + ∑ i : Fin 4, count n (v-e i)) := by
  have h : (2*(n+1:ℤ) - ∑ i, v i) * count (n+1) v =
      (n+1:ℤ)*markRow 2 v (0 : Fin (n+1)) (fun s => 2-weight s) := by
    unfold count
    rw [sub_mul,sum_mul]
    simp_rw [← mark_hit n 2 v]
    rw [← mul_sum, mul_assoc, mul_left_comm (2:ℤ), ← mul_sub]
    congr 1
    simp only [markRow,C,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,mul_sum]
    rw [sum_comm (s:=univ) (t:=univ), ← sum_sub_distrib]
    apply sum_congr rfl
    intro A _
    by_cases ha : valid 2 v A <;> simp [ha,weight]
  rw [h,mark_remove,row_sum]
  obtain ⟨e0,e1,e2,e3,e4,_⟩ := eb
  norm_num [Fintype.sum_bool,weight_row,bit,e0,e1,e2,e3,e4,count,Fin.sum_univ_succ]
  ring_nf
  simp

/-- Mark a new one in the first column and delete its entire row. -/
theorem raise_zero (n : ℕ) (v : V) :
    (v 0+1) * count (n+1) (v+e 0) =
      (n+1:ℤ)*(count n v + ∑ j : Fin 4, count n (v-e j) - count n (v-e 0)) := by
  have he : v 0+1 = (v+e (0 : Fin 4)) 0 := by simp [e]
  unfold count
  rw [he,← mark_hit,mark_remove,row_sum]
  obtain ⟨_,e1,_,_,_,e12,e13,e14⟩ := eb
  have hr (a b c d : Bool) : bits (row a b c d) 0 = bit a := by simp [bits,row]
  have hx (i : Fin 4) : v + e (0:Fin 4) - (e (0:Fin 4) + e i) = v-e i := by abel
  norm_num [Fintype.sum_bool,weight_row,hr,bit,e1,e12,e13,e14,hx,Fin.sum_univ_succ]
  ring_nf
  simp

theorem raise (n : ℕ) (v : V) (i : Fin 4) :
    (v i+1) * count (n+1) (v+e i) =
      (n+1:ℤ)*(count n v + ∑ j : Fin 4, count n (v-e j) - count n (v-e i)) := by
  let f := Equiv.swap i 0
  have h₀ : (v ∘ f) 0 = v i := by simp [f]
  have h₁ : v ∘ f + e 0 = (v+e i) ∘ f := by
    ext j
    have H : f j = i ↔ j=0 := by rw [← show f 0 = i by simp [f]]; exact f.injective.eq_iff
    simp [e,H]
  have h₂ (j) : v ∘ f - e j = (v-e (f j)) ∘ f := by ext; simp [e]
  have H (w : V) (m) : count m (w ∘ f) = count m w := swap m w _ _
  have h := raise_zero n (v ∘ f)
  simp_rw [h₀,h₁,h₂,H] at h
  rw [Equiv.sum_comp f (fun j => count n (v-e j)),show f 0 = i by simp [f]] at h
  exact h

end
end BalancedArrays.U24
