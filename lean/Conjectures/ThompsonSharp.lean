import Conjectures.ThompsonBatches
import Conjectures.ThompsonCounter
import Conjectures.ThompsonLanes

/-! Sharp number of cyclic column orders in GL(5,2). -/
namespace ThompsonCyclicMatrix
open Equiv Matrix
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-- Count permutations, not distinct matrices or conjugacy classes. -/
noncomputable def cyclicOrders (A : Matrix (Fin 5) (Fin 5) F) : ℕ :=
  (Finset.univ.filter fun p : Perm (Fin 5) =>
    minpoly F (A * p.permMatrix F) = (A * p.permMatrix F).charpoly).card

namespace Slice
variable {t n : ℕ} {A : Matrix I I F} {X : T} {p : Perm I}

omit [Fintype F] in
lemma column (A : Matrix I I F) (p : Perm I) (i j : I) :
    (A * p⁻¹.permMatrix F) i j = A i (p j) := by
  simp [mul_apply,Perm.permMatrix,PEquiv.toMatrix,← Equiv.eq_symm_apply]

omit [Fintype F] in
lemma unit (hu : IsUnit A) (p : Perm I) : IsUnit (A * p.permMatrix F) := by
  apply hu.mul
  exact ⟨⟨p.permMatrix F,p⁻¹.permMatrix F,
    by rw [← permMatrix_mul,inv_mul_cancel,permMatrix_one],
    by rw [← permMatrix_mul,mul_inv_cancel,permMatrix_one]⟩,rfl⟩

omit [Fintype F] in
lemma input_unit (hu : IsUnit A) (h : ∀ i j, read F t X i j = A i (p j)) :
    IsUnit (read F t X) := by
  have he : read F t X = A * p⁻¹.permMatrix F := by ext i j; rw [h,column]
  rw [he]; exact unit hu _

private lemma all_perms (p : Perm I) (l : List (Perm I))
    (hl : l = perms.map fun q => (p*q)⁻¹) : l.Nodup ∧ l.toFinset = Finset.univ := by
  have hn : l.Nodup := by
    rw [hl]
    exact distinct.map (fun _ _ h => mul_left_cancel (inv_injective h))
  refine ⟨hn,Finset.eq_univ_of_card _ ?_⟩
  rw [List.toFinset_card_of_nodup hn,hl,List.length_map,size,Fintype.card_perm,Fintype.card_fin]
  rfl

theorem correct [CharP F 2] (hq : Fintype.card F = 2) (ht : t < n) (hu : IsUnit A)
    (h : ∀ i j, read F t X i j = A i (p j)) :
    value t (score n X) 7 = cyclicOrders A := by
  let L := perms.map fun q => (p*q)⁻¹
  let ok (q : Perm I) := decide (minpoly F (A * q.permMatrix F) = (A * q.permMatrix F).charpoly)
  obtain ⟨nd,full⟩ := all_perms p L rfl
  have len : (hits n X).length = perms.length := by simp [hits,unpack]
  have eq : (hits n X).map (fun x => x.testBit t) = L.map ok := by
    apply List.ext_getElem (by simp [len,L])
    intro k hk hk'
    have hkp : k < perms.length := by simpa only [List.length_map,len] using hk
    have le := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hkp)
    rw [Nat.succ_mul] at le
    have hread : read F (k*n+t) (stack n X perms) = A * (p*perms[k])⁻¹.permMatrix F := by
      ext i j
      rw [column,Perm.mul_apply]
      change bit F ((stack n X perms i j).testBit (k*n+t)) = _
      rw [stack_eq ht X perms k hkp]
      exact h _ _
    have hi := pass_bit hq (by omega : k*n+t < perms.length*n) (stack n X perms)
      (by rw [hread]; exact unit hu _ : IsUnit (read F (k*n+t) (stack n X perms)))
    rw [hread] at hi
    apply Bool.eq_iff_iff.mpr
    simp only [hits,unpack,L,ok,List.getElem_map,List.getElem_range,Nat.testBit_and,mask_bit,
      decide_eq_true ht,Bool.and_true,Nat.testBit_shiftRight,decide_eq_true_eq]
    exact hi
  have g := congrArg (List.countP id) eq
  simp only [List.countP_map,Function.id_comp] at g
  rw [score,count_val _ _ (by rw [len,size]),g,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (nd.filter ok),List.toFinset_filter,full]
  simp only [cyclicOrders,ok,decide_eq_true_eq]

end Slice

open Slice in
/-- The minimum over all invertible binary 5 by 5 matrices is exactly 4!,
attained at the identity. -/
theorem sharp_binary_five (hq : Fintype.card F = 2) :
    (∀ A : Matrix (Fin 5) (Fin 5) F, IsUnit A → 24 ≤ cyclicOrders A) ∧
    cyclicOrders (1 : Matrix (Fin 5) (Fin 5) F) = 24 := by
  have : CharP F 2 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    have h := FiniteField.cast_card_eq_zero F
    rwa [hq] at h
  constructor
  · intro A hu
    obtain ⟨p,b,t,ht,h⟩ := cover hq A hu
    rw [← correct hq ht hu h]
    exact checked ht (batches b) (nonsingular ht _ (input_unit hu h))
  · have h (i j : I) : read F 0 eye i j = (1 : Matrix I I F) i ((1 : Perm I) j) := by
      by_cases e : i = j <;> simp [Slice.read,eye,bit,one_apply,e]
    rw [← correct hq (by decide : 0 < 1) isUnit_one h,identityScore]

end ThompsonCyclicMatrix
