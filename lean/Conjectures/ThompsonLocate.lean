import Conjectures.ThompsonSlice
import Conjectures.ThompsonQuartic
import Mathlib.Tactic.FinCases

/-! Addressing all five-element subsets of binary columns, including the
proof that a column reordering places every invertible matrix in a lane. -/
namespace ThompsonCyclicMatrix.Slice
open Equiv Matrix
variable {F : Type*} [Field F] [Fintype F] {t n : ℕ}

lemma mask_bit (i n : ℕ) : (mask n).testBit i = decide (i < n) :=
  Nat.testBit_two_pow_sub_one _ _

private lemma beyond (k n i j r : ℕ) (h : n.choose k ≤ r) :
    (pack k n i j).testBit r = false := by
  induction n generalizing k j r with
  | zero => simp [pack]
  | succ m ih =>
    cases k with
    | zero => simp [pack]
    | succ k =>
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one k] at h
      rw [pack,Nat.testBit_or,Nat.testBit_shiftLeft,ih _ _ _ (by rw [Nat.succ_eq_add_one k]; omega)]
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]
        split <;> simp [mask_bit]; omega
      · simp [hj,ih k (j-1) (r-m.choose (k+1)) (by omega)]

lemma locate {k n : ℕ} (f : Fin k → ℕ) (h : StrictAnti f) (g : ∀ i, f i < n) :
    ∃ r < n.choose k, ∀ i (j : Fin k), (pack k n i j.val).testBit r = (f j).testBit i := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨0,by decide,fun _ j => Fin.elim0 j⟩
    | succ k => exact False.elim (Nat.not_lt_zero _ (g 0))
  | succ m ih =>
    cases k with
    | zero => exact ⟨0,by simp,fun _ j => Fin.elim0 j⟩
    | succ k =>
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one k]
      by_cases e : f 0 = m
      · obtain ⟨r,hr,he⟩ := ih (fun i : Fin k => f i.succ)
          (fun _ _ h' => h (Fin.succ_lt_succ_iff.mpr h')) (fun i => by
            rw [← e]; exact h (Fin.succ_pos _))
        refine ⟨m.choose (k+1) + r,by omega,?_⟩
        intro i j
        rw [pack,Nat.testBit_or,Nat.testBit_shiftLeft,beyond _ _ _ _ _ (by rw [Nat.succ_eq_add_one k]; omega)]
        simp only [Nat.le_add_right,ge_iff_le,decide_true,Bool.true_and,Bool.false_or,
          Nat.add_sub_cancel_left]
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.val_zero, ↓reduceIte,e]
          cases g : m.testBit i <;> simp [mask_bit,hr]
        | succ j => simpa using he i j
      · obtain ⟨r,hr,he⟩ := ih f h (fun i => lt_of_le_of_lt (h.antitone (Fin.zero_le _))
            (by have := g 0; omega))
        refine ⟨r,by omega,?_⟩
        intro i j
        rw [pack,Nat.testBit_or,Nat.testBit_shiftLeft,he]
        simp [show ¬r ≥ m.choose (k+1) by omega]

def bit (F : Type*) [Field F] (b : Bool) : F := if b then 1 else 0
def read (F : Type*) [Field F] (t : ℕ) (A : T) : Matrix I I F :=
  Matrix.of fun i j => bit F ((A i j).testBit t)

def label (a : I → Bool) : ℕ :=
  (a 0).toNat + 2*((a 1).toNat + 2*((a 2).toNat + 2*((a 3).toNat + 2*(a 4).toNat)))

lemma label_ok (a : I → Bool) :
    label a < 32 ∧ ∀ i : I, (label a).testBit i.val = a i := by
  have aux : ∀ a b c d e : Bool,
      let r := a.toNat + 2*(b.toNat + 2*(c.toNat + 2*(d.toNat + 2*e.toNat)))
      r < 32 ∧ r.testBit 0 = a ∧ r.testBit 1 = b ∧ r.testBit 2 = c ∧
        r.testBit 3 = d ∧ r.testBit 4 = e := by decide
  obtain ⟨h,h0,h1,h2,h3,h4⟩ := aux (a 0) (a 1) (a 2) (a 3) (a 4)
  refine ⟨h,?_⟩
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

lemma sort (v : I → ℕ) (hv : Function.Injective v) : ∃ p : Perm I, StrictAnti (v ∘ p) := by
  let s := Finset.univ.image v
  have hs : s.card = 5 := by
    rw [Finset.card_image_of_injective _ hv,Finset.card_univ,Fintype.card_fin]
  let e := s.orderIsoOfFin hs
  have aux (i : I) : ∃ j, v j = (e i.rev).val :=
    let ⟨j,_,hj⟩ := Finset.mem_image.mp (e i.rev).property
    ⟨j,hj⟩
  choose p hp using aux
  have he : StrictAnti (v ∘ p) := by
    intro i j h
    simp only [Function.comp_apply,hp]
    exact e.strictMono (Fin.rev_lt_rev.mpr h)
  have hi : Function.Injective p := fun i j hij => he.injective (congrArg v hij)
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi),he⟩

lemma cover (hq : Fintype.card F = 2) (A : Matrix I I F) (hu : IsUnit A) :
    ∃ (p : Perm I) (b : Fin 25) (t : ℕ), t < 8192 ∧
      ∀ i j, read F t (data (b.val * 8192) 8192) i j = A i (p j) := by
  classical
  let a := fun j i => decide (A i j = 1)
  have he (i j) : bit F (a j i) = A i j := by
    rcases bit_cases hq (A i j) with e|e <;> simp [bit,a,e]
  let v := fun j => label (a j)
  have hv : Function.Injective v := by
    intro j k e
    have hc : A.col j = A.col k := by
      ext i
      change A i j = A i k
      rw [← he,← he,← (label_ok (a j)).2 i,← (label_ok (a k)).2 i]
      exact congrArg (fun r : ℕ => bit F (r.testBit i.val)) e
    have h : (Pi.single j 1 : I → F) = Pi.single k 1 := by
      apply mulVec_injective_of_isUnit hu
      rw [mulVec_single,mulVec_single,hc]
    by_contra hn
    simpa [hn] using congrFun h j
  obtain ⟨p,hp⟩ := sort _ hv
  obtain ⟨r,hr,eq⟩ := locate _ hp (fun j => (label_ok _).1)
  have c : Nat.choose 32 5 = 201376 := by decide +kernel
  change r < Nat.choose 32 5 at hr
  rw [c] at hr
  refine ⟨p,⟨r/8192,by omega⟩,r%8192,by omega,?_⟩
  intro i j
  change bit F (((pack 5 32 i.val j.val >>> (r/8192*8192)) &&& mask 8192).testBit (r%8192)) = _
  rw [Nat.testBit_and,mask_bit,decide_eq_true (by omega : r%8192 < 8192),Bool.and_true,Nat.testBit_shiftRight,
    show r/8192*8192 + r%8192 = r by omega,eq]
  change bit F ((label (a (p j))).testBit i.val) = _
  rw [(label_ok _).2,he]

end ThompsonCyclicMatrix.Slice
