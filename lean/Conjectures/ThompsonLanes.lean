import Conjectures.ThompsonLocate

/-! Interpreting a single bit plane in an arbitrary field of order two. -/
namespace ThompsonCyclicMatrix.Slice
open Equiv Matrix
variable {F : Type*} [Field F] [Fintype F] {t n : ℕ}

variable [CharP F 2]

omit [Fintype F] [CharP F 2] in
lemma bit_prod (a b : Bool) : bit F (a && b) = bit F a * bit F b := by
  cases a <;> cases b <;> simp [bit]

omit [Fintype F] in
lemma bit_add (a b : Bool) : bit F (a ^^ b) = bit F a + bit F b := by
  cases a <;> cases b <;> simp [bit,CharTwo.add_self_eq_zero]

omit [Fintype F] in
lemma read_mm (A B : T) : read F t (mm A B) = read F t A * read F t B := by
  ext i j
  simp only [read,mm,of_apply,Nat.testBit_xor,Nat.testBit_and,bit_add,bit_prod,
    mul_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

omit [Fintype F] in
lemma read_sum (A B : T) : read F t (sumM A B) = read F t A + read F t B := by
  ext i j
  simp only [read,sumM,of_apply,Nat.testBit_xor,bit_add,Matrix.add_apply]

omit [Fintype F] [CharP F 2] in
lemma read_unit (ht : t < n) :
    read F t (fun i j => if i = j then mask n else 0) = 1 := by
  ext i j; by_cases e : i = j <;> simp [read,e,mask_bit,ht,bit,one_apply]

lemma any_bit (x : V) :
    (any5 x).testBit t = true ↔ ∃ i, (x i).testBit t = true := by
  simp only [any5,Nat.testBit_or,Bool.or_eq_true]
  constructor
  · rintro ((((h|h)|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  · rintro ⟨i,h⟩
    fin_cases i
    · exact .inl (.inl (.inl (.inl h)))
    · exact .inl (.inl (.inl (.inr h)))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h

omit [Fintype F] [CharP F 2] in
lemma nz_bit (F : Type*) [Field F] (A : T) : (nz A).testBit t = true ↔ read F t A ≠ 0 := by
  simp only [nz,any_bit]
  constructor
  · rintro ⟨i,j,h⟩ e
    have := congrArg (fun M : Matrix I I F => M i j) e
    simp [read,h,bit] at this
  · intro h; by_contra! e
    apply h; ext i j
    simp [read,bit,e i j]

lemma pass_bit (hq : Fintype.card F = 2) (ht : t < n) (A : T)
    (hu : IsUnit (read F t A)) :
    (pass n A).testBit t = true ↔ minpoly F (read F t A) = (read F t A).charpoly := by
  rw [← quartic_iff hq _ hu]
  simp only [pass,Nat.testBit_and,Bool.and_eq_true,nz_bit F,read_sum,read_mm,read_unit ht]
  let B := read F t A
  have two : B * B = B ^ 2 := (sq _).symm
  have three : B * B ^ 2 = B ^ 3 := (pow_succ' _ 2).symm
  have four : B * B ^ 3 = B ^ 4 := (pow_succ' _ 3).symm
  simp only [show read F t A = B from rfl,two,three,four]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h12⟩,h23⟩,h31⟩,h123⟩ a b c
    rcases bit_cases hq a with rfl|rfl <;>
      rcases bit_cases hq b with rfl|rfl <;>
      rcases bit_cases hq c with rfl|rfl <;>
      simp only [zero_smul,one_smul,add_zero] <;> first | assumption | rwa [add_right_comm]
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · simpa using h 0 0 0
    · simpa using h 1 0 0
    · simpa using h 0 1 0
    · simpa using h 0 0 1
    · simpa using h 1 1 0
    · simpa using h 0 1 1
    · simpa [add_right_comm] using h 1 0 1
    · simpa using h 1 1 1

private lemma folded (l : List ℕ) (h : (l.foldr Nat.lor 0).testBit t = true) :
    ∃ x ∈ l, x.testBit t = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    change (a ||| l.foldr Nat.lor 0).testBit t = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with e|e
    · exact ⟨a,by simp,e⟩
    obtain ⟨x,hx,g⟩ := ih e
    exact ⟨x,List.mem_cons_of_mem _ hx,g⟩

omit [Fintype F] in
lemma nonsingular (ht : t < n) (A : T) (hu : IsUnit (read F t A)) :
    (singular n A).testBit t ≠ true := by
  intro h
  obtain ⟨x,hx,he⟩ := folded _ h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
  let f (i j : I) := if (r+1).testBit j.val then A i j else 0
  let g (i : I) := f i 0 ^^^ f i 1 ^^^ f i 2 ^^^ f i 3 ^^^ f i 4
  change (mask n ^^^ any5 g).testBit t = true at he
  rw [Nat.testBit_xor,mask_bit,decide_eq_true ht] at he
  have neg : ¬(any5 g).testBit t = true := by intro e; rw [e] at he; contradiction
  let v (j : I) := bit F ((r+1).testBit j.val)
  have hz : read F t A *ᵥ v = 0 := by
    ext i
    have h0 : (g i).testBit t = false := Bool.eq_false_iff.mpr (fun e => neg ((any_bit g).mpr ⟨i,e⟩))
    have hj (j : I) : bit F ((f i j).testBit t) = read F t A i j * v j := by
      unfold f v
      cases e : (r+1).testBit j.val <;> simp [bit,read]
    have h1 := congrArg (bit F) h0
    simp only [g,Nat.testBit_xor,bit_add,hj,add_assoc] at h1
    simp only [mulVec,dotProduct,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    exact h1
  have hv := mulVec_injective_of_isUnit hu (hz.trans (mulVec_zero _).symm)
  have aux : ∀ a : Fin 31, ∃ i : I, (a.val+1).testBit i.val = true := by decide +kernel
  obtain ⟨i,hi⟩ := aux ⟨r,List.mem_range.mp hr⟩
  change (r+1).testBit i.val = true at hi
  have e := congrFun hv i
  simp [v,bit,hi] at e

end ThompsonCyclicMatrix.Slice
