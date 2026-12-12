import Conjectures.ThompsonLocate

/-! Address arithmetic for the permutation blocks and correctness of the
seven-plane binary counter. -/
namespace ThompsonCyclicMatrix.Slice
open Equiv Matrix
variable {F : Type*} [Field F] [Fintype F] {t n : ℕ}

lemma stack_eq (ht : t < n) (A : T) (ps : List (Perm I)) (k : ℕ) (hk : k < ps.length)
    (i j : I) :
    (stack n A ps i j).testBit (k*n+t) = (A i (ps[k] j)).testBit t := by
  have e (x : V) (a : I) : at5 x a = x a := by
    fin_cases a <;> rfl
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
    rw [stack,List.foldr_cons,Nat.testBit_or,Nat.testBit_and,mask_bit,Nat.testBit_shiftLeft,e]
    cases k with
    | zero => simp [ht,not_le.mpr ht]
    | succ k =>
      have h : n ≤ (k+1)*n+t := by rw [Nat.succ_mul]; omega
      have g : (k+1)*n+t-n = k*n+t := by rw [Nat.succ_mul]; omega
      simp only [decide_eq_false (not_lt.mpr h), Bool.and_false,Bool.false_or,
        decide_eq_true h,Bool.true_and,g,List.getElem_cons_succ]
      exact ih k (by simpa using hk)

private lemma inc_val (t x : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    value t (inc x f) k + ((carry x f k).testBit t).toNat * 2^k =
    value t f k + (x.testBit t).toNat := by
  have aux : ∀ a b : Bool, (a ^^ b).toNat + (a && b).toNat * 2 = a.toNat + b.toNat := by decide
  induction k with
  | zero => simp [carry,value]
  | succ k ih =>
    rw [value,value,inc,carry,Nat.testBit_and,Nat.testBit_xor,pow_succ]
    have g := aux ((f k).testBit t) ((carry x f k).testBit t)
    calc
      _ = value t (inc x f) k + ((carry x f k).testBit t).toNat * 2^k +
          ((f k).testBit t).toNat * 2^k := by
        rw [show ∀ a b c r : ℕ, a + b*r + c*(r*2) = a + (b+c*2)*r by intros;ring,g]
        ring
      _ = _ := by rw [ih]; ring

lemma count_val (t : ℕ) (l : List ℕ) (hl : l.length ≤ 120) :
    value t (l.foldr inc (fun _ => 0)) 7 = l.countP (fun x => x.testBit t) := by
  induction l with
  | nil => simp [value]
  | cons x l ih =>
    rw [List.foldr_cons,List.countP_cons]
    have h := inc_val t x (l.foldr inc (fun _ => 0)) 7
    rw [ih (by simp at hl; omega)] at h
    have hc := List.countP_le_length (p := fun x => x.testBit t) (l := l)
    rw [List.length_cons] at hl
    cases e : x.testBit t <;>
      cases g : (carry x (l.foldr inc (fun _ => 0)) 7).testBit t <;>
      simp only [e,g,Bool.toNat_true,Bool.toNat_false] at h <;> simp <;> omega

lemma value_lb (w : ℕ → ℕ) (h : (w 6).testBit t = true ∨ (w 5).testBit t = true ∨
    ((w 4).testBit t = true ∧ (w 3).testBit t = true)) : 24 ≤ value t w 7 := by
  rcases h with e|e|⟨e,g⟩
  · simp [value,e]
  · simp [value,e]; omega
  · simp [value,e,g]; omega

lemma checked {o : ℕ} (ht : t < n) (e : bound o n = mask n)
    (hs : (singular n (data o n)).testBit t ≠ true) :
    24 ≤ value t (score n (data o n)) 7 := by
  have h := congrArg (fun x : ℕ => x.testBit t) e
  simp only [bound,Nat.testBit_and,Nat.testBit_or,mask_bit,decide_eq_true ht,
    Bool.and_true,Bool.or_eq_true,Bool.and_eq_true,hs,Bool.false_eq_true,or_false] at h
  exact value_lb _ (or_assoc.mp h)


end ThompsonCyclicMatrix.Slice
