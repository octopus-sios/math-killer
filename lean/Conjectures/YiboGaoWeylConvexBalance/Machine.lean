import Conjectures.YiboGaoWeylConvexBalance.Canonical

/-!
# A two-mask covering language for fully commutative elements

Read the letters from right to left, i.e. bottom to top. Bits in z
are visible letters, bits in o have just one blocker joined by a
3-bond. A letter surviving in z must be smaller than the new top.
On nonsimply laced diagrams this deliberately overapproximates:
longer braids are not tested.
-/

namespace YiboGaoWeylConvexBalance.Automaton

open Cuts CoxeterSystem

variable {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W)

structure Masks (n : ℕ) where
  free : Fin n → ℕ
  bond : Fin n → ℕ

namespace Masks

def Correct (d : Masks n) (M : CoxeterMatrix (Fin n)) :=
  ∀ i, d.free i < 2^n ∧ ∀ j : Fin n,
    ((d.free i).testBit j.val = true ↔ M j i = 2) ∧
    ((d.bond i).testBit j.val = true ↔ M j i = 3)

variable (d : Masks n)

def allow (z o : ℕ) (i : Fin n) : Bool :=
  !((z ||| o).testBit i.val) && decide ((z &&& d.free i) < 2^i.val)

def nextZ (z : ℕ) (i : Fin n) := (z &&& d.free i) ||| 2^i.val

def nextO (z o : ℕ) (i : Fin n) := (o &&& d.free i) ||| (z &&& d.bond i)

def pass : ℕ → ℕ → List (Fin n) → Prop
  | _,_,[] => True
  | z,o,i::a => d.allow z o i = true ∧ pass (d.nextZ z i) (d.nextO z o i) a

/-- Count accepted words including the empty word. A reachable depth
exhaustion adds a sentinel larger than any count used below. -/
def count : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 1000000
  | k+1,z,o => 1 + ((List.finRange n).map fun i =>
      if d.allow z o i then count k (d.nextZ z i) (d.nextO z o i) else 0).sum

lemma shorter {k z o : ℕ} {a : List (Fin n)} (h : d.pass z o a)
    (lt : d.count k z o < 1000000) : a.length < k := by
  induction k generalizing a z o with
  | zero => simp [count] at lt
  | succ k ih =>
    cases a with
    | nil => simp
    | cons i a =>
      obtain ⟨ok,tail⟩ := h
      rw [count] at lt
      apply Nat.succ_lt_succ
      refine ih tail (lt_of_le_of_lt ?_ (lt_of_le_of_lt (Nat.le_add_left ..) lt))
      apply List.single_le_sum (by simp)
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,by simp only [ok,ite_true]⟩

private def Witness (M : CoxeterMatrix (Fin n)) (a : List (Fin n)) (z o : ℕ) :=
  ∀ i : Fin n, (z.testBit i.val = true → Visible M a i) ∧
    (o.testBit i.val = true → Single M a i)

variable {d} (correct : d.Correct M)
include correct

private lemma advance {a : List (Fin n)} {z o : ℕ} (state : Witness M a z o) (i : Fin n) :
    Witness M (i::a) (d.nextZ z i) (d.nextO z o i) := by
  intro j
  simp only [nextZ,nextO,Nat.testBit_or,Nat.testBit_and,Nat.testBit_two_pow,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    ((correct i).2 j).1,((correct i).2 j).2]
  constructor
  · rintro (⟨hit,comm⟩|eq)
    · obtain ⟨l,r,ha,hc⟩ := (state j).1 hit
      exact ⟨i::l,r,by simp [ha],by simp [comm]; exact hc⟩
    · have eqij : i = j := Fin.ext eq
      subst j
      exact ⟨[],a,rfl,by simp⟩
  · rintro (⟨hit,comm⟩|⟨hit,dep⟩)
    · obtain ⟨l,b,r,k,ha,hb,hc,hd⟩ := (state j).2 hit
      exact ⟨i::l,b,r,k,by simp [ha],hb,by simp [comm]; exact hc,hd⟩
    · obtain ⟨l,r,ha,hc⟩ := (state j).1 hit
      exact ⟨[],l,r,i,by simp [ha],dep,by simp,hc⟩

private lemma permit {a : List (Fin n)} {z o : ℕ} (state : Witness M a z o) (i : Fin n)
    (can : Canonical M (i::a)) (safe : Safe M (i::a)) : d.allow z o i = true := by
  obtain ⟨_,v,b⟩ := safe
  obtain ⟨_,top⟩ := can
  have noZ : z.testBit i.val = false := by
    rw [← Bool.not_eq_true]; exact fun h => v ((state i).1 h)
  have noO : o.testBit i.val = false := by
    rw [← Bool.not_eq_true]; exact fun h => b ((state i).2 h)
  simp only [allow,Nat.testBit_or,noZ,noO,Bool.or_false,Bool.not_false,Bool.true_and,
    decide_eq_true_eq]
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [Nat.testBit_and]
  by_cases lt : j < n
  · rw [← Bool.not_eq_true, Bool.and_eq_true]
    rintro ⟨hit,free⟩
    let k : Fin n := ⟨j,lt⟩
    have le := top k ((state k).1 hit) ((M.symmetric i k).trans (((correct i).2 k).1.mp free))
    have eq : j = i.val := le_antisymm le hj
    rw [eq,noZ] at hit
    contradiction
  · have le := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt lt)
    rw [Nat.testBit_lt_two_pow ((correct i).1.trans_le le),Bool.and_false]

theorem accept {a : List (Fin n)} (can : Canonical M a) (safe : Safe M a) :
    d.pass 0 0 a.reverse := by
  suffices lift : ∀ b : List (Fin n), (∀ z o, Witness M a z o → d.pass z o b) →
      d.pass 0 0 (a.reverse ++ b) by
    simpa using lift [] (fun _ _ _ => by simp [pass])
  induction a with
  | nil =>
    intro b h
    exact h 0 0 (by simp [Witness])
  | cons i a ih =>
    intro b h
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih can.1 safe.1
    intro z o w
    exact ⟨permit correct w i can safe,h _ _ (advance correct w i)⟩

theorem cover {w : W} (fc : FullyCommutative cs w) :
    ∃ a, cs.IsReduced a ∧ cs.wordProd a = w ∧ d.pass 0 0 a.reverse := by
  obtain ⟨a,r,e,can⟩ := canonical_word cs w
  exact ⟨a,r,e,accept correct can (safe_of_fc cs [] r (by simpa [e] using fc))⟩

theorem length_bound {k : ℕ} (lt : d.count k 0 0 < 1000000)
    {w : W} (fc : FullyCommutative cs w) : cs.length w < k := by
  obtain ⟨a,r,rfl,h⟩ := cover cs correct fc
  simpa [r.eq] using shorter d h lt

end Masks

end YiboGaoWeylConvexBalance.Automaton
