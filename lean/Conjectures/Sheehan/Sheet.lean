import Conjectures.Sheehan.Initial
import Conjectures.Sheehan.Packed

/-!
# Multiplicity sheets

One column is an entire profile. Signatures index rows. Columns of the
same sheet may use the same signature many times, even on different
rows: its coefficient in the semantics is then the sum over those rows.
-/

namespace Sheehan.Sheet
open Cube

structure Row where
  key : Entry
  qty : Lanes

abbrev Batch := List Row
abbrev TestFn := Sig X → ℕ

noncomputable def eval (p : Batch) (i : ℕ) (f : TestFn) : ℕ :=
  (p.map fun a => a.qty.val i * f a.key.sig).sum

@[simp] theorem eval_nil (i : ℕ) (f : TestFn) : eval [] i f = 0 := rfl
@[simp] theorem eval_cons (a : Row) (p : Batch) (i : ℕ) (f : TestFn) :
    eval (a::p) i f = a.qty.val i * f a.key.sig + eval p i f := by simp [eval]

@[simp] theorem eval_append (p q : Batch) (i : ℕ) (f : TestFn) :
    eval (p++q) i f = eval p i f + eval q i f := by simp [eval]

lemma capMul (a : ℕ) {b c : ℕ} (h : min 6 b ≤ c) :
    min 6 (a*b) ≤ a*c := by
  by_cases z : a = 0
  · simp [z]
  by_cases lt : b ≤ c
  · exact (min_le_right ..).trans (Nat.mul_le_mul_left _ lt)
  have := Nat.mul_le_mul_right c (show 1 ≤ a by omega)
  omega

lemma stable (p : Batch) (i : ℕ) : Stable (eval p i) := by
  intro f g h
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [eval_cons,eval_cons]
    have := capMul (a.qty.val i) (h a.key.sig)
    omega

lemma pick {p : Batch} {i : ℕ} {f : TestFn} (h : 0 < eval p i f) :
    ∃ a ∈ p, 0 < a.qty.val i ∧ 0 < f a.key.sig := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
    rw [eval_cons] at h
    by_cases hz : 0 < eval p i f
    · obtain ⟨b,hb,hb'⟩ := ih hz
      exact ⟨b,List.mem_cons_of_mem _ hb,hb'⟩
    exact ⟨a,List.mem_cons_self ..,
      Nat.pos_of_ne_zero (fun e => by rw [e,zero_mul] at h; omega),
      Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at h; omega)⟩

lemma le_eval {p : Batch} {a : Row} (ha : a ∈ p) (i : ℕ) (f : TestFn) :
    a.qty.val i * f a.key.sig ≤ eval p i f := by
  induction p with
  | nil => simp at ha
  | cons x p ih =>
    rw [eval_cons]
    rcases List.mem_cons.mp ha with rfl|ha
    · omega
    exact (ih ha).trans (by omega)

lemma atomic (p : Batch) (i : ℕ) : Atomic (eval p i) := by
  intro f h
  obtain ⟨a,ha,pa,fa⟩ := pick h.1
  have aux (g : TestFn) : g a.key.sig ≤ eval p i g := by
    exact (Nat.le_mul_of_pos_left _ pa).trans (le_eval ha i g)
  exact ⟨_,⟨fa,(aux f).trans_lt h.2⟩,fun g hg => hg.trans_le (aux g)⟩

lemma supports {p : Batch} {P : Sig X → Prop} (hp : ∀ a ∈ p, P a.key.sig) (i : ℕ) :
    Supports P (eval p i) := by
  intro f h
  obtain ⟨a,ha,pa,fa⟩ := pick h
  exact ⟨_,hp a ha,fa,fun g => (Nat.le_mul_of_pos_left _ pa).trans (le_eval ha i g)⟩

/-- Only the success direction is needed. -/
def same (x y : Entry) : Bool :=
  x.d 0 == y.d 0 && x.d 1 == y.d 1 && x.d 2 == y.d 2 &&
  x.d 3 == y.d 3 && x.d 4 == y.d 4 && x.d 5 == y.d 5 &&
  x.flags false false == y.flags false false && x.flags false true == y.flags false true &&
  x.flags true false == y.flags true false && x.flags true true == y.flags true true

lemma same_eq {x y : Entry} (h : same x y) : x = y := by
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩ := h
  cases x; cases y
  congr 1
  · funext i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
  · funext i j; cases i <;> cases j <;> assumption

/-- Align a transition output and the proposed library. Coalesce only
on the output side, so library columns are never silently weakened. -/
structure Cell where
  key : Entry
  out : Lanes
  rep : Lanes

def add (x : Row) : List Cell → List Cell
  | [] => [⟨x.key,x.qty,.zero⟩]
  | y :: ys => if same x.key y.key then ⟨y.key,x.qty.plus y.out,y.rep⟩ :: ys
               else y :: add x ys

def align (p q : Batch) : List Cell :=
  p.foldr add (q.map fun y => ⟨y.key,.zero,y.qty⟩)

def lhs (l : List Cell) := l.map fun x => Row.mk x.key x.out
def rhs (l : List Cell) := l.map fun x => Row.mk x.key x.rep

private lemma add_r (x : Row) (l : List Cell) (i : ℕ) (f : TestFn) :
    eval (rhs (add x l)) i f = eval (rhs l) i f := by
  induction l with
  | nil => simp [add,rhs]
  | cons y l ih =>
    rw [add]
    unfold rhs at *
    split <;> simp [ih]

private lemma add_l (x : Row) (l : List Cell) (i : ℕ) (f : TestFn) :
    min 6 (eval (lhs (add x l)) i f) = min 6 (x.qty.val i * f x.key.sig + eval (lhs l) i f) := by
  induction l with
  | nil => simp [add,lhs]
  | cons y l ih =>
    rw [add]
    unfold lhs at *
    split
    · rename_i h
      rw [same_eq h]
      simp only [List.map_cons,eval_cons,Lanes.plus_val]
      have h := capMul (f y.key.sig) (le_refl (min 6 (x.qty.val i + y.out.val i)))
      rw [mul_comm (f _),mul_comm (f _),Nat.add_mul] at h
      have hh := Nat.mul_le_mul_right (f y.key.sig) (min_le_right 6 (x.qty.val i + y.out.val i))
      rw [Nat.add_mul] at hh
      omega
    · simp only [List.map_cons,eval_cons]
      omega

theorem align_r (p q : Batch) (i : ℕ) : eval (rhs (align p q)) i = eval q i := by
  funext f
  induction p with
  | nil => simp [rhs,align,List.map_map,Function.comp_def]
  | cons x p ih => exact (add_r x (align p q) i f).trans ih

theorem align_l (p q : Batch) (i : ℕ) (f : TestFn) :
    min 6 (eval (lhs (align p q)) i f) = min 6 (eval p i f) := by
  induction p with
  | nil =>
    simp only [align,List.foldr_nil,lhs]
    induction q <;> simp_all
  | cons x p ih =>
    change min 6 (eval (lhs (add x (align p q))) i f) = _
    rw [add_l,eval_cons]
    omega

end Sheehan.Sheet
