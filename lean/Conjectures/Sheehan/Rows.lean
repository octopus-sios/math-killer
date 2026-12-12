import Conjectures.Sheehan.Edges

/-! # Exact row-list semantics, with repetitions denoting multiplicity -/

namespace Sheehan.Cube
open Finset

abbrev Rows := List Entry

noncomputable def meaning (l : Rows) : Profile X :=
  fun f => (l.map (fun x => f x.sig)).sum

def compatible (d : X → ℕ) (s : Entry) : Bool :=
  (List.finRange 6).all fun i => decide (s.d i ≤ 2 ∧ d i ≤ s.d i + 2)

def cross (d : X → ℕ) (p q : Rows) : Rows :=
  p.flatMap fun a => ((q.map (combine a)).filter (compatible d))

def changeBag (B : List X) (p : Rows) : Rows :=
  p.map fun a => ⟨fun i => if B.contains i then a.d i else 0,a.flags⟩

def prune (B : List X) (p : Rows) : Rows :=
  p.filter fun a => !(dead B a)

def passTest (B : List X) (n : ℕ) (a : Entry) : Bool :=
  (List.finRange 64).all (fun i => !(a.flags true true).testBit i.val) &&
    B.all fun x => a.d x == n

open scoped Classical

lemma compatible_iff (d : X → ℕ) (s : Entry) :
    compatible d s ↔ legal d s.sig.d := by
  simp [compatible,List.all_eq_true,legal,Entry.sig]

lemma meaning_append (p q : Rows) (f : Sig X → ℕ) :
    meaning (p ++ q) f = meaning p f + meaning q f := by simp [meaning]

lemma meaning_cons (a : Entry) (p : Rows) (f : Sig X → ℕ) :
    meaning (a :: p) f = f a.sig + meaning p f := by simp [meaning]

lemma cross_ok (d : X → ℕ) (p q : Rows) :
    meaning (cross d p q) = merge d (meaning p) (meaning q) := by
  funext f
  unfold merge
  induction p with
  | nil => simp [cross,meaning]
  | cons a p ih =>
    rw [show cross d (a :: p) q = ((q.map (combine a)).filter (compatible d)) ++ cross d p q
        from rfl,meaning_append,meaning_cons,ih]
    congr 1
    clear ih
    induction q with
    | nil => simp [meaning]
    | cons b q iq =>
      have e : compatible d (combine a b) ↔ legal d (a.sig.d + b.sig.d) :=
        compatible_iff d _
      simp only [List.map_cons,List.filter_cons,meaning_cons]
      by_cases ok : compatible d (combine a b)
      · rw [ite_eq_left ok,meaning_cons,iq,combine_correct,ite_eq_left (e.mp ok)]
      · rw [ite_eq_right ok,iq,ite_eq_right (mt e.mpr ok),zero_add]

lemma change_ok (B : List X) (p : Rows) :
    meaning (changeBag B p) = rebag B.toFinset (meaning p) := by
  funext f
  have e (d : X → ℕ) : trim B.toFinset d = fun i => if i ∈ B then d i else 0 := by
    funext i; simp [trim]
  simp [meaning,changeBag,rebag,List.map_map,Function.comp_def,Entry.sig,e]

lemma prune_ok (B : List X) (p : Rows) :
    meaning (prune B p) = screen B.toFinset (meaning p) := by
  funext f
  unfold prune screen
  induction p with
  | nil => simp [meaning]
  | cons a p ih =>
    rw [List.filter_cons,meaning_cons]
    by_cases h : dead B a
    · simp [h,ih,(dead_correct _ _).mp h]
    · simp [h,meaning_cons,ih,mt (dead_correct _ _).mpr h]

lemma pass_ok (B : List X) (n : ℕ) (a : Entry) :
    passTest B n a ↔ single a.sig.tests ∧ ∀ x ∈ B.toFinset, a.sig.d x = n := by
  simp only [passTest,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,
    Bool.not_eq_true',beq_iff_eq,List.mem_toFinset,Entry.sig,single,bit,decide_true]
  apply and_congr_left
  intro _
  constructor
  · intro h c
    rw [h ⟨index c,index_lt c⟩]
    decide
  · intro h i
    have surj : ∀ j : Fin 64, index (fun k => j.val.testBit k.val) = j.val := by decide +kernel
    have := h (fun k => i.val.testBit k.val)
    rw [surj] at this
    exact Bool.eq_false_iff.mpr this

lemma count_ok (B : List X) (n : ℕ) (p : Rows) :
    (p.filter (passTest B n)).length = meaning p (demand B.toFinset n) := by
  induction p with
  | nil => simp [meaning]
  | cons a p ih =>
    rw [List.filter_cons,meaning_cons,← ih]
    by_cases h : passTest B n a
    · rw [ite_eq_left h,demand,ite_eq_left ((pass_ok _ _ _).mp h),List.length_cons,add_comm]
    · rw [ite_eq_right h,demand,ite_eq_right (mt (pass_ok _ _ _).mpr h),zero_add]

end Sheehan.Cube
