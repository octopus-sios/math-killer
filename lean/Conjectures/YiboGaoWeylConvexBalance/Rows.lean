import Conjectures.YiboGaoWeylConvexBalance.Coverage

/-!
# An exact ideal counter for the finite remainder

A row stores the labels forbidden by already omitted points and a bit
per word position. When prepending i, omission always works; inclusion
works precisely when i is not forbidden. We build only actual ideals.
-/

namespace YiboGaoWeylConvexBalance.Automaton.Masks

open Cuts Ideals

variable {n : ℕ} {M : CoxeterMatrix (Fin n)} (d : Masks n)

abbrev Entry := ℕ × ℕ

def addBit (i : Fin n) (p : Entry) (b : Bool) : Entry :=
  if b then (p.1,2*p.2+1) else (p.1 ||| (2^n - (d.free i + 1)),2*p.2)

def children (i : Fin n) (p : Entry) : List Entry :=
  if p.1.testBit i.val then [d.addBit i p false] else
    [d.addBit i p false,d.addBit i p true]

def rows : List (Fin n) → List Entry
  | [] => [(0,0)]
  | i::a => (rows a).flatMap (d.children i)

def readRow (a : List (Fin n)) (p : Entry) (k : Fin a.length) := p.2.testBit k.val

lemma head_bit (a : List (Fin n)) (i : Fin n) (p : Entry) (b : Bool) :
    readRow (i::a) (d.addBit i p b) 0 = b := by
  cases b <;> simp [readRow,addBit,Nat.testBit_zero]

lemma tail_bits (a : List (Fin n)) (i : Fin n) (p : Entry) (b : Bool) (k : Fin a.length) :
    readRow (i::a) (d.addBit i p b) k.succ = readRow a p k := by
  have div : (d.addBit i p b).2 / 2 = p.2 := by cases b <;> simp [addBit]; omega
  simp only [readRow,Fin.val_succ,Nat.testBit_succ,div]

lemma mem_children {i : Fin n} {p q : Entry} :
    q ∈ d.children i p ↔ ∃ b, (b = true → p.1.testBit i.val = false) ∧ q = d.addBit i p b := by
  cases h : p.1.testBit i.val <;> simp [children,h,Bool.exists_bool]

lemma unique_row (a : List (Fin n)) {p q : Entry} (hp : p ∈ d.rows a) (hq : q ∈ d.rows a)
    (e : readRow a p = readRow a q) : p = q := by
  induction a generalizing p q with
  | nil => simp [rows] at hp hq; exact hp.trans hq.symm
  | cons i a ih =>
    obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨y,hy,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨b,_,rfl⟩ := (d.mem_children).mp hp
    obtain ⟨c,_,rfl⟩ := (d.mem_children).mp hq
    have eq := congrFun e 0
    rw [head_bit,head_bit] at eq
    have xy := ih hx hy (by
      funext k
      have := congrFun e k.succ
      rwa [tail_bits,tail_bits] at this)
    rw [eq,xy]

lemma distinct (a : List (Fin n)) : (d.rows a).Nodup := by
  induction a with
  | nil => simp [rows]
  | cons i a ih =>
    rw [rows,List.nodup_flatMap]
    constructor
    · intro p _
      have ne : d.addBit i p false ≠ d.addBit i p true := by
        intro e
        have eq := congrArg (fun q => readRow (i::a) q 0) e
        simp only [head_bit] at eq; contradiction
      unfold children; split <;> simp [ne]
    · apply ih.pairwise_of_forall_ne
      intro x hx y hy ne
      apply List.disjoint_left.mpr
      intro z zx zy
      obtain ⟨b,_,xb⟩ := (d.mem_children).mp zx
      obtain ⟨c,_,yc⟩ := (d.mem_children).mp zy
      apply ne
      apply d.unique_row a hx hy
      funext k
      rw [← d.tail_bits a i x b k,← d.tail_bits a i y c k,← xb,← yc]

def freeAt (M : CoxeterMatrix (Fin n)) (a : List (Fin n)) (I : Fin a.length → Bool)
    (i : Fin n) : Prop := ∀ j, M i (a.get j) ≠ 2 → I j = true

lemma closed_cons (i : Fin n) (a : List (Fin n)) (I : Fin (i::a).length → Bool) :
    Closed (heap M (i::a)) I ↔
      Closed (heap M a) (fun j => I j.succ) ∧ (I 0 = true → freeAt M a (fun j => I j.succ) i) := by
  simp only [Closed,heap,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun x y e => h x.succ y.succ ⟨Fin.succ_lt_succ_iff.mpr e.1,e.2⟩,?_⟩
    exact fun e j dep => h j.succ 0 ⟨Fin.succ_pos _,dep⟩ e
  · rintro ⟨h,h₀⟩ x y
    cases x using Fin.cases with
    | zero => intro e; exact False.elim (Fin.not_lt_zero _ e.1)
    | succ x =>
      cases y using Fin.cases with
      | zero => exact fun e b => h₀ b x e.2
      | succ y => exact fun e => h x y ⟨Fin.succ_lt_succ_iff.mp e.1,e.2⟩

variable {d} (ok : d.Correct M)
include ok

lemma forbidden (a : List (Fin n)) {p : Entry} (hp : p ∈ d.rows a) (j : Fin n) :
    p.1.testBit j.val = false ↔ freeAt M a (readRow a p) j := by
  induction a generalizing p with
  | nil =>
    simp [rows] at hp; subst p
    simp [freeAt]
  | cons i a ih =>
    obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,_,rfl⟩ := (d.mem_children).mp hp
    have eq : freeAt M (i::a) (readRow (i::a) (d.addBit i x b)) j ↔
        (M j i ≠ 2 → b = true) ∧ freeAt M a (readRow a x) j := by
      constructor
      · intro h
        refine ⟨fun dep => (d.head_bit a i x b).symm.trans (h 0 dep),fun k dep => ?_⟩
        exact (d.tail_bits a i x b k).symm.trans (h k.succ dep)
      · rintro ⟨first,later⟩ k dep
        cases k using Fin.cases with
        | zero => rw [head_bit]; exact first dep
        | succ k => rw [tail_bits]; exact later k dep
    rw [eq,← ih hx]
    cases b
    · simp [addBit,Nat.testBit_or,Nat.testBit_two_pow_sub_succ (ok i).1,j.isLt,
        ((ok i).2 j).1,and_comm]
    · simp [addBit]

lemma sound (a : List (Fin n)) {p : Entry} (hp : p ∈ d.rows a) :
    Closed (heap M a) (readRow a p) := by
  induction a generalizing p with
  | nil => simp [Closed]
  | cons i a ih =>
    obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,hb,rfl⟩ := (d.mem_children).mp hp
    rw [closed_cons,head_bit]
    simp only [tail_bits]
    exact ⟨ih hx,fun e => (forbidden ok a hx i).mp (hb e)⟩

lemma complete (a : List (Fin n)) (I : Fin a.length → Bool) (h : Closed (heap M a) I) :
    ∃ p ∈ d.rows a, readRow a p = I := by
  induction a with
  | nil => exact ⟨(0,0),by simp [rows],funext fun k => Fin.elim0 k⟩
  | cons i a ih =>
    obtain ⟨ht,hb⟩ := (closed_cons i a I).mp h
    obtain ⟨x,hx,eq⟩ := ih _ ht
    refine ⟨d.addBit i x (I 0),List.mem_flatMap.mpr ⟨x,hx,(d.mem_children).mpr
      ⟨I 0,fun e => (forbidden ok a hx i).mpr (by rw [eq]; exact hb e),rfl⟩⟩,?_⟩
    funext k
    cases k using Fin.cases with
    | zero => exact d.head_bit ..
    | succ k => rw [tail_bits,eq]

end YiboGaoWeylConvexBalance.Automaton.Masks
