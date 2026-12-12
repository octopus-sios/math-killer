import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-!
Port calculus for quintic carving trees. An entry in a template is a word
of colours in a fixed ordering of distinguishable edges. A mask is always
relative to an explicit dictionary. We only need lower bounds on the sets
of achievable words; none of our tables has to decide infeasibility.
-/
namespace FiveRegular
open List

abbrev Word := List ℕ
abbrev Masks := List ℕ
abbrev Language (E : Type) := List E → Word → Prop

def pick {E : Type} (l : List E) (p : Word) := p.filterMap (fun i => l[i]?)
def paint (f : Word) (i : ℕ) := f.getD i 0
def palette := range 5

structure Stable {E : Type} (Q : Language E) : Prop where
  reorder : ∀ {l w}, Q l w → ∀ p : Word, Q (pick l p) (pick w p)
  recolor : ∀ {l w}, Q l w → ∀ f : Word, (palette.map (paint f)).Perm palette →
    Q l (w.map (paint f))

def Fits {E : Type} (Q : Language E) (l : List E) (W : List Word) (a : ℕ) : Prop :=
  ∀ i w, W[i]? = some w → a.testBit i → Q l w

variable {E : Type} {Q : Language E} {l : List E} {W : List Word}

theorem Fits.mono {a b : ℕ} (h : Fits Q l W a) (hle : b &&& a = b) :
    Fits Q l W b := by
  intro i w hw hb
  exact h i w hw ((Bool.and_eq_true_iff.mp
    (show (b.testBit i && a.testBit i) = true by rw [← Nat.testBit_and, hle, hb])).2)

theorem pick_perm {p q : Word} (h : p.Perm q) (l : List E) :
    (pick l p).Perm (pick l q) := h.filterMap _

theorem pick_range (l : List E) (m : ℕ) (hm : m ≤ l.length) :
    pick l (range m) = l.take m := by
  induction m with
  | zero => simp [pick]
  | succ m ih =>
    rw [range_succ, show pick l (range m ++ [m]) = pick l (range m) ++ pick l [m] from
      filterMap_append, ih (by omega), take_succ_eq_append_getElem (by omega : m < l.length)]
    simp [pick, getElem?_eq_getElem (by omega : m < l.length)]

theorem full_pick {p : Word} {n : ℕ} (h : p.Perm (range n)) (hl : l.length = n) :
    (pick l p).Perm l := by
  have H := pick_perm h l
  rwa [pick_range _ _ hl.ge, take_of_length_le hl.le] at H

def permOK : Word → Word → Bool
  | [], y => y.isEmpty
  | i::x, y => y.contains i && permOK x (y.erase i)

theorem permOK_sound {x y : Word} (h : permOK x y) : x.Perm y := by
  induction x generalizing y with
  | nil => simp [permOK] at h; rw [h]
  | cons i x ih =>
    simp only [permOK, Bool.and_eq_true, contains_iff_mem] at h
    exact ((ih h.2).cons i).trans (perm_cons_erase h.1).symm

def colorOK (f : Word) := permOK (palette.map (paint f)) palette

/-- Renumber colours in order of first use. Check the permutation even
for an ill-formed input, so no reliance on a well-formedness invariant. -/
def normal (x : Word) : Word :=
  let names := (x ++ palette).eraseDups
  let f := palette.map (fun i => names.idxOf i)
  if colorOK f then x.map (paint f) else x

theorem normal_sound (s : Stable Q) {x : Word} (h : Q l x) : Q l (normal x) := by
  unfold normal
  dsimp only
  split
  · exact s.recolor h _ (permOK_sound ‹_›)
  · exact h

def used {α : Type} : ℕ → List α → List α
  | _, [] => []
  | a, x :: xs => if a % 2 = 1 then x :: used (a/2) xs else used (a/2) xs

theorem mem_used {α : Type} {a : ℕ} {w : α} {xs : List α} :
    w ∈ used a xs ↔ ∃ i, xs[i]? = some w ∧ a.testBit i := by
  induction xs generalizing a with
  | nil => simp [used]
  | cons x xs ih =>
    have split : ∀ P : ℕ → Prop, (∃ i, P i) ↔ P 0 ∨ ∃ i, P (i+1) := by
      intro P
      constructor
      · rintro ⟨_|i,hi⟩
        · exact .inl hi
        · exact .inr ⟨_,hi⟩
      · rintro (h|⟨i,hi⟩)
        · exact ⟨0,h⟩
        · exact ⟨_,hi⟩
    rw [split]
    simp only [getElem?_cons_zero, Option.some.injEq, Nat.testBit_zero, decide_eq_true_eq,
      getElem?_cons_succ, Nat.testBit_succ, ← ih, used]
    clear split
    by_cases h : a % 2 = 1
    · rw [ite_eq_left h, mem_cons, eq_comm (a := x)]
      simp only [h, and_true]
    · rw [ite_eq_right h]; simp only [h, and_false, false_or]

def turns (W : List Word) (a : ℕ) (p : Word) (b : ℕ) : Bool :=
  let ts := (used a W).map (fun w => normal (pick w p))
  (used b W).all ts.contains

theorem turns_sound {a b : ℕ} {p : Word} (s : Stable Q) (h : Fits Q l W a)
    (ht : turns W a p b) : Fits Q (pick l p) W b := by
  intro i w hw hb
  have H := all_eq_true.mp ht w (mem_used.mpr ⟨i, hw, hb⟩)
  obtain ⟨x, hx, rfl⟩ := mem_map.mp (contains_iff_mem.mp H)
  obtain ⟨j, hj, hj'⟩ := mem_used.mp hx
  exact normal_sound s (s.reorder (h j x hj hj') p)

/-- Gluing law. The common edges are at the front of both lists. -/
def Join (A B C : Language E) (g x y : List E) : Prop :=
  ∀ (z u v : Word),
    A (g ++ x) (z ++ u) → B (g ++ y) (z ++ v) → g.length = z.length →
      C (x ++ y) (u ++ v)

end FiveRegular
