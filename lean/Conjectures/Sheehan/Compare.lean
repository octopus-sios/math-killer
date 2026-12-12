import Conjectures.Sheehan.Sheet

/-! # Witness-mask checker
For each proposed witness column, compute its domination mask once,
shared across all its positive coordinates. -/

namespace Sheehan.Sheet
open Cube Lanes

/-- Lanes in the requested region where the value is below k (0..7). -/
def short (m : ℕ) (u : Lanes) (k : ℕ) : ℕ :=
  if k == 0 then 0 else
  minus m <|
    if k == 1 then u.positive
    else if k == 2 then u.mid ||| u.hi
    else if k == 3 then (u.lo &&& u.mid) ||| u.hi
    else if k == 4 then u.hi
    else if k == 5 then (u.lo ||| u.mid) &&& u.hi
    else if k == 6 then u.mid &&& u.hi
    else u.lo &&& u.mid &&& u.hi

lemma short_bit (m : ℕ) (u v : Lanes) (i j : ℕ) (h : m.testBit i = true) :
    (short m u (v.val j)).testBit i = true ↔ u.val i < v.val j := by
  simp only [val]
  generalize v.lo.testBit j = a; generalize v.mid.testBit j = b; generalize v.hi.testBit j = c
  cases a <;> cases b <;> cases c <;>
    norm_num [short,minus,positive,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,h] <;>
    cases u.lo.testBit i <;> cases u.mid.testBit i <;> cases u.hi.testBit i <;> decide

def marked (l : List Cell) := anyBits (fun a => a.out.small) l

def permitted (l : List Cell) (m j : ℕ) :=
  minus m (anyBits (fun a => short m a.out (a.rep.val j)) l)

def clearMarks (l : List Cell) (ws : List (ℕ × ℕ)) :=
  anyBits (fun a => minus a.out.small
    (anyBits (fun w : ℕ × ℕ => if a.rep.positive.testBit w.1 then w.2 else 0) ws)) l

def missing (l : List Cell) (js : List ℕ) :=
  let m := marked l
  if m == 0 then 0 else clearMarks l (js.map fun j => (j, permitted l m j))

theorem permit_le {l : List Cell} {m i j : ℕ}
    (h : (permitted l m j).testBit i = true) (g : TestFn) :
    eval (rhs l) j g ≤ eval (lhs l) i g := by
  obtain ⟨hm,hb⟩ := (minus_bit ..).mp h
  have le : ∀ a ∈ l, a.rep.val j ≤ a.out.val i := by
    intro a ha
    by_contra! n
    have := (anyBits_bit (fun x : Cell => short m x.out (x.rep.val j)) l i).mpr
      ⟨a,ha,(short_bit m _ _ _ _ hm).mpr n⟩
    rw [hb] at this
    contradiction
  clear h hb
  induction l with
  | nil => simp [rhs,lhs]
  | cons a t ih =>
    simp only [rhs,lhs,List.map_cons,eval_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (le _ (List.mem_cons_self ..)))
      (ih (fun x hx => le x (List.mem_cons_of_mem _ hx)))

lemma witness {l : List Cell} {js : List ℕ} (ok : missing l js = 0) {i : ℕ}
    {a : Cell} (ha : a ∈ l) (sm : SmallValue (a.out.val i)) :
    ∃ j ∈ js, 0 < a.rep.val j ∧ (permitted l (marked l) j).testBit i = true := by
  have hs := (small_bit a.out i).mpr sm
  have hm : (marked l).testBit i = true := (anyBits_bit ..).mpr ⟨a,ha,hs⟩
  have nm : marked l ≠ 0 := by intro h; simp [h] at hm
  let ws := js.map fun j => (j,permitted l (marked l) j)
  have miss : clearMarks l ws = 0 := by simpa [missing,nm,ws] using ok
  have hit : (anyBits (fun w : ℕ × ℕ => if a.rep.positive.testBit w.1 then w.2 else 0) ws).testBit i = true := by
    by_contra n
    have h : (clearMarks l ws).testBit i = true := (anyBits_bit ..).mpr
      ⟨a,ha,(minus_bit ..).mpr ⟨hs,Bool.eq_false_iff.mpr n⟩⟩
    simp [miss] at h
  obtain ⟨w,hw,hb⟩ := (anyBits_bit ..).mp hit
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
  split at hb
  · rename_i h; exact ⟨j,hj,(positive_bit ..).mp h,hb⟩
  · simp at hb

/-- No ordering, uniqueness or completeness assumption on the common
basis is needed, nor an assumption that all columns are used. -/
theorem certified {p q : Batch} {js : List ℕ} {S : Profile X → Prop}
    (ok : missing (align p q) js = 0)
    (present : ∀ j ∈ js, S (eval q j)) (i : ℕ) : Covered S (eval p i) := by
  intro f h
  let l := align p q
  have eq (g) : min 6 (eval (lhs l) i g) = min 6 (eval p i g) := align_l ..
  have hd := eq f
  unfold SmallValue at h
  obtain ⟨b,hb,hp,hf⟩ := pick (p := lhs l) (i := i) (f := f) (by omega)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  have lt : SmallValue (a.out.val i) := by
    have lb := (Nat.le_mul_of_pos_right _ hf).trans (le_eval (p := lhs l)
      (a := ⟨a.key,a.out⟩) (List.mem_map.mpr ⟨a,ha,rfl⟩) i f)
    exact ⟨hp,lb.trans_lt (by omega)⟩
  obtain ⟨j,hj,hpos,hperm⟩ := witness ok ha lt
  refine ⟨_,present _ hj,stable _ _,atomic _ _,?_,?_⟩
  · rw [← align_r p q j]
    exact (Nat.mul_pos hpos hf).trans_le (le_eval (p := rhs l) (a := ⟨a.key,a.rep⟩)
      (List.mem_map.mpr ⟨a,ha,rfl⟩) j f)
  intro g
  rw [← align_r p q j]
  have e := eq g
  have le : eval (rhs l) j g ≤ eval (lhs l) i g := permit_le hperm g
  change min 6 (eval (rhs l) j g) ≤ _
  omega

end Sheehan.Sheet
