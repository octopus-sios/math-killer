import Conjectures.Sheehan.Action
import Conjectures.Sheehan.Stack

/-! # Permutations of bit-encoded signatures

The permutation action on colouring masks is a network of swaps of
axes of the Boolean cube, not a renaming of individual set bits.
-/

namespace Sheehan.Sheet
open Cube Equiv

def axis (i j : X) (w : ℕ) :=
  let a := low i
  let b := low j
  let shift := stride j - stride i
  Lanes.minus w (a ^^^ b) ||| ((w >>> shift) &&& Lanes.minus b a) |||
    ((w <<< shift) &&& Lanes.minus a b)

private lemma bit_minus (x y k : ℕ) :
    (Lanes.minus x y).testBit k = (x.testBit k && !y.testBit k) := by
  apply Bool.eq_iff_iff.mpr
  rw [Lanes.minus_bit]; simp

lemma axis_bit {i j : X} (h : i < j) (w : ℕ) (c : Colour) :
    bit (axis i j w) c ↔ bit w (c ∘ swap i j) := by
  have st : stride i ≤ stride j := Nat.pow_le_pow_right (by decide)
    (show i.val ≤ j.val from h.le)
  have he : i ≠ j := h.ne
  have fs : Cube.flip j (Cube.flip i c) i = !c i := by simp [Cube.flip,he]
  have fj : Cube.flip i c j = c j := by simp [Cube.flip,he.symm]
  have eq (z : c i = c j) : c ∘ swap i j = c := by
    funext x
    by_cases xi : x = i
    · simp [xi,z]
    by_cases xj : x = j
    · simp [xj,z]
    simp [swap_apply_of_ne_of_ne xi xj]
  have ne (z : c i ≠ c j) : c ∘ swap i j = Cube.flip j (Cube.flip i c) := by
    have e : (!c i) = c j := by cases hi : c i <;> cases hj : c j <;> simp_all
    funext x
    by_cases xi : x = i
    · simpa [xi] using (fs.trans e).symm
    by_cases xj : x = j
    · simp [xj,Cube.flip,he.symm,← e]
    simp [Cube.flip,xi,xj,swap_apply_of_ne_of_ne xi xj]
  unfold bit axis
  simp only [Nat.testBit_or,Nat.testBit_and,bit_minus,Nat.testBit_xor,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight,(code c i).1,(code c j).1]
  cases hi : c i <;> cases hj : c j
  · rw [eq (by rw [hi,hj])]; simp
  · have a := (code c i).2.2 hi
    have b := (code (Cube.flip i c) j).2.1 (fj.trans hj)
    have idx : index c - (stride j - stride i) = index (Cube.flip j (Cube.flip i c)) := by omega
    rw [ne (by simp [hi,hj])]
    simp [idx,show index c ≥ stride j - stride i by omega]
  · have a := (code c i).2.1 hi
    have b := (code (Cube.flip i c) j).2.2 (fj.trans hj)
    have idx : stride j - stride i + index c = index (Cube.flip j (Cube.flip i c)) := by omega
    rw [ne (by simp [hi,hj])]
    simp [idx]
  · rw [eq (by rw [hi,hj])]; simp

def transpose (i j : X) (w : ℕ) :=
  if i < j then axis i j w else if j < i then axis j i w else w

lemma transpose_bit (i j : X) (w : ℕ) (c : Colour) :
    bit (transpose i j w) c ↔ bit w (c ∘ swap i j) := by
  unfold transpose
  split
  · exact axis_bit (by assumption) _ _
  split
  · rw [swap_comm]; exact axis_bit (by assumption) _ _
  · have : i = j := le_antisymm (le_of_not_gt (by assumption)) (le_of_not_gt (by assumption))
    subst i; simp

abbrev Moves := List (X × X)

def rotation : Moves → Rot
  | [] => 1
  | (x,y) :: ps => swap x y * rotation ps

def actWord : Moves → ℕ → ℕ
  | [],w => w
  | (x,y) :: ps,w => transpose x y (actWord ps w)

lemma act_bit (ps : Moves) (w : ℕ) (c : Colour) :
    bit (actWord ps w) c ↔ bit w (c ∘ rotation ps) := by
  induction ps generalizing c with
  | nil => rfl
  | cons h ps ih =>
    cases h
    rw [actWord,transpose_bit,ih]
    rfl

def permute (ps : Moves) (a : Entry) : Entry :=
  ⟨move (rotation ps) a.d,fun r b => actWord ps (a.flags r b)⟩

lemma permute_sig (ps : Moves) (a : Entry) :
    (permute ps a).sig = send (rotation ps) a.sig := by
  unfold Entry.sig send
  congr 1
  funext c r b
  exact propext (act_bit ..)

def turn (ps : Moves) (p : Batch) : Batch :=
  p.map fun r => ⟨permute ps r.key,r.qty⟩

theorem turn_eval (ps : Moves) (p : Batch) (i : ℕ) :
    eval (turn ps p) i = push (rotation ps) (eval p i) := by
  funext g
  simp [eval,turn,push,List.map_map,Function.comp_def,permute_sig]

def stack (p : Panel) : List Moves → Panel
  | [] => ⟨0,[]⟩
  | ps :: rest => (Panel.mk p.width (turn ps p.rows)).catPanels (stack p rest)

theorem in_stack {p : Panel} {ss : List Moves} {q : Prof} :
    In (stack p ss) q ↔ ∃ ps ∈ ss, ∃ a, In p a ∧ push (rotation ps) a = q := by
  induction ss with
  | nil => simp [stack,In]
  | cons ps ss ih =>
    rw [stack,in_cat,ih]
    constructor
    · rintro (⟨i,hi,rfl⟩|⟨t,mt,rest⟩)
      · exact ⟨ps,by simp,p.atCol i,⟨i,hi,rfl⟩,(turn_eval ..).symm⟩
      · exact ⟨t,List.mem_cons_of_mem _ mt,rest⟩
    · rintro ⟨t,mt,a,ha,rfl⟩
      rcases List.mem_cons.mp mt with rfl|mt
      · obtain ⟨i,hi,rfl⟩ := ha
        exact .inl ⟨i,hi,turn_eval ..⟩
      · exact .inr ⟨t,mt,a,ha,rfl⟩

end Sheehan.Sheet
