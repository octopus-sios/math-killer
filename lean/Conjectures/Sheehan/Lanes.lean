import Mathlib.Data.Nat.Bitwise

/-!
# Parallel arithmetic for checking profile transitions

A bit position (lane) indexes an independent case. In particular a
single product/sum circuit works for the whole Cartesian product of two
sets of representatives on fixed labelled degrees. The lane count is
arbitrary. There are no carries between positions.
-/

namespace Sheehan

structure Lanes where
  lo : ℕ
  mid : ℕ
  hi : ℕ

namespace Lanes

def val (x : Lanes) (i : ℕ) :=
  (x.lo.testBit i).toNat + 2 * (x.mid.testBit i).toNat + 4 * (x.hi.testBit i).toNat

def zero : Lanes := ⟨0,0,0⟩

def minus (x y : ℕ) : ℕ := x ^^^ (x &&& y)

def plus (x y : Lanes) : Lanes :=
  let c := x.lo &&& y.lo
  let m := x.mid ^^^ y.mid
  let t := (x.mid &&& y.mid) ||| (c &&& m)
  let u := x.hi ||| y.hi
  let h := u ||| t
  let b := m ^^^ c
  let sat := (u &&& t) ||| (x.hi &&& y.hi) ||| (h &&& b)
  ⟨minus (x.lo ^^^ y.lo) sat, b ||| sat, h⟩

def gate (x : Lanes) (y : ℕ) : Lanes :=
  ⟨x.lo &&& y,x.mid &&& y,x.hi &&& y⟩

def times (x y : Lanes) : Lanes :=
  let d := plus x x
  plus (gate x y.lo) (plus (gate d y.mid) (gate (plus d d) y.hi))

def positive (x : Lanes) := x.lo ||| x.mid ||| x.hi

def small (x : Lanes) := minus x.positive (x.mid &&& x.hi)

/-- Bits where x exceeds y, comparing raw values (including 7). -/
def worse (x y : Lanes) :=
  let lo := minus x.lo y.lo
  let mid := minus x.mid y.mid ||| minus lo (x.mid ^^^ y.mid)
  minus x.hi y.hi ||| minus mid (x.hi ^^^ y.hi)

@[simp] theorem zero_val (i : ℕ) : zero.val i = 0 := by simp [zero,val]

theorem minus_bit (x y i : ℕ) :
    (minus x y).testBit i = true ↔ x.testBit i = true ∧ y.testBit i = false := by
  simp only [minus,Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> decide

theorem gate_val (x : Lanes) (y i : ℕ) :
    (x.gate y).val i = if y.testBit i then x.val i else 0 := by
  cases h : y.testBit i <;> simp [gate,val,h]

theorem plus_val (x y : Lanes) (i : ℕ) :
    (x.plus y).val i = min 6 (x.val i + y.val i) := by
  simp only [plus,minus,val,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  generalize x.lo.testBit i = a; generalize x.mid.testBit i = b; generalize x.hi.testBit i = c
  generalize y.lo.testBit i = d; generalize y.mid.testBit i = e; generalize y.hi.testBit i = f
  revert a b c d e f
  decide +kernel

theorem times_val (x y : Lanes) (i : ℕ) :
    (x.times y).val i = min 6 (x.val i * y.val i) := by
  simp only [times,plus_val,gate_val]
  simp only [val]
  generalize x.lo.testBit i = a; generalize x.mid.testBit i = b; generalize x.hi.testBit i = c
  generalize y.lo.testBit i = d; generalize y.mid.testBit i = e; generalize y.hi.testBit i = f
  revert a b c d e f
  decide +kernel

theorem worse_bit (x y : Lanes) (i : ℕ) :
    (x.worse y).testBit i = true ↔ y.val i < x.val i := by
  simp only [worse,minus,val,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  generalize x.lo.testBit i = a; generalize x.mid.testBit i = b; generalize x.hi.testBit i = c
  generalize y.lo.testBit i = d; generalize y.mid.testBit i = e; generalize y.hi.testBit i = f
  revert a b c d e f
  decide +kernel

theorem positive_bit (x : Lanes) (i : ℕ) :
    x.positive.testBit i = true ↔ 0 < x.val i := by
  simp only [positive,val,Nat.testBit_or]
  generalize x.lo.testBit i = a; generalize x.mid.testBit i = b; generalize x.hi.testBit i = c
  revert a b c
  decide +kernel

theorem small_bit (x : Lanes) (i : ℕ) :
    x.small.testBit i = true ↔ 0 < x.val i ∧ x.val i < 6 := by
  simp only [small,minus,positive,val,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  generalize x.lo.testBit i = a; generalize x.mid.testBit i = b; generalize x.hi.testBit i = c
  revert a b c
  decide +kernel

def dot : List (Lanes × Lanes) → Lanes
  | [] => zero
  | (x,y) :: t => plus (times x y) (dot t)

theorem dot_val (ps : List (Lanes × Lanes)) (i : ℕ) :
    (dot ps).val i = min 6 (ps.map (fun p => p.1.val i * p.2.val i)).sum := by
  induction ps with
  | nil => simp [dot]
  | cons p t ih =>
    rw [dot,plus_val,times_val,ih,List.map_cons,List.sum_cons]
    omega

end Lanes
end Sheehan
