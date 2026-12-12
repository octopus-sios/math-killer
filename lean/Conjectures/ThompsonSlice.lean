import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.Perm.Basic

/-! A bit-sliced circuit. Each lane is a binary matrix. Powers and the eight
quartic tests use bitwise arithmetic. Stack all permutations in contiguous
blocks, then unpack their success bits and count using seven bit planes. -/

namespace ThompsonCyclicMatrix.Slice
open Equiv

abbrev I := Fin 5
abbrev T := I → I → ℕ
abbrev V := I → ℕ

def mask (n : ℕ) := 2^n - 1

def pack (k n i j : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | m+1 =>
    let a := pack k m i j
    match k with
    | 0 => 0
    | l+1 =>
      let b := if j = 0 then (if m.testBit i then mask (m.choose l) else 0)
               else pack l m i (j-1)
      a ||| (b <<< (m.choose (l+1)))

def data (o n : ℕ) (i j : I) := (pack 5 32 i.val j.val >>> o) &&& mask n

def perms : List (Perm I) :=
  (List.finRange 5).flatMap fun a =>
  (List.finRange 4).flatMap fun b =>
  (List.finRange 3).flatMap fun c =>
  (List.finRange 2).map fun d =>
    swap 4 a * swap 3 b.castSucc * swap 2 c.castSucc.castSucc *
    swap 1 d.castSucc.castSucc.castSucc

def mm (A B : T) (i j : I) :=
  (A i 0 &&& B 0 j) ^^^ (A i 1 &&& B 1 j) ^^^ (A i 2 &&& B 2 j) ^^^
  (A i 3 &&& B 3 j) ^^^ (A i 4 &&& B 4 j)

def any5 (f : V) := f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4

def sumM (A B : T) (i j : I) := A i j ^^^ B i j

def nz (A : T) := any5 fun i => any5 (A i)

def pass (n : ℕ) (B : T) :=
  let B₂ := mm B B
  let B₃ := mm B B₂
  let C := sumM (mm B B₃) (fun i j => if i = j then mask n else 0)
  let a := sumM C B
  let b := sumM C B₂
  let c := sumM C B₃
  nz C &&& nz a &&& nz b &&& nz c &&& nz (sumM a B₂) &&& nz (sumM b B₃) &&&
    nz (sumM c B) &&& nz (sumM (sumM a B₂) B₃)

def singular (n : ℕ) (A : T) :=
  ((List.range 31).map fun r =>
    mask n ^^^ any5 (fun i =>
      let f := fun j : I => if (r+1).testBit j.val then A i j else 0
      f 0 ^^^ f 1 ^^^ f 2 ^^^ f 3 ^^^ f 4)).foldr Nat.lor 0

def carry (x : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => f k &&& carry x f k

def inc (x : ℕ) (f : ℕ → ℕ) (k : ℕ) := f k ^^^ carry x f k

def at5 (x : V) (j : I) := if j = 0 then x 0 else if j = 1 then x 1 else
  if j = 2 then x 2 else if j = 3 then x 3 else x 4

def stack (n : ℕ) (A : T) (ps : List (Perm I)) (i j : I) :=
  ps.foldr (fun p t => (at5 (A i) (p j) &&& mask n) ||| (t <<< n)) 0

def unpack (n k w : ℕ) := (List.range k).map (fun i => (w >>> (i*n)) &&& mask n)

def hits (n : ℕ) (A : T) :=
  unpack n perms.length (pass (perms.length * n) (stack n A perms))

def score (n : ℕ) (A : T) := (hits n A).foldr inc (fun _ => 0)

def bound (o n : ℕ) :=
  let A := data o n
  let w := score n A
  (w 6 ||| w 5 ||| (w 4 &&& w 3) ||| singular n A) &&& mask n


def value (t : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => value t f k + ((f k).testBit t).toNat * 2^k

def eye : T := fun i j => if i = j then 1 else 0

def key (p : Perm I) := (p 0).val + 5*((p 1).val + 5*((p 2).val + 5*((p 3).val + 5*(p 4).val)))

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem distinct : perms.Nodup := by
  apply List.Nodup.of_map key
  decide +kernel

theorem size : perms.length = 120 := by decide +kernel
theorem identityScore : value 0 (score 1 eye) 7 = 24 := by decide +kernel

end ThompsonCyclicMatrix.Slice
