import Conjectures.Schrijver.Records
import Conjectures.Schrijver.Table
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace SchrijverEulerianOrientations.Five
open Finset
set_option maxRecDepth 8192
theorem mem {s n} (h : size s = n) : s ∈ all n := by
  obtain ⟨a,b,c,d,e⟩ := s
  change a+b+c+d+e=n at h
  simp only [all, List.mem_flatMap, List.mem_map, List.mem_range, Pins.mk.injEq]
  exact ⟨a,by omega,b,by omega,c,by omega,d,by omega,rfl,rfl,rfl,rfl,by omega⟩

def key (a b c d e : ℕ) := (((a*11+b)*11+c)*11+d)*11+e

def rot (a b c d e : ℕ) :=
  min (key a b c d e) (min (key b c d e a)
    (min (key c d e a b) (min (key d e a b c) (key e a b c d))))

def code (s : Pins) := min (rot s.a s.b s.c s.d s.e) (rot s.e s.d s.c s.b s.a)

def field (s : Pins) : Pins :=
  let f (a b c d e : ℕ) := 1974^a * 1597^(b+e) * 610^(c+d)
  ⟨f s.a s.b s.c s.d s.e, f s.b s.c s.d s.e s.a, f s.c s.d s.e s.a s.b,
   f s.d s.e s.a s.b s.c, f s.e s.a s.b s.c s.d⟩

def get (s : Pins) (i : F) :=
  match i.val with
  | 0 => s.a | 1 => s.b | 2 => s.c | 3 => s.d | _ => s.e

def mat (i j : F) : ℕ :=
  if i=j then 1974 else if (i.val+1)%5=j.val ∨ (j.val+1)%5=i.val then 1597 else 610

theorem add_size (s : Pins) (i : F) : size (add s i) = size s + 1 := by
  fin_cases i <;> simp [size,add] <;> omega

set_option maxHeartbeats 800000 in
theorem update (s : Pins) (i j : F) :
    get (field (add s i)) j = get (field s) j * mat i j := by
  fin_cases i <;> fin_cases j <;> norm_num [field,get,mat,add, Nat.add_right_comm _ 1,
    pow_succ] <;> ring

def price (d k : ℕ) (s : Pins) :=
  if k = 0 then size (field s) else
  if d = 8 then table8 (code s) else table10 (code s)

def powers (d a b : ℕ) (s : Pins) : Pins :=
  let f (i : F) := price d (b-1) (add s i) ^ a
  ⟨f 0, f 1, f 2, f 3, f 4⟩

def ok (d a b : ℕ) :=
  (all (d-a)).all fun s =>
    (all (d-b)).all fun t =>
      if a=d ∧ b<d then
        decide (100^d * dot (field s) (powers d a b t) ≤ price d a s * (99 * price d b t)^a)
      else
        decide (dot (field s) (powers d a b t) ≤ price d a s * price d b t ^ a)

end SchrijverEulerianOrientations.Five
