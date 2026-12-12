import Conjectures.RamseyMultiplicityTensor.Bent

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false


/-- Special differences in appendix bit order; 13 is the sentinel. -/
def idx (x : ℕ) : ℕ :=
  if x == 13 then 0 else if x == 14 then 1 else if x == 7 then 2 else
  if x == 11 then 3 else if x == 19 then 4 else if x == 35 then 5 else
  if x == 50 then 6 else if x == 49 then 7 else if x == 56 then 8 else
  if x == 52 then 9 else if x == 44 then 10 else if x == 28 then 11 else
  if x == 63 then 12 else 13

def special (x : ℕ) := idx x != 13
theorem redSpecial (x : X 6) (h : special x.v) : Q x = -1 := by
  have hc : ∀ i : Fin 64, special i.val → red i.val := by decide +kernel
  unfold Q sg; rw [ite_eq_left (hc ⟨x.v, x.lt⟩ h)]

def dot (i t : ℕ) : ℕ :=
  let v := i &&& t
  ((v ^^^ (v >>> 1) ^^^ (v >>> 2) ^^^ (v >>> 3) ^^^ (v >>> 4)) &&& 1)

def masks (five : Bool) (i : ℕ) : ℕ × ℕ × ℕ :=
  match five, i with
  | _, 0 => (1,2,0)
  | _, 1 => (4,8,0)
  | false, 2 => (7,10,1)
  | false, 3 => (5,11,2)
  | false, 4 => (9,0,0)
  | false, _ => (6,0,0)
  | true, 2 => (9,22,1)
  | true, 3 => (5,25,0)
  | true, 4 => (7,19,1)
  | true, _ => (11,0,1)

def hit (five bar : Bool) (i t : ℕ) : ℕ :=
  let u := masks five i
  if dot u.1 t + 2 * dot u.2.1 t == (if bar then u.2.2 else 0)
  then if u.2.1 == 0 then 1 else 2
  else 0

def row (five : Bool) (i t : ℕ) : ℕ :=
  if five && i == 3 then
    if [2,15,21,24].contains t then 120
    else if [0,7,10,13,16,23,26,29].contains t then 46 else 0
  else if five && i == 9 then
    if [0,13,23,26].contains t then 120
    else if [2,5,8,15,18,21,24,31].contains t then 46 else 0
  else if i == 12 then
    if five then
      if [0,1,2,7,8,12,15,16,17,18,21,24,26,28].contains t then 120
      else if [4,19].contains t then 54 else 0
    else
      let score := tot 6 (fun j => hit false true j t)
      if score ≥ 5 then 120 else if score == 2 then 29 else 0
  else 53 * hit five (i ≥ 6) (i%6) t

def wm (i : ℕ) : ℕ := match i%6 with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 8 | _ => 12

def both (t : ℕ) := (t &&& 3 != 0) && (t &&& 12 != 0)

def wrow {D : Type} [Zero D] [One D] (g d : D) (i t : ℕ) :=
  if i == 12 then if both t then d else 1
  else if dot (wm i) t == 0 then g else 0

end RamseyTensor
