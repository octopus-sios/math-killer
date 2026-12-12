import Conjectures.Sheehan.Panel
namespace Sheehan.Sheet
open Cube Lanes

def testLt (m : ℕ) (u v : Lanes) (j : ℕ) : ℕ :=
  if v.hi.testBit j then
    if v.mid.testBit j then
      if v.lo.testBit j then minus m (u.lo &&& u.mid &&& u.hi) else minus m (u.mid &&& u.hi)
    else
      if v.lo.testBit j then minus m ((u.lo ||| u.mid) &&& u.hi) else minus m u.hi
  else
    if v.mid.testBit j then
      if v.lo.testBit j then minus m ((u.lo &&& u.mid) ||| u.hi) else minus m (u.mid ||| u.hi)
    else if v.lo.testBit j then minus m u.positive else 0

def allow (l : List Cell) (m j : ℕ) :=
  minus m (anyBits (fun a => testLt m a.out a.rep j) l)

def fail (l : List Cell) (js : List ℕ) :=
  let m := marked l
  if m == 0 then 0 else clearMarks l (js.map fun j => (j, allow l m j))

lemma testLt_eq (m : ℕ) (u v : Lanes) (j : ℕ) :
    testLt m u v j = short m u (v.val j) := by
  unfold testLt val
  cases v.hi.testBit j <;> cases v.mid.testBit j <;> cases v.lo.testBit j <;>
    norm_num [short]

theorem fail_eq (l : List Cell) (js : List ℕ) : fail l js = missing l js := by
  simp only [fail,missing,allow,permitted,testLt_eq]

end Sheehan.Sheet
