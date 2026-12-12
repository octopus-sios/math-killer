import Conjectures.RamseyMultiplicityTensor.Rows

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

/-! Nonnegative circuits. The parameters of W will be evaluated by Kronecker
substitution; the V counts use the same circuits over the naturals. -/
variable {D : Type} [CommSemiring D]

abbrev Rows (D : Type) := ℕ → ℕ → D

def pad (r : Rows D) (x i : ℕ) := if special x then r (idx x) i else 0
def pos (a : ℕ) := !(red a)
def gate (p : Bool) (a : D) := if p then a else 0
def over (f : ℕ → D) := tot 64 fun x => gate (special x) (f x)
def mass (N : ℕ) (r : Rows D) (x : ℕ) := tot N (pad r x)
def pSum (N : ℕ) (r : Rows D) := over (mass N r)
def jSum (N : ℕ) (r : Rows D) :=
  over fun x => mass N r x * mass N r x
def plusSum (N : ℕ) (r : Rows D) (x : ℕ) :=
  over fun z => gate (pos (x ^^^ z)) (mass N r z)
def hSum (N : ℕ) (r : Rows D) :=
  over fun x => mass N r x * plusSum N r x
def lSum (N : ℕ) (r : Rows D) :=
  over fun x => over fun y => mass N r x * mass N r y * plusSum N r (x ^^^ y)

def pairSum (N : ℕ) (r : Rows D) (x z t : ℕ) :=
  gate (special (x ^^^ z)) (tot N fun i => pad r x i * pad r (x ^^^ z) (i ^^^ t))

def trSum (N : ℕ) (r : Rows D) (x y : ℕ) :=
  gate (special (x ^^^ y)) (tot N fun j => pad r y j * pairSum N r x y j)

def rSum (N : ℕ) (r : Rows D) := over fun x => over (trSum N r x)
def eSum (N : ℕ) (r : Rows D) :=
  over fun x => over fun y => trSum N r x y * plusSum N r (x ^^^ y)

def cv (N : ℕ) (r : Rows D) (z t : ℕ) :=
  over fun x => pairSum N r x z t

def cSum (N : ℕ) (r : Rows D) :=
  tot 64 fun z => gate (pos z) (tot N fun t => cv N r z t * cv N r z t)

/-- Only ordered base triples with all six edges special enter the final sum.
The extra support test u also short-circuits zero factors inside the cube. -/
def fCell (N : ℕ) (u : Rows Bool) (r : Rows D) (x y z : ℕ) :=
  tot N fun i => gate (u x i) (pad r x i *
    tot N fun j => gate (u y j && u (x ^^^ y) (i ^^^ j))
      (pad r y j * pad r (x ^^^ y) (i ^^^ j) *
        tot N fun k => pad r z k * pad r (x ^^^ z) (i ^^^ k) * pad r (y ^^^ z) (j ^^^ k)))

def fSum (N : ℕ) (u : Rows Bool) (r : Rows D) :=
  over fun x => over fun y => gate (special (x ^^^ y)) (
    over fun z => gate (special (x ^^^ z) && special (y ^^^ z)) (fCell N u r x y z))

def nz (r : Rows ℕ) (x i : ℕ) := pad r x i != 0

end RamseyTensor
