import Conjectures.StanleyJackNearPieri
import Mathlib.Tactic.FieldSimp

/-! Interpretation of the table before norm clearing. The four factors
in the Pieri sum are separated by the choice of the last box. -/

namespace StanleyJackNearPieri.Window

private def count (i : Bool) : ℤ := if i then 1 else 0

def weight (i j k l m n o p q r s t : Bool) : ℤ :=
  (count i + count j + count k + count l + count m + count n) -
  (count o + count p + count q + count r + count s + count t)

/-- Same 26 words and coefficients as in the polynomial identity. -/
theorem weight_zero : windowTable weight = 0 := by decide

variable {R : Type*} [Field R]

/-- The selected hooks, not their complements. -/
def fraction (a x y : R) (i j k l m n o p q r s t : Bool) : R :=
    ((if i then y-a else y-1) * (if j then x+y-a else x+y-1) *
    (if k then x-a else x-1) * (if l then 1 else a) *
    (if m then a+2 else 2*a+1) * (if n then 1 else a)) /
    ((if o then 1 else a) * (if p then y+1 else y+a) *
    (if q then 1 else a) * (if r then x+y+1 else x+y+a) *
    (if s then x+1 else x+a) * (if t then 1 else a))

def norm (a x y : R) :=
  a^3*((x+1)*(x+a))*((y+1)*(y+a))*((x+y+1)*(x+y+a))

private theorem both (b : Bool) (x y : R) :
    (if b then y else x)*(if b then x else y) = x*y := by
  cases b <;> simp [mul_comm]

private theorem clearWord (a x y : R) (hn : norm a x y ≠ 0)
    (i j k l m n o p q r s t : Bool) :
    diagram a x y i j k l m n o p q r s t =
      norm a x y * fraction a x y i j k l m n o p q r s t := by
  let d := (if o then (1:R) else a) * (if p then y+1 else y+a) *
    (if q then 1 else a) * (if r then x+y+1 else x+y+a) *
    (if s then x+1 else x+a) * (if t then 1 else a)
  let c := (if o then a else 1) * (if p then y+a else y+1) *
    (if q then a else 1) * (if r then x+y+a else x+y+1) *
    (if s then x+a else x+1) * (if t then a else 1)
  have hc : c*d = norm a x y := by
    calc
      _ = ((if o then a else 1)*(if o then 1 else a)) *
          ((if p then y+a else y+1)*(if p then y+1 else y+a)) *
          ((if q then a else 1)*(if q then 1 else a)) *
          ((if r then x+y+a else x+y+1)*(if r then x+y+1 else x+y+a)) *
          ((if s then x+a else x+1)*(if s then x+1 else x+a)) *
          ((if t then a else 1)*(if t then 1 else a)) := by unfold c d; ac_rfl
      _ = _ := by simp only [both]; unfold norm; ring
  have hd : d ≠ 0 := by
    intro he
    exact hn (by rw [← hc, he, mul_zero])
  rw [← hc]
  unfold fraction
  rw [← mul_div_assoc]
  apply (eq_div_iff hd).2
  unfold diagram c
  ac_rfl

private theorem scaleTable (a x y : R) (hn : norm a x y ≠ 0) :
    windowSum a x y = norm a x y * windowTable (fraction a x y) := by
  unfold windowSum windowTable
  simp only [clearWord a x y hn]
  ring

/-- Nonvanishing of the content difference and the two pairs of hooks. -/
structure Regular (a x : R) : Prop where
  diff : x ≠ 0
  oldL : x-a ≠ 0
  oldU : x-1 ≠ 0
  newL : x+1 ≠ 0
  newU : x+a ≠ 0

def layer (a x : R) := x*((x+1)*(x+a))

/-- The lower-hook ratio times b(final column stage)/b(initial
column stage), where b=L/U. In firstRow the arm changes before
the leg; in firstCol the leg changes before the arm. -/
def firstRow (a x : R) :=
  (x-a)/(x+1) * (((x+1)/(x+a))/(x/(x+a-1)))
def firstCol (a x : R) :=
  (x-a)/(x+1) * (((x-a+1)/x)/((x-a)/(x-1)))
def simultaneous (a x : R) := (x-a)/(x+1)

theorem clearPair (a x : R) (hx : Regular a x) (hu : x+a-1 ≠ 0) :
    layer a x * firstRow a x = late a x ∧
    layer a x * firstCol a x = early a x ∧
    layer a x * simultaneous a x = idle a x := by
  rcases hx with ⟨h₁,h₂,h₃,h₄,h₅⟩
  unfold layer firstRow firstCol simultaneous early late idle
  constructor
  · field_simp
  constructor
  · field_simp
  · field_simp

def paths (a x y : R) :=
  (a+2)*(firstCol a x*firstCol a (x+y)*simultaneous a y +
    firstRow a x*firstCol a y*simultaneous a (x+y) +
    firstRow a y*firstRow a (x+y)*simultaneous a x) -
  3*a*simultaneous a x*simultaneous a y*simultaneous a (x+y)

private theorem clearPaths (a x y : R) (hx : Regular a x) (hy : Regular a y)
    (hz : Regular a (x+y)) (ux : x+a-1 ≠ 0) (uy : y+a-1 ≠ 0) (uz : x+y+a-1 ≠ 0) :
    layer a x * layer a y * layer a (x+y) * paths a x y =
      (a+2)*(early a x*early a (x+y)*idle a y +
             late a x*early a y*idle a (x+y) + late a y*late a (x+y)*idle a x)
       - 3*a*idle a x*idle a y*idle a (x+y) := by
  obtain ⟨p,q,r⟩ := clearPair a x hx ux
  obtain ⟨s,t,u⟩ := clearPair a y hy uy
  obtain ⟨v,w,z⟩ := clearPair a _ hz uz
  rw [← p, ← q, ← r, ← s, ← t, ← u, ← v, ← w, ← z]
  unfold paths
  ring

/-- The four-term sum of products of individual Pieri factors agrees
with the literal fractions of the 26-word table. -/
theorem paths_eq (a x y : R) (ha : a ≠ 0) (hx : Regular a x) (hy : Regular a y)
    (hz : Regular a (x+y)) (ux : x+a-1 ≠ 0) (uy : y+a-1 ≠ 0) (uz : x+y+a-1 ≠ 0) :
    paths a x y = windowTable (fraction a x y) := by
  have hn : norm a x y ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha)
      (mul_ne_zero hx.newL hx.newU)) (mul_ne_zero hy.newL hy.newU))
        (mul_ne_zero hz.newL hz.newU)
  have h := micklerWindowIdentity a x y
  dsimp only at h
  rw [scaleTable a x y hn, ← clearPaths a x y hx hy hz ux uy uz] at h
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hx.diff hy.diff) hz.diff) hn)
  rw [mul_assoc (x*y*(x+y)) (norm a x y) (windowTable _), h]
  unfold norm layer
  ring

end StanleyJackNearPieri.Window
