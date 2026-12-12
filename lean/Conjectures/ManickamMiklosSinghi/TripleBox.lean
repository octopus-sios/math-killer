import Conjectures.ManickamMiklosSinghi.TripleCurve

/-! Test on one parameter box. All four parameters are in units 1/192.
After taking products, knots are in units 1/36864. A certificate lists
a mean and variance multiplier, two discounts and signed hinge weights.
Only the sufficient inequalities are checked; the search is not trusted. -/
namespace ManickamMiklosSinghi.Triple
open Curve

structure Box where
  l : ℤ
  h : ℤ
  v : ℤ
  w : ℤ
  e : ℤ
  f : ℤ
  r : ℤ
  R : ℤ

structure Test where
  m : ℤ
  V : ℤ
  s : ℤ
  u : ℤ
  knots : List (ℤ × ℤ)

namespace Box
def trim (b : Box) : Box :=
  let f := min b.w b.f
  let v := max b.v b.e
  ⟨max b.l ((v-f)/3), b.h, v, min b.w (3*b.h+f), b.e, f, b.r, b.R⟩

def top (b : Box) := b.R*(b.h+b.w+b.f)
def mid (b : Box) := min (b.R*b.h) (b.R*(b.h+b.f)-(192-b.R)*b.v)
def low (b : Box) := min (384*b.h) (b.R*(b.h+b.w)-(192-b.R)*b.e)
def pair (b : Box) := b.R*b.h-(192-b.R)*(b.v+b.e)

def credit (b : Box) (a : Test) :=
  -(192+b.R)*(192+b.R)*10000 + (b.r*a.s+2*b.r*a.u)*1000

def payoff (b : Box) (a : Test) : Curve :=
  plus (drift (1000*a.m) (1000*a.V) (b.credit a)) <|
  plus (step b.top (4*(192-b.R)*1920000)) <|
  plus (step b.mid (368640000-192000*a.s)) <|
  plus (step b.low 368640000) <|
  plus (step b.pair (b.r*1920000)) <|
  plus (step (-192*b.l) (368640000-b.r*a.s*1000-576000*a.u)) <|
  plus (step (-192*(b.l+b.v)) (b.R*1920000)) <|
  plus (step (-192*(b.l+b.e)) (b.R*1920000))
       (step (-192*(b.l+b.v+b.e)) (b.R*b.R*10000))

def test (b : Box) (a : Test) : Bool :=
  let g := plus (b.payoff a) (costs (144*b.f) (64*b.f) a.knots)
  decide (64 ≤ b.r) && decide (b.R ≤ 96) && decide (0 ≤ a.s) && decide (a.s ≤ 1920) && decide (0 ≤ a.u) && check g.base g.events

end Box
end ManickamMiklosSinghi.Triple
