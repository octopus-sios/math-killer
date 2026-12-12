import Conjectures.StanleyJackJoin

/-! Split in the central excess gap. Each cross denominator is quartic;
each cross moment is cubic. Work with the ordinary coefficients, so none
of the other seven variables need to be specialized. -/

namespace StanleyJackNearPieri.Exchange.Twin
noncomputable section

structure Block (T : Type) where
  d0 : T
  d1 : T
  d2 : T
  d3 : T
  d4 : T

structure Slabs (T : Type) where
  d0 : T
  d1 : T
  d2 : T
  d3 : T
  d4 : T
  d5 : T
  d6 : T
  d7 : T
  d8 : T

namespace Block
variable {T : Type} [Mul T] [Add T] [Sub T] [OfNat T 1]

def quartic (x y z t : T) : Block T :=
  let a := x+y
  let b := z+t
  let c := x*y
  let d := z*t
  ⟨c*d,c*b+d*a,c+d+a*b,a+b,1⟩

def cubic (t r a s b e f : T) : Block T :=
  let u := r*s
  let v := r*b+s*a
  let w := a*b
  ⟨t*u+e*f,u+t*v+f,v+t*w,w,1-1⟩

def scale (a : T) (u : Block T) : Block T :=
  ⟨a*u.d0,a*u.d1,a*u.d2,a*u.d3,a*u.d4⟩

def plus (u v : Block T) : Block T :=
  ⟨u.d0+v.d0,u.d1+v.d1,u.d2+v.d2,u.d3+v.d3,u.d4+v.d4⟩

def prod (u v : Block T) : Slabs T :=
  ⟨u.d0*v.d0,
   u.d0*v.d1 + u.d1*v.d0,
   u.d0*v.d2 + u.d1*v.d1 + u.d2*v.d0,
   u.d0*v.d3 + u.d1*v.d2 + u.d2*v.d1 + u.d3*v.d0,
   u.d0*v.d4 + u.d1*v.d3 + u.d2*v.d2 + u.d3*v.d1 + u.d4*v.d0,
   u.d1*v.d4 + u.d2*v.d3 + u.d3*v.d2 + u.d4*v.d1,
   u.d2*v.d4 + u.d3*v.d3 + u.d4*v.d2,
   u.d3*v.d4 + u.d4*v.d3,
   u.d4*v.d4⟩

def diff (u v : Slabs T) : Slabs T :=
  ⟨u.d0-v.d0,
   u.d1-v.d1,
   u.d2-v.d2,
   u.d3-v.d3,
   u.d4-v.d4,
   u.d5-v.d5,
   u.d6-v.d6,
   u.d7-v.d7,
   u.d8-v.d8⟩

def eval (X : Q) (u : Block Q) : Q :=
  u.d0 + u.d1*X^1 + u.d2*X^2 + u.d3*X^3 + u.d4*X^4

def sum (X : Q) (u : Slabs Q) : Q :=
  u.d0 + u.d1*X^1 + u.d2*X^2 + u.d3*X^3 + u.d4*X^4 + u.d5*X^5 + u.d6*X^6 + u.d7*X^7 + u.d8*X^8

theorem eval_quartic (X x y z t : Q) :
    eval X (quartic x y z t) = (X+x)*(X+y)*(X+z)*(X+t) := by
  dsimp only [eval,quartic]; ring

theorem eval_cubic (X t r a s b e f : Q) :
    eval X (cubic t r a s b e f) =
      (X+t)*(X*a+r)*(X*b+s)+(X+e)*f := by
  dsimp only [eval,cubic]; ring

theorem eval_scale (X a : Q) (u : Block Q) : eval X (scale a u) = a*eval X u := by
  dsimp only [eval,scale]; ring

theorem eval_plus (X : Q) (u v : Block Q) : eval X (plus u v) = eval X u + eval X v := by
  dsimp only [eval,plus]; ring

theorem sum_prod (X : Q) (u v : Block Q) : sum X (prod u v) = eval X u * eval X v := by
  dsimp only [sum,eval,prod]; ring

theorem sum_diff (X : Q) (u v : Slabs Q) : sum X (diff u v) = sum X u - sum X v := by
  dsimp only [sum,diff]; ring

def sections (a : T) (A B : Side T) : Slabs T :=
  let c : T := 1
  let t := c+A.r+B.r
  let r := c+A.r
  let s := c+B.r
  let z := c+A.v+B.v
  let x := c+A.v+B.w
  let y := c+A.w+B.v
  let p := c+A.w+B.w
  let i := quartic c r s t
  let o := quartic p x y z
  let ci := cubic t (r*A.y-A.x) A.y (s*B.y-B.x) B.y c (A.x*B.x)
  let co := cubic z (x*A.y+A.z) A.y (y*B.y+B.z) B.y p (A.z*B.z)
  let beta := A.k*B.d+A.d*B.k+A.h*A.d*B.y+B.h*B.d*A.y
  let w := (a-1)*(a+(A.h+B.h-1))
  diff (prod (plus (scale beta i) (scale w ci)) o) (prod (scale w co) i)

set_option maxHeartbeats 1500000 in
theorem reconstruct (a X : Q) (A B : Side Q) :
    sum X (sections a A B) = meet a (X+1) A B := by
  dsimp only [sections,meet]
  rw [sum_diff,sum_prod,sum_prod,eval_plus,eval_scale,eval_scale,eval_scale,
    eval_cubic,eval_cubic,eval_quartic,eval_quartic]
  have hm (r s t : Q) : X*s+(r*s-t) = (X+r)*s-t := by ring
  have hp (r s t : Q) : X*s+(r*s+t) = (X+r)*s+t := by ring
  rw [hm,hm,hp,hp]
  simp only [← add_assoc]
  rw [← mul_assoc _ A.x B.x, ← mul_assoc _ A.z B.z]
  have aux (b i o u v p q : Q) :
      (b*i+p*q*u)*o-p*q*v*i = b*i*o+p*(q*(u*o-v*i)) := by ring
  exact aux _ _ _ _ _ _ _

end Block

end
end StanleyJackNearPieri.Exchange.Twin
