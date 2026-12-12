import Conjectures.StanleyJackRays

/-! Joining the pairs without a Vandermonde. The two mixed terms remaining
after partial fractions are transforms of two-point distributions. -/

namespace StanleyJackNearPieri.Exchange.Twin
open Three (Good natPoly interaction)
noncomputable section

def mix (u v a b c r s t : Q) :=
  u*(a/c+b/s)+v*(a/r+b/t)

private theorem moments (D E u v a b c r s t l m Y X Z W : Q)
    (hc : c ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (h₁ : r = c+l) (h₂ : s = c+m) (h₃ : t = c+l+m)
    (hy : D*(u+v)=Y) (hz : E*(a+b)=Z) (hx : D*v*l=X) (hw : E*b*m=W) :
    D*E*(c*r*s*t)*mix u v a b c r s t =
      t*(r*Y-X)*(s*Z-W)+c*X*W := by
  rw [← hy,← hz,← hx,← hw]
  unfold mix
  field_simp
  rw [h₁,h₂,h₃]
  ring

def crossIn (A B : Side Q) (c : Q) :=
  c*(c+A.r)*(c+B.r)*(c+A.r+B.r)

def crossOut (A B : Side Q) (c : Q) :=
  (c+A.w+B.w)*(c+A.v+B.w)*(c+A.w+B.v)*(c+A.v+B.v)

def low (A B : Side Q) (c : Q) :=
  (c+A.r+B.r)*((c+A.r)*A.y-A.x)*((c+B.r)*B.y-B.x)+c*A.x*B.x

def high (A B : Side Q) (c : Q) :=
  (c+A.v+B.v)*((c+A.v+B.w)*A.y+A.z)*((c+A.w+B.v)*B.y+B.z)+(c+A.w+B.w)*A.z*B.z

def meet {T : Type} [Mul T] [Add T] [Sub T] [OfNat T 1] (a c : T)
    (A B : Side T) : T :=
  let t := c+A.r+B.r
  let r := c+A.r
  let s := c+B.r
  let z := c+A.v+B.v
  let x := c+A.v+B.w
  let y := c+A.w+B.v
  let p := c+A.w+B.w
  let i := c*r*s*t
  let o := p*x*y*z
  let ci := t*(r*A.y-A.x)*(s*B.y-B.x) + c*A.x*B.x
  let co := z*(x*A.y+A.z)*(y*B.y+B.z) + p*A.z*B.z
  let beta := A.k*B.d+A.d*B.k+A.h*A.d*B.y+B.h*B.d*A.y
  let delta := (a+(A.h+B.h-1))*(ci*o-co*i)
  beta*i*o+(a-1)*delta

variable (A B : Pair) {c : Q}

def pathSum (c : Q) :=
  A.outer*B.ray (c+A.w) + A.inner*B.ray (c+A.v) +
  B.close*A.ray c + B.far*A.ray (c+B.r)

def inMix (c : Q) :=
  mix A.close A.far B.close B.far c (c+A.r) (c+B.r) (c+A.r+B.r)
def outMix (c : Q) :=
  mix A.outer A.inner B.outer B.inner (c+A.w+B.w) (c+A.v+B.w) (c+A.w+B.v) (c+A.v+B.v)

theorem path_eq (hc : Good c) :
    pathSum A B c =
    (A.outer+A.inner)+(B.close+B.far)+(α-1)*(inMix A B c-outMix A B c) := by
  rw [pathSum,B.ray_eq (hc.add A.gw),B.ray_eq (t:=c+A.v) (hc.add A.hv),A.ray_eq hc,
    A.ray_eq (hc.add B.gr)]
  unfold inMix outMix mix
  rw [show c+B.r+A.w=c+A.w+B.r by ring, show c+B.r+A.v=c+A.v+B.r by ring,
    show c+B.r+A.r=c+A.r+B.r by ring]
  ring

theorem in_eq (hc : Good c) :
    A.info.d*B.info.d*crossIn A.info B.info c*inMix A B c = low A.info B.info c := by
  exact moments A.info.d B.info.d A.close A.far B.close B.far
    c (c+A.r) (c+B.r) (c+A.r+B.r) A.r B.r _ _ _ _
    hc.ne (hc.add A.gr).ne (hc.add B.gr).ne ((hc.add A.gr).add B.gr).ne
    rfl rfl rfl A.right.1 B.right.1 A.right.2 B.right.2

theorem out_eq (hc : Good c) :
    A.info.d*B.info.d*crossOut A.info B.info c*outMix A B c = high A.info B.info c := by
  have neg (T : Pair) : T.info.d*T.inner*(-T.l) = -T.info.z := by
    rw [mul_neg,T.left.2]
  have hh := moments A.info.d B.info.d A.outer A.inner B.outer B.inner
    (c+A.w+B.w) (c+A.v+B.w) (c+A.w+B.v) (c+A.v+B.v) (-A.l) (-B.l)
    _ _ _ _ ((hc.add A.gw).add B.gw).ne ((hc.add A.hv).add B.gw).ne
    ((hc.add A.gw).add B.hv).ne ((hc.add A.hv).add B.hv).ne
    (by unfold Pair.w Pair.l; ring) (by unfold Pair.w Pair.l; ring)
    (by unfold Pair.w Pair.l; ring) A.left.1 B.left.1 (neg A) (neg B)
  rw [sub_neg_eq_add,sub_neg_eq_add,mul_neg (c+A.w+B.w),neg_mul_neg] at hh
  exact hh

private theorem scale (a h k D E i o y z u v l r f g : Q)
    (h₁ : D*E*i*u=l) (h₂ : D*E*o*v=r)
    (h₃ : (a-1+h)*(D*y)-h*D=f) (h₄ : (a-1+k)*(E*z)-k*E=g) :
    D*E*i*o * ((a-1+(h+k))*(y+z+(a-1)*(u-v))-(h+k)) =
    (f*E+D*g+h*D*(E*z)+k*E*(D*y))*i*o + (a-1)*((a+(h+k-1))*(l*o-r*i)) := by
  rw [← h₁,← h₂,← h₃,← h₄]
  ring

theorem join (hc : Good c) :
    A.info.d*B.info.d*crossIn A.info B.info c*crossOut A.info B.info c *
    ((α-1+(A.info.h+B.info.h))*pathSum A B c-(A.info.h+B.info.h)) =
    meet α c A.info B.info := by
  rw [path_eq A B hc]
  have he := scale α A.info.h B.info.h A.info.d B.info.d
    (crossIn A.info B.info c) (crossOut A.info B.info c)
    (A.outer+A.inner) (B.close+B.far) _ _ _ _ A.info.k B.info.k (in_eq A B hc) (out_eq A B hc)
    (by rw [A.left.1]; exact A.kernel) (by rw [B.right.1]; exact B.kernel)
  rw [A.left.1,B.right.1] at he
  exact he

end
end StanleyJackNearPieri.Exchange.Twin
