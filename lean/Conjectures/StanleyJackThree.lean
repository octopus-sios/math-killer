import Mathlib.Tactic.Ring

/-!
# Three groups of arbitrary heights: removing the Vandermonde

Use cyclic differences x = p₁-p₂, y = p₂-p₃, z = p₃-p₁ (so z is negative
in the application). The identity works even before specializing to a field.

Write b = α-1, hᵢ for the heights, uᵢ = b+hᵢ. For a pair i,j put
Pᵢⱼ = (xᵢⱼ+uᵢ)(xᵢⱼ-uⱼ), Aᵢⱼ = Pᵢⱼ+b hⱼ, Qᵢⱼ = Aᵢⱼ+b uᵢ.
Rather than expand the numerator, expand the *two factors at one vertex*
using
  (x+uᵢ)(x-hⱼ)(x-b) = x Aᵢⱼ + b hⱼ uᵢ.
Terms with one marked edge cancel in opposite pairs. What remains of
the denominator correction is controlled by one cubic-gap identity.
The final expression has six oriented terms and just one subtraction.
-/

namespace StanleyJackNearPieri.Three

variable {R : Type*} [CommRing R]

def crossPair (x u v : R) := (x+u)*(x-v)

/-- Row i in xyz D Tᵢ: x is the difference to j, -z to k, y the
difference between j and k. P is the cross pair for j,k. -/
def path (b h k l u v w x y z P : R) :=
  h*v*w*y*P *
    ((x+u)*(x-k)*(x-b)) * ((z-u)*(z+l)*(z+b))

def bulk (u v w P Q T : R) := u*v*w*P*Q*T

/-- Left side of the certificate: the cyclic Vandermonde times (3).
Here h,k,l are heights; x,y are successive differences of positions. -/
def cleared (b h k l x y : R) :=
  let u := b+h
  let v := b+k
  let w := b+l
  let z := -(x+y)
  let P := crossPair x u v
  let Q := crossPair y v w
  let T := crossPair z w u
  (b+h+k+l) * (path b h k l u v w x y z Q +
    path b k l h v w u y z x T + path b l h k w u v z x y P) -
    (h+k+l)*x*y*z*bulk u v w P Q T

def tilt (b k P : R) := P + b*k
def shiftPair (b k u P : R) := P + b*k + b*u

/-- Contribution with ordered first two groups of heights h,k. The
group of height l is the remaining one; (P,Q,T) = (Pᵢⱼ,Pⱼₖ,Pₖᵢ). -/
def ray (b h k l u v w P Q T : R) :=
  h*k*v*w * shiftPair b k u P * tilt b l T * Q

def cost (M u v w P Q T : R) :=
  P+Q+T+M*(u+v+w)

def core (b h k l u v w P Q T : R) :=
  ray b h k l u v w P Q T + ray b h l k u w v T Q P +
  ray b k l h v w u Q T P + ray b k h l v u w P T Q +
  ray b l h k w u v T P Q + ray b l k h w v u Q P T -
  b^2 * (h*k*l) * (u*v*w) * cost (b+h+k+l) u v w P Q T

private def plain (b h k l v w P Q T : R) :=
  h*v*w*Q*tilt b k P*tilt b l T

private def edge (b h k l u v w x z P T : R) :=
  b * (z*h*k*T - x*h*l*P + b*h*k*l*(z-x-u)) * (u*v*w)

private theorem localRow (b h k l u v w x y z : R)
    (hv : v = b+k) (hw : w = b+l) (P Q T : R)
    (hp : P = crossPair x u v) (ht : T = crossPair z w u) :
    path b h k l u v w x y z Q =
    x*y*z*plain b h k l v w P Q T + y*Q*edge b h k l u v w x z P T := by
  have hx : (x+u)*(x-k)*(x-b) = x*tilt b k P + b*k*u := by
    rw [hp, hv]; unfold crossPair tilt; ring
  have hz : (z-u)*(z+l)*(z+b) = z*tilt b l T - b*l*u := by
    rw [ht, hw]; unfold crossPair tilt; ring
  unfold path
  rw [hx, hz]
  unfold plain edge tilt
  ring

private theorem triangle (x y z u v w P Q T : R)
    (hz : z = -(x+y)) (hp : P = crossPair x u v)
    (hq : Q = crossPair y v w) (ht : T = crossPair z w u) :
    y*Q*(z-x-u) + z*T*(x-y-v) + x*P*(y-z-w) =
      -(x*y*z*(u+v+w)) := by
  rw [hp, hq, ht, hz]
  unfold crossPair
  ring

private theorem edgeSum (b h k l x y z u v w P Q T : R)
    (hc : y*Q*(z-x-u) + z*T*(x-y-v) + x*P*(y-z-w) =
      -(x*y*z*(u+v+w))) :
    y*Q*edge b h k l u v w x z P T +
    z*T*edge b k l h v w u y x Q P +
    x*P*edge b l h k w u v z y T Q =
      -(x*y*z*(b^2*(h*k*l)*(u*v*w)*(u+v+w))) := by
  calc
    _ = b^2*(h*k*l)*(u*v*w) *
        (y*Q*(z-x-u) + z*T*(x-y-v) + x*P*(y-z-w)) := by unfold edge; ring
    _ = _ := by rw [hc]; ring

private theorem splitRow (b h k l u v w P Q T : R) (hu : u = b+h) :
    (b+h+k+l)*plain b h k l v w P Q T - h*bulk u v w P Q T =
    ray b h k l u v w P Q T + ray b h l k u w v T Q P -
      b^2*(h*k*l)*(u*v*w)*Q := by
  rw [← hu]
  unfold plain bulk ray shiftPair tilt
  ring

set_option maxHeartbeats 800000 in
private theorem collectRows (b h k l x y z u v w P Q T A B C : R)
    (hu : u = b+h) (hv : v = b+k) (hw : w = b+l)
    (hs : A+B+C = x*y*z*(plain b h k l v w P Q T +
      plain b k l h w u Q T P + plain b l h k u v T P Q -
      b^2*(h*k*l)*(u*v*w)*(u+v+w))) :
    (b+h+k+l)*(A+B+C) - (h+k+l)*x*y*z*bulk u v w P Q T =
    x*y*z*core b h k l u v w P Q T := by
  rw [hs]
  calc
    _ = x*y*z*(
        ((b+h+k+l)*plain b h k l v w P Q T - h*bulk u v w P Q T) +
        ((b+k+l+h)*plain b k l h w u Q T P - k*bulk v w u Q T P) +
        ((b+l+h+k)*plain b l h k u v T P Q - l*bulk w u v T P Q) -
        (b+h+k+l)*(b^2*(h*k*l)*(u*v*w)*(u+v+w))) := by unfold bulk; ring
    _ = _ := by
      rw [splitRow _ _ _ _ _ _ _ _ _ _ hu, splitRow _ _ _ _ _ _ _ _ _ _ hv,
        splitRow _ _ _ _ _ _ _ _ _ _ hw]
      unfold core cost
      ring

/-- No denominator hypotheses, and no bound on any of the heights. -/
theorem clear_eq (b h k l x y : R) :
    let u := b+h
    let v := b+k
    let w := b+l
    let z := -(x+y)
    cleared b h k l x y = x*y*z*core b h k l u v w
        (crossPair x u v) (crossPair y v w) (crossPair z w u) := by
  let u := b+h
  let v := b+k
  let w := b+l
  let z := -(x+y)
  let P := crossPair x u v
  let Q := crossPair y v w
  let T := crossPair z w u
  apply collectRows b h k l x y z u v w P Q T
    (path b h k l u v w x y z Q) (path b k l h v w u y z x T)
    (path b l h k w u v z x y P) rfl rfl rfl
  have he := edgeSum b h k l x y z u v w P Q T
    (triangle x y z u v w P Q T rfl rfl rfl rfl)
  rw [localRow b h k l u v w x y z rfl rfl P Q T rfl rfl,
      localRow b k l h v w u y z x rfl rfl Q T P rfl rfl,
      localRow b l h k w u v z x y rfl rfl T P Q rfl rfl]
  calc
    _ = x*y*z*(plain b h k l v w P Q T + plain b k l h w u Q T P +
          plain b l h k u v T P Q) +
        (y*Q*edge b h k l u v w x z P T +
          z*T*edge b k l h v w u y x Q P +
          x*P*edge b l h k w u v z y T Q) := by ring
    _ = _ := by rw [he]; ring

end StanleyJackNearPieri.Three
