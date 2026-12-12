import Conjectures.StanleyJackColumn

/-! The four singleton groups: clearing exactly one Vandermonde. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Three (natPoly Good)
namespace Four

def F (x : Q) := Three.interaction (α-1) 1 α x
def L (x : Q) := (x-1)*(x-(α-1))
def E (x : Q) := (x+1)*(x+(α-1))

def OK (x : Q) := Good (x-α) ∧ Good x ∧ Good (x+α)

theorem ok (i j : ℕ) : OK (1+lin i j+α) := by
  have ha : Good α := ⟨1,0,by simp [α,Three.alpha],by decide⟩
  have ht : Good (1+lin i j) :=
    ⟨i,j+1,by unfold lin α Three.alpha; push_cast; ring,by omega⟩
  exact ⟨by rw [add_sub_cancel_right]; exact ht, ht.add ha,(ht.add ha).add ha⟩

theorem clearL {x : Q} (h : OK x) : (x-α)*x*F x = L x := by
  unfold F L Three.interaction
  rw [mul_comm (x-α),mul_div_cancel₀ _ (mul_ne_zero h.2.1.ne h.1.ne)]

theorem clearE {x : Q} (h : OK x) : (x+α)*x*F (-x) = E x := by
  unfold F E Three.interaction
  rw [show -x-α = -(x+α) by ring,neg_mul_neg,mul_comm (x+α),
    mul_div_cancel₀ _ (mul_ne_zero h.2.1.ne h.2.2.ne)]
  ring

def raw (x y z u v w : Q) :=
  let d1 := (x-α)*(u-α)*(w-α)
  let d2 := (x+α)*(y-α)*(v-α)
  let d3 := (y+α)*(z-α)*(u+α)
  let d4 := (z+α)*(v+α)*(w+α)
  let t1 := F x*F u*F w
  let t2 := F (-x)*F y*F v
  let t3 := F (-y)*F z*F (-u)
  let t4 := F (-z)*F (-v)*F (-w)
  α^4*(d1*d2*d3*d4) * ((α+3)*(1/α*t1+(1/α*t2+(1/α*t3+1/α*t4)))-4)

def cleared (x y z u v w : Q) : Q × Q × Q :=
  let d1 := (x-α)*(u-α)*(w-α)
  let d2 := (x+α)*(y-α)*(v-α)
  let d3 := (y+α)*(z-α)*(u+α)
  let d4 := (z+α)*(v+α)*(w+α)
  let n1 := L x*L u*L w
  let n2 := E x*L y*L v
  let n3 := E y*L z*E u
  let n4 := E z*E v*E w
  let V := x*y*z*u*v*w
  ((α+3)*(n1*d2*d3*d4*y*z*v +
    n2*d1*d3*d4*z*u*w +
    n3*d1*d2*d4*x*v*w +
    n4*d1*d2*d3*x*y*u),
   4*α*d1*d2*d3*d4*V,V)

set_option maxHeartbeats 800000 in
private theorem collect (d1 d2 d3 d4 n1 n2 n3 n4 t1 t2 t3 t4 x y z u v w : Q)
    (h1 : d1*(x*u*w)*t1=n1)
    (h2 : d2*(x*y*v)*t2=n2)
    (h3 : d3*(y*z*u)*t3=n3)
    (h4 : d4*(z*v*w)*t4=n4) :
    let V := x*y*z*u*v*w
    V * (α^4*(d1*d2*d3*d4) * ((α+3)*(1/α*t1+(1/α*t2+(1/α*t3+1/α*t4)))-4)) =
      α^3 * ((α+3)*(n1*d2*d3*d4*y*z*v +
    n2*d1*d3*d4*z*u*w +
    n3*d1*d2*d4*x*v*w +
    n4*d1*d2*d3*x*y*u) - 4*α*d1*d2*d3*d4*V) := by
  dsimp only
  rw [← h1,← h2,← h3,← h4]
  have ha := alpha_generic.nonzero
  field_simp
  ring

private theorem combine (a b c d e f g h i j k l : Q)
    (hx : a*d*g=j) (hy : b*e*h=k) (hz : c*f*i=l) :
    (a*b*c)*(d*e*f)*(g*h*i) = j*k*l := by
  rw [← hx,← hy,← hz]
  ring

theorem clear {x y z u v w : Q}
    (hx : OK x) (hy : OK y) (hz : OK z) (hu : OK u) (hv : OK v) (hw : OK w) :
    (cleared x y z u v w).2.2 * raw x y z u v w =
      α^3 * ((cleared x y z u v w).1 - (cleared x y z u v w).2.1) := by
  unfold raw cleared
  dsimp only
  refine collect _ _ _ _ _ _ _ _ _ _ _ _ x y z u v w ?_ ?_ ?_ ?_
  · exact combine _ _ _ _ _ _ _ _ _ _ _ _ (clearL hx) (clearL hu) (clearL hw)
  · exact combine _ _ _ _ _ _ _ _ _ _ _ _ (clearE hx) (clearL hy) (clearL hv)
  · exact combine _ _ _ _ _ _ _ _ _ _ _ _ (clearE hy) (clearL hz) (clearE hu)
  · exact combine _ _ _ _ _ _ _ _ _ _ _ _ (clearE hz) (clearE hv) (clearE hw)

end Four

end
end StanleyJackNearPieri.Exchange
