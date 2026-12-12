import Conjectures.StanleyJackColumn

/-! Two groups, looking from the central gap out towards the end. Besides the
sum Y of the scaled residues we keep two first moments X and Z. -/

namespace StanleyJackNearPieri.Exchange.Twin
open Three (Good natPoly interaction)
noncomputable section

structure Side (T : Type) where
  h : T
  v : T
  w : T
  l : T
  r : T
  d : T
  y : T
  x : T
  z : T
  k : T

def side {T : Type} [Mul T] [Add T] [OfNat T 1] (a i j f : T) : Side T :=
  let h := i+1
  let k := j+1
  let u := i+a
  let v := j+a
  let g := f+1
  let e := f+a
  let w := u+g+v
  let d := u*g*v*w
  let x := h*(g+k)*e*v
  let z := k*(g+h)*e*u
  ⟨h+k,v,w,u+g,g+v,d,(h+k)*u*g*v+x+z,x*w,z*w,h*k*e*(h+k+e)*(u+v)⟩

structure Pair where
  h : Q
  k : Q
  g : Q
  hu : Good (α-1+h)
  hv : Good (α-1+k)
  hg : Good g

namespace Pair
variable (A : Pair)

def u := α-1+A.h
def v := α-1+A.k
def w := A.u+A.g+A.v
def l := A.u+A.g
def r := A.g+A.v

def info : Side Q :=
  let e := A.g+(α-1)
  let x := A.h*(A.g+A.k)*e*A.v
  let z := A.k*(A.g+A.h)*e*A.u
  ⟨A.h+A.k,A.v,A.w,A.l,A.r,A.u*A.g*A.v*A.w,
    (A.h+A.k)*A.u*A.g*A.v+x+z,x*A.w,z*A.w,
    A.h*A.k*e*(A.h+A.k+e)*(A.u+A.v)⟩

theorem gl : Good A.l := A.hu.add A.hg
theorem gr : Good A.r := A.hg.add A.hv
theorem gw : Good A.w := A.gl.add A.hv

theorem nd : A.info.d ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero A.hu.ne A.hg.ne) A.hv.ne) A.gw.ne

/-- Left-end last-box weights (outer and inner). -/
def outer := A.h/A.u * interaction (α-1) A.k A.v (-A.l)
def inner := A.k/A.v * interaction (α-1) A.h A.u A.l

/-- Right-end last-box weights (outer and inner). -/
def far := A.h/A.u * interaction (α-1) A.k A.v A.r
def close := A.k/A.v * interaction (α-1) A.h A.u (-A.r)

private theorem moments (b h k g : Q)
    (hu : b+h ≠ 0) (hv : b+k ≠ 0) (hg : g ≠ 0)
    (hl : b+h+g ≠ 0) (hw : b+h+g+(b+k) ≠ 0) :
    let u := b+h
    let v := b+k
    let l := u+g
    let w := l+v
    let D := u*g*v*w
    let i := k/v * interaction b h u l
    let o := h/u * interaction b k v (-l)
    D*(o+i) = (h+k)*u*g*v+h*(g+k)*(g+b)*v+k*(g+h)*(g+b)*u ∧
    D*i*l = k*(g+h)*(g+b)*u*w := by
  let u := b+h
  let v := b+k
  let l := u+g
  let w := l+v
  have hn : -l ≠ 0 := neg_ne_zero.mpr hl
  have h₁ : l-u ≠ 0 := by unfold l; rwa [add_sub_cancel_left]
  have h₂ : -l-v ≠ 0 := by rw [show -l-v = -w by unfold w; ring]; exact neg_ne_zero.mpr hw
  change u ≠ 0 at hu
  change v ≠ 0 at hv
  change l ≠ 0 at hl
  change w ≠ 0 at hw
  have hi : u*g*v*w * (k/v * interaction b h u l) * l = k*(g+h)*(g+b)*u*w := by
    unfold interaction
    rw [show l-u = g by unfold l; ring]
    field_simp
    unfold l u; ring
  have ho : u*g*v*w * (h/u * interaction b k v (-l)) * l = h*g*v*(l+k)*(l+b) := by
    unfold interaction
    rw [show -l-v = -w by unfold w; ring,neg_mul_neg]
    field_simp
    ring
  refine ⟨?_,hi⟩
  apply mul_right_cancel₀ hl
  rw [mul_add (u*g*v*w),add_mul _ _ l,ho,hi]
  unfold w l u v
  ring

theorem left :
    A.info.d * (A.outer+A.inner) = A.info.y ∧
    A.info.d * A.inner * A.l = A.info.z :=
  moments (α-1) A.h A.k A.g A.hu.ne A.hv.ne A.hg.ne A.gl.ne A.gw.ne

theorem right :
    A.info.d * (A.close+A.far) = A.info.y ∧
    A.info.d * A.far * A.r = A.info.x := by
  have he : α-1+A.k+A.g = A.r := add_comm _ _
  have hw : α-1+A.k+A.g+(α-1+A.h) = A.w := by unfold w u v; ring
  have hh := moments (α-1) A.k A.h A.g A.hv.ne A.hu.ne A.hg.ne
    (by rw [he]; exact A.gr.ne) (by rw [hw]; exact A.gw.ne)
  dsimp only at hh
  rw [he] at hh
  replace hw : A.r+(α-1+A.h) = A.w := he ▸ hw
  rw [hw, show (α-1+A.k)*A.g*(α-1+A.h) = A.u*A.g*A.v by unfold u v; ring] at hh
  refine ⟨hh.1.trans ?_,hh.2⟩
  dsimp only [info,u,v]
  ring

theorem kernel : (α-1+A.info.h)*A.info.y - A.info.h*A.info.d = A.info.k := by
  dsimp only [info,w,u,v]
  ring

end Pair

end
end StanleyJackNearPieri.Exchange.Twin
