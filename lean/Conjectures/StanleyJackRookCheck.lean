import Conjectures.StanleyJackCircuit

/-! Uniform check with independent excess spacings; no coefficients are supplied. -/

namespace StanleyJackNearPieri.Packed
open Multiset
open scoped Classical
noncomputable section

def spec {T : Type*} [Add T] [Mul T] [OfNat T 1] [OfNat T 2] [OfNat T 3] [OfNat T 4]
    (a r s t : T) : T × T × T :=
  let pair := fun (g : T) =>
    let x := 1+g+a
    (x, 1+g, x+a, (x+1)*(g+2*a), (g+a)*(g+2))
  let p := pair r
  let q := pair s
  let u := pair t
  let v := pair (1+r+s+a)
  let w := pair (1+s+t+a)
  let z := pair (2+r+s+t+2*a)
  let d1 := p.2.1*v.2.1*z.2.1
  let d2 := p.2.2.1*q.2.1*w.2.1
  let d3 := q.2.2.1*u.2.1*v.2.2.1
  let d4 := u.2.2.1*w.2.2.1*z.2.2.1
  let n1 := p.2.2.2.2*v.2.2.2.2*z.2.2.2.2
  let n2 := p.2.2.2.1*q.2.2.2.2*w.2.2.2.2
  let n3 := q.2.2.2.1*u.2.2.2.2*v.2.2.2.1
  let n4 := u.2.2.2.1*w.2.2.2.1*z.2.2.2.1
  let V := p.1*q.1*u.1*v.1*w.1*z.1
  ((a+3)*(n1*d2*d3*d4*q.1*u.1*w.1 + n2*d1*d3*d4*u.1*v.1*z.1 +
    n3*d1*d2*d4*p.1*w.1*z.1 + n4*d1*d2*d3*p.1*q.1*v.1),
   4*a*d1*d2*d3*d4*V,V)

def table := spec (Circuit.atom (1,0,0,0)) (.atom (0,1,0,0))
  (.atom (0,0,1,0)) (.atom (0,0,0,1))

def series (x : Circuit) : ℕ → Circuit
  | 0 => 1
  | n+1 => 1 + x * series x n

def rectangle : Circuit :=
  Circuit.num (2^30-1) * series (.atom (1,0,0,0)) 13 * series (.atom (0,1,0,0)) 6 *
    series (.atom (0,0,1,0)) 8 * series (.atom (0,0,0,1)) 6

set_option maxHeartbeats 1500000 in
theorem rook_safe : Safe table.1 table.2.1 table.2.2 rectangle := by
  unfold Safe
  decide +kernel

end
end StanleyJackNearPieri.Packed
