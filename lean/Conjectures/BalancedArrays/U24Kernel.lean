/-!
Exact computations for cap two and width four. The lists are generated
from the three-height recurrence, not supplied as data. Each pseudo-remainder
is scaled by a square to keep the entries small; its defining relation and
its endpoint signs are checked. Soundness is proved in U24Data, U24Division
and U24Cert. This file needs only the basic natural numbers and lists.
-/
namespace BalancedArrays.U24

def entry (N k a b c : Nat) : Nat :=
  let l := N-2*k
  (N*k*l*a + 18*N*(2*l+1)*(l+1)*b + 6*N*(N-1)*k*c -
    6*N*(N-1)*(2*l+1)*c) / (k*(l*l + 6*k*k - 2*k*l))

def next (N : Nat) (p q : List Nat) : List Nat :=
  1 :: (List.range (N/2)).map (fun i =>
    entry N (i+1) (p.getD (i+1) 0) (p.getD i 0) (q.getD i 0))

def rows : Nat → List Nat × List Nat
  | 0 => ([1], [1])
  | n+1 =>
    let w := rows n
    (next (n+2) w.1 w.2, w.1)

def reduce (a b c d : Nat) : List Nat → List Nat → List Nat → Option (List Nat)
  | [], [], [] => some []
  | x :: xs, y :: ys, z :: zs =>
    let s := a*x + b*y
    let r := (s - c*z)/d
    if c*z + d*r == s then
      (reduce a b c d xs ys zs).map (r :: ·)
    else none
  | _,_,_ => none

def check : Nat → Nat → List Nat → List Nat → Bool
  | 0,_,_,_ => false
  | fuel+1,d,p,q =>
    match q with
    | [] => false
    | [_] => true
    | A::B::xs =>
      match p with
      | u::v::ys =>
        if 0 < A ∧ 0 < d ∧ u*B ≤ A*v then
          match reduce (A*v-u*B) (A*u) (A*A) d (B::xs) (xs ++ [0]) ys with
          | none => false
          | some r =>
            0 < r.headD 0 && 0 < r.getLastD 0 && check fuel (A*A) (A::B::xs) r
        else false
      | _ => false

def pairCheck (n : Nat) :=
  let w := rows n
  let p := w.1.reverse
  let q := w.2.reverse
  check (n+1) 1 (if p.length == q.length then 0::p else p) q

def sweep : Nat → Bool
  | 0 => pairCheck 0
  | n+1 => pairCheck (n+1) && sweep n

set_option maxHeartbeats 3000000 in
theorem prefix80 : sweep 80 = true := by decide +kernel

end BalancedArrays.U24
