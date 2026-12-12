import Conjectures.BalancedArrays.U24Kernel
namespace BalancedArrays.U24.Low

abbrev Vec := List Int

def plus : Vec → Vec → Vec
  | [],p => p
  | p,[] => p
  | x::p,y::q => (x+y)::plus p q

def scale (k : Int) (p : Vec) : Vec := p.map (k * ·)

def lin (a b : Int) (p : Vec) : Vec := plus (scale a p) (0::scale b p)

structure Cell where
  l : Nat
  u : Nat
  s : Nat
  m : Nat
  pos : Bool

inductive Kind where
  | mid
  | left
  | right

def data (mode : Kind) (n k : Nat) : Int :=
  let v := rows n
  let a := (v.2.getD k 0:Int)
  let b := (v.1.getD k 0:Int)
  match mode with
  | .mid => b
  | .left => b-a
  | .right => ((rows (n+1)).1.getD k 0:Int) - b

def sgn (c : Cell) : Int := if c.pos then 1 else -1

def num (c : Cell) (mode : Kind) (n : Nat) : Nat → Vec × Vec
  | 0 => ([sgn c * data mode n 0],[sgn c])
  | k+1 =>
    let v := num c mode n k
    let d := (16*((n:Int)+1)-c.s)^4
    let p := lin (-((c.l:Int)^4)) (-((c.u:Int)^4)) v.2
    (plus (lin d d v.1) (scale (data mode n (k+1)) p),p)

def sample (c : Cell) (mode : Kind) (n : Nat) : Vec := (num c mode n c.m).1


def sub (p q : Vec) : Vec := plus q (scale (-1) p)

def differences : List Vec → List Vec
  | a::b::t => sub a b :: differences (b::t)
  | _ => []

def check : Nat → List Vec → Bool
  | _, [] => false
  | 0,p::_ => p.all (fun v => 0 ≤ v)
  | k+1,p::ps => p.all (fun v => 0 ≤ v) && check k (differences (p::ps))

def cert (c : Cell) (mode : Kind) : Bool :=
  decide ((sample c mode 80).headD 0 > 0) &&
  check (4*c.m) ((List.range (4*c.m+1)).map fun i => sample c mode (80+i))

end BalancedArrays.U24.Low
