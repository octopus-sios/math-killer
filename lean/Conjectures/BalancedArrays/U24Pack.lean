import Conjectures.BalancedArrays.U24Grid

namespace BalancedArrays.U24.Low

def expBits (c : Cell) := 24+60*c.m
def base (c : Cell) : Nat := 2^(expBits c)

def raw (c : Cell) (mode : Kind) (n : Nat) (z : Int) (pos : Bool) : Nat → Int × Int
  | 0 => (data mode n 0,1)
  | k+1 =>
    let v := raw c mode n z pos k
    let d := (16*((n:Int)+1)-c.s)^4
    let t := (c.l:Int)^4+(c.u:Int)^4*z
    let q := (if pos then t else -t)*v.2
    ((1+z)*d*v.1+data mode n (k+1)*q,q)

def code (c : Cell) (mode : Kind) (n : Nat) : Int :=
  sgn c * (raw c mode n (base c) false c.m).1

def bounded (c : Cell) (mode : Kind) (n : Nat) : Bool :=
  ((raw c mode n 1 true c.m).1 * 2^(4*c.m+1)) < (base c : Int)

def unsigned (b : Int) : Nat → Int → Bool
  | 0,_ => true
  | m+1,x => (2*(x%b) < b) && unsigned b m (x/b)

def validNum (c : Cell) (x : Int) := unsigned (base c) (c.m+1) x

def down : List Int → List Int
  | a::b::t => (b-a) :: down (b::t)
  | _ => []

def ok (c : Cell) : Nat → List Int → Bool
  | _, [] => false
  | 0,p::_ => validNum c p
  | k+1,p::ps => validNum c p && ok c k (down (p::ps))

def packed (c : Cell) (mode : Kind) : Bool :=
  let ns := (List.range (4*c.m+1)).map fun i => 80+i
  ns.all (bounded c mode) && code c mode 80 % (base c : Int) > 0 &&
  ok c (4*c.m) (ns.map (code c mode))

end BalancedArrays.U24.Low
