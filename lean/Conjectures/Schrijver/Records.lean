/-! Common four- and five-color records, interaction matrices and packing.
Keeping the integer data independent of analysis makes the kernel checks
of the mixed local inequalities lightweight. -/

namespace SchrijverEulerianOrientations

structure Weight where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

abbrev Color := Fin 4

def Weight.get (u : Weight) (i : Color) : Nat :=
  match i.val with
  | 0 => u.a
  | 1 => u.b
  | 2 => u.c
  | _ => u.d

def initial (k : Nat) : Weight := ⟨1, 2 ^ (k / 2), 1, 2 ^ (k / 2)⟩

/-- Multiply the list at a neighbor by one row of the interaction matrix. -/
def pin (u : Weight) (i : Color) : Weight :=
  match i.val with
  | 0 => ⟨2*u.a, u.b, 0, u.d⟩
  | 1 => ⟨u.a, u.b, u.c, 0⟩
  | 2 => ⟨0, u.b, 2*u.c, u.d⟩
  | _ => ⟨u.a, 0, u.c, u.d⟩

/-- Unnormalized lists reachable from degrees 0, 2, 4 and 6, including zero.
Membership of the initial lists and closure under pinning are checked in Local. -/
def family : Nat → List Weight
  | 0 => [⟨0,0,0,0⟩, ⟨0,0,0,4⟩, ⟨0,0,0,8⟩, ⟨0,0,2,0⟩, ⟨0,0,2,2⟩,
      ⟨0,0,2,4⟩, ⟨0,0,2,8⟩, ⟨0,0,4,0⟩, ⟨0,0,4,4⟩, ⟨0,0,4,8⟩,
      ⟨0,0,8,0⟩, ⟨0,0,8,4⟩, ⟨0,0,8,8⟩, ⟨0,0,16,0⟩, ⟨0,0,16,8⟩,
      ⟨0,0,32,8⟩, ⟨0,2,0,2⟩, ⟨0,2,2,0⟩, ⟨0,2,4,2⟩, ⟨0,4,0,0⟩,
      ⟨0,4,0,4⟩, ⟨0,4,2,0⟩, ⟨0,4,4,0⟩, ⟨0,4,8,0⟩, ⟨0,4,16,4⟩,
      ⟨0,8,0,0⟩, ⟨0,8,0,8⟩, ⟨0,8,2,0⟩, ⟨0,8,4,0⟩, ⟨0,8,8,0⟩,
      ⟨0,8,16,0⟩, ⟨0,8,32,0⟩, ⟨0,8,64,8⟩, ⟨1,0,1,0⟩, ⟨1,0,1,2⟩,
      ⟨1,0,1,4⟩, ⟨1,0,1,8⟩, ⟨1,1,1,1⟩, ⟨1,2,1,0⟩, ⟨1,4,1,0⟩,
      ⟨1,8,1,0⟩, ⟨2,0,0,0⟩, ⟨2,0,0,2⟩, ⟨2,0,0,4⟩, ⟨2,0,0,8⟩,
      ⟨2,2,0,0⟩, ⟨2,4,0,0⟩, ⟨2,8,0,0⟩, ⟨4,0,0,0⟩, ⟨4,0,0,4⟩,
      ⟨4,0,0,8⟩, ⟨4,2,0,2⟩, ⟨4,4,0,0⟩, ⟨4,8,0,0⟩, ⟨8,0,0,0⟩,
      ⟨8,0,0,4⟩, ⟨8,0,0,8⟩, ⟨8,4,0,0⟩, ⟨8,8,0,0⟩, ⟨16,0,0,0⟩,
      ⟨16,0,0,8⟩, ⟨16,4,0,4⟩, ⟨16,8,0,0⟩, ⟨32,0,0,8⟩, ⟨32,8,0,0⟩,
      ⟨64,8,0,8⟩]
  | 1 => [⟨0,0,0,0⟩, ⟨0,0,0,4⟩, ⟨0,0,0,8⟩, ⟨0,0,2,0⟩, ⟨0,0,2,4⟩,
      ⟨0,0,2,8⟩, ⟨0,0,4,0⟩, ⟨0,0,4,4⟩, ⟨0,0,4,8⟩, ⟨0,0,8,0⟩,
      ⟨0,0,8,8⟩, ⟨0,0,16,8⟩, ⟨0,2,2,2⟩, ⟨0,4,0,0⟩, ⟨0,4,0,4⟩,
      ⟨0,4,2,0⟩, ⟨0,4,4,0⟩, ⟨0,4,8,4⟩, ⟨0,8,0,0⟩, ⟨0,8,0,8⟩,
      ⟨0,8,2,0⟩, ⟨0,8,4,0⟩, ⟨0,8,8,0⟩, ⟨0,8,16,0⟩, ⟨0,8,32,8⟩,
      ⟨1,0,1,0⟩, ⟨1,0,1,2⟩, ⟨1,0,1,4⟩, ⟨1,0,1,8⟩, ⟨1,2,1,0⟩,
      ⟨1,4,1,0⟩, ⟨1,8,1,0⟩, ⟨2,0,0,0⟩, ⟨2,0,0,4⟩, ⟨2,0,0,8⟩,
      ⟨2,2,0,2⟩, ⟨2,4,0,0⟩, ⟨2,8,0,0⟩, ⟨4,0,0,0⟩, ⟨4,0,0,4⟩,
      ⟨4,0,0,8⟩, ⟨4,4,0,0⟩, ⟨4,8,0,0⟩, ⟨8,0,0,0⟩, ⟨8,0,0,8⟩,
      ⟨8,4,0,4⟩, ⟨8,8,0,0⟩, ⟨16,0,0,8⟩, ⟨16,8,0,0⟩, ⟨32,8,0,8⟩]
  | 2 => [⟨0,0,0,0⟩, ⟨0,0,0,8⟩, ⟨0,0,2,0⟩, ⟨0,0,2,4⟩, ⟨0,0,2,8⟩,
      ⟨0,0,4,0⟩, ⟨0,0,4,8⟩, ⟨0,0,8,8⟩, ⟨0,4,0,4⟩, ⟨0,4,2,0⟩,
      ⟨0,4,4,4⟩, ⟨0,8,0,0⟩, ⟨0,8,0,8⟩, ⟨0,8,2,0⟩, ⟨0,8,4,0⟩,
      ⟨0,8,8,0⟩, ⟨0,8,16,8⟩, ⟨1,0,1,0⟩, ⟨1,0,1,4⟩, ⟨1,0,1,8⟩,
      ⟨1,2,1,2⟩, ⟨1,4,1,0⟩, ⟨1,8,1,0⟩, ⟨2,0,0,0⟩, ⟨2,0,0,4⟩,
      ⟨2,0,0,8⟩, ⟨2,4,0,0⟩, ⟨2,8,0,0⟩, ⟨4,0,0,0⟩, ⟨4,0,0,8⟩,
      ⟨4,4,0,4⟩, ⟨4,8,0,0⟩, ⟨8,0,0,8⟩, ⟨8,8,0,0⟩, ⟨16,8,0,8⟩]
  | 3 => [⟨0,0,0,8⟩, ⟨0,0,2,0⟩, ⟨0,0,2,8⟩, ⟨0,0,4,8⟩, ⟨0,4,2,4⟩,
      ⟨0,8,0,0⟩, ⟨0,8,0,8⟩, ⟨0,8,2,0⟩, ⟨0,8,4,0⟩, ⟨0,8,8,8⟩,
      ⟨1,0,1,0⟩, ⟨1,0,1,4⟩, ⟨1,0,1,8⟩, ⟨1,4,1,0⟩, ⟨1,8,1,0⟩,
      ⟨2,0,0,0⟩, ⟨2,0,0,8⟩, ⟨2,4,0,4⟩, ⟨2,8,0,0⟩, ⟨4,0,0,8⟩,
      ⟨4,8,0,0⟩, ⟨8,8,0,8⟩]
  | 4 => [⟨0,0,2,8⟩, ⟨0,8,0,8⟩, ⟨0,8,2,0⟩, ⟨0,8,4,8⟩, ⟨1,0,1,0⟩,
      ⟨1,0,1,8⟩, ⟨1,4,1,4⟩, ⟨1,8,1,0⟩, ⟨2,0,0,8⟩, ⟨2,8,0,0⟩,
      ⟨4,8,0,8⟩]
  | 5 => [⟨0,8,2,8⟩, ⟨1,0,1,8⟩, ⟨1,8,1,0⟩, ⟨2,8,0,8⟩]
  | 6 => [⟨1,8,1,8⟩]
  | _ => []

namespace Four
def M (i j : Color) : Nat := (pin (initial 0) i).get j

end Four

namespace Five
abbrev F := Fin 5

structure Pins where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def all (n : Nat) : List Pins :=
  (List.range (n+1)).flatMap fun a =>
  (List.range (n-a+1)).flatMap fun b =>
  (List.range (n-a-b+1)).flatMap fun c =>
  (List.range (n-a-b-c+1)).map fun d => ⟨a,b,c,d,n-a-b-c-d⟩

def size (s : Pins) := s.a+s.b+s.c+s.d+s.e

def add (s : Pins) (i : F) : Pins :=
  match i.val with
  | 0 => {s with a := s.a+1}
  | 1 => {s with b := s.b+1}
  | 2 => {s with c := s.c+1}
  | 3 => {s with d := s.d+1}
  | _ => {s with e := s.e+1}

def dot (u v : Pins) := u.a*v.a+u.b*v.b+u.c*v.c+u.d*v.d+u.e*v.e

variable {α : Type _}

def pack (n : Nat) (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + 2^(n+1)*pack n f xs

def flags (n : Nat) (xs : List α) := pack n (fun _ => 2^n) xs

end Five

namespace Mix
open Five
abbrev C := Color ⊕ F
def D : Nat := 10^12

def cross (x : Color) (y : F) : Nat :=
  let n := (5*x.val+20-4*y.val)%20
  match min n (20-n) with
  | 0 => 2000000000000 | 1 => 1396802246668 | 2 => 1902113032591
  | 3 => 1260073510671 | 4 => 1618033988750 | 5 => 1000000000000
  | 6 => 1175570504585 | 7 => 642039521921 | 8 => 618033988750
  | 9 => 221231742083 | _ => 0

def big (i j : F) : Nat := D * (if i=j then 2*D else
  if (i.val+1)%5=j.val ∨ (j.val+1)%5=i.val then 1618033988750 else 618033988750)

def M : C → C → Nat
  | .inl x,.inl y => Four.M x y
  | .inl x,.inr y => cross x y
  | .inr y,.inl x => cross x y
  | .inr x,.inr y => big x y

end Mix
end SchrijverEulerianOrientations
