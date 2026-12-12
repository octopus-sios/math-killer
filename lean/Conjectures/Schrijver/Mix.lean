import Conjectures.Schrijver.MixData
import Conjectures.Schrijver.Records

/-! Mixed record model. On the high grid scale each half-edge by D,
on the low grid by 1. Thus the low-low matrix is literally the
companion's matrix. The five-color count vector is used on both grids;
on the low grid q is the companion list after the four-color pins.
On the high grid q records multiplicities of four-color pins. -/
namespace SchrijverEulerianOrientations.Mix
open Five
set_option maxRecDepth 8192
def S : Nat := 2^96
def T : Nat := 2^90
def units (h : Bool) := if h then D else 1

structure Rec where
  high : Bool
  q : Weight
  p : Pins

def sz (q : Weight) := q.a+q.b+q.c+q.d

def incr (q : Weight) (x : Color) : Weight :=
  match x.val with
  | 0 => {q with a := q.a+1}
  | 1 => {q with b := q.b+1}
  | 2 => {q with c := q.c+1}
  | _ => {q with d := q.d+1}

def step (s : Rec) : C → Rec
  | .inl x => {s with q := if s.high then incr s.q x else pin s.q x}
  | .inr x => {s with p := add s.p x}

def pw (p : Pins) (f : F → Nat) :=
  f 0^p.a * f 1^p.b * f 2^p.c * f 3^p.d * f 4^p.e

def fw (q : Weight) (f : Color → Nat) := f 0^q.a * f 1^q.b * f 2^q.c * f 3^q.d

def lowVal (q : Weight) (p : Pins) (x : Color) := q.get x * pw p (cross x)
def hiVal (q : Weight) (p : Pins) (x : F) := fw q (fun i => cross i x) * pw p (big x)

def val (s : Rec) : C → Nat
  | .inl x => if s.high then 0 else lowVal s.q s.p x
  | .inr x => if s.high then hiVal s.q s.p x else 0

def vector (s : Rec) : Pins :=
  if s.high then
    let f := hiVal s.q s.p
    ⟨f 0,f 1,f 2,f 3,f 4⟩
  else
    let f := lowVal s.q s.p
    ⟨f 0,f 1,f 2,f 3,0⟩

def exactLow (s : Rec) := !s.high && size s.p == 0

def peak (v : Pins) := max (max v.a v.b) (max v.c (max v.d v.e))
def idx (v : Pins) (h : Bool) :=
  let f (n : Nat) := n*10^28/peak v
  let k (a b c d e : Nat) := (11*f a+197*f b+3119*f c+47303*f d+902321*f e)%1000000007
  min (k v.a v.b v.c v.d v.e)
    (if h then k v.a v.e v.d v.c v.b else k v.a v.d v.c v.b 0)

def mant (b : Nat) (s : Rec) (i : Nat) :=
  if s.high then
    match b with
    | 1 => high1 i | 2 => high2 i | 3 => high3 i | 4 => high4 i
    | 5 => high5 i | 6 => high6 i | 7 => high7 i | _ => high8 i
  else if exactLow s then
    match b with
    | 1 => fixed1 i | 2 => fixed2 i | 3 => fixed3 i | 4 => fixed4 i
    | 5 => fixed5 i | _ => fixed6 i
  else
    match b with
    | 1 => low1 i | 2 => low2 i | 3 => low3 i | 4 => low4 i
    | 5 => low5 i | _ => low6 i

def lo (b : Nat) (s : Rec) :=
  let v := vector s
  if b=0 then size v*S else peak v * mant b s (idx v s.high) * units s.high ^ b

def up (b : Nat) (s : Rec) :=
  if b ≠ 0 ∧ exactLow s then lo b s + peak (vector s) else lo b s

def quarters (n : Nat) : List Weight :=
  (List.range (n+1)).flatMap fun a =>
  (List.range (n-a+1)).flatMap fun b =>
  (List.range (n-a-b+1)).map fun c => ⟨a,b,c,n-a-b-c⟩

def group (k : Nat) (h : Bool) (n : Nat) :=
  let qs := if h then quarters (8-k-n) else family (k+n)
  qs.flatMap fun q => (Five.all n).map fun p => Rec.mk h q p

def layer (k : Nat) (h : Bool) :=
  (List.range (8-k+1)).flatMap (group k h)

def ceil (n d : Nat) := (n+d-1)/d
def source (a : Nat) (s : Rec) : Pins :=
  let v := vector s
  let f (x : Nat) := ceil (x*S*T*units s.high^a) (lo a s)
  ⟨f v.a,f v.b,f v.c,f v.d,f v.e⟩

/-- Use one copy of the full field for all nine pins. childVec_eq
(in the Fields module) identifies the result with recomputing from step. -/
def childVec (s : Rec) (x : C) : Pins :=
  let v := vector s
  if s.high then
    ⟨v.a * M x (.inr 0), v.b * M x (.inr 1), v.c * M x (.inr 2),
     v.d * M x (.inr 3), v.e * M x (.inr 4)⟩
  else
    ⟨v.a * M x (.inl 0), v.b * M x (.inl 1), v.c * M x (.inl 2),
     v.d * M x (.inl 3), 0⟩

def nextUp (k : Nat) (s : Rec) (x : C) :=
  let v := childVec s x
  let r := step s x
  if k=0 then size v*S else
    peak v * mant k r (idx v s.high) * units s.high ^ k +
      if exactLow r then peak v else 0

def child (h : Bool) (b : Nat) (t : Rec) (x : C) :=
  ceil (T * nextUp (b-1) t x) (units h * lo b t)

def target (h : Bool) (a b : Nat) (t : Rec) : Pins :=
  if h then
    let f (x) := child true b t (.inr x) ^ a
    ⟨f 0,f 1,f 2,f 3,f 4⟩
  else
    let f (x) := child false b t (.inl x) ^ a
    ⟨f 0,f 1,f 2,f 3,0⟩

def packed (a n : Nat) (xs : List Rec) : Pins :=
  ⟨pack n (fun s => (source a s).a) xs,pack n (fun s => (source a s).b) xs,
   pack n (fun s => (source a s).c) xs,pack n (fun s => (source a s).d) xs,
   pack n (fun s => (source a s).e) xs⟩

def width (a : Nat) := 96 + 94*a
def gain (a b : Nat) := if a=8 ∧ b<8 then 987 else 1000
def limit (a b : Nat) := (T * gain a b)^a * T / 1000^a

def test (a b : Nat) (h : Bool) (xs ys : List Rec) :=
  let n := width a
  let fs := packed a n xs
  let y := pack n (fun _ => limit a b) xs
  ys.all fun t =>
    let x := dot (target h a b t) fs
    decide ((flags n xs + y - x) &&& flags n xs = flags n xs)

def rho (a : Nat) (s : Rec) (x : C) := ceil (val s x*S*T*units s.high^a) (lo a s)
def tag : C → Bool | .inl _ => false | .inr _ => true

abbrev SafeAt (b : Nat) (t : Rec) (x : C) :=
  val t x*S*T*units t.high^b ≤ rho b t x * lo b t ∧
    T * nextUp (b-1) t x ≤ child (tag x) b t x * (units (tag x) * lo b t) ∧
    child (tag x) b t x ≤ 2^94

abbrev Safe (b : Nat) (t : Rec) :=
  size (source b t) ≤ 2^96 ∧ ∀ x : C, SafeAt b t x

/-- Split the sum of the two palettes without importing finite-set theory. -/
instance (b : Nat) (t : Rec) : Decidable (Safe b t) :=
  decidable_of_iff (size (source b t) ≤ 2^96 ∧
    (∀ i, SafeAt b t (.inl i)) ∧ ∀ j, SafeAt b t (.inr j))
    ⟨fun h => ⟨h.1,fun x => Sum.rec h.2.1 h.2.2 x⟩,
      fun h => ⟨h.1,fun i => h.2 (.inl i), fun j => h.2 (.inr j)⟩⟩

def short (k : Nat) (h : Bool) :=
  if h then (List.range (8-k+1)).flatMap fun n =>
    ((quarters (8-k-n)).filter fun q => q.a == 0).flatMap fun q =>
      (Five.all n).map fun p => Rec.mk true q p
  else layer k false

def count (k : Nat) (h : Bool) :=
  if h then match k with | 1 => 6 | 2 => 3 | 3 => 2 | _ => 1
  else match k with | 1 => 3 | _ => 1

def part (k : Nat) (h : Bool) (i : Nat) :=
  ((short k h).drop (600*i)).take 600

/-- Reflect both palettes. The score need not distinguish records: if it
ties we test both targets. Sources always run over the whole short list. -/
def mirror (s : Rec) : Rec :=
  ⟨s.high, ⟨s.q.a,s.q.d,s.q.c,s.q.b⟩, ⟨s.p.a,s.p.e,s.p.d,s.p.c,s.p.b⟩⟩

def score (s : Rec) := s.q.b+11*(s.p.b+11*s.p.c)

def keep (s : Rec) := Nat.ble (score s) (score (mirror s))

def slots (k : Nat) (h : Bool) :=
  if h then match k with | 1 => 3 | 2 => 2 | _ => 1
  else match k with | 1 => 2 | _ => 1

def slot (k : Nat) (h : Bool) (i : Nat) :=
  (((short k h).filter keep).drop (600*i)).take 600

def imp (xs : List Rec) := xs.filter (fun s => !exactLow s)
abbrev good (a b : Nat) (h : Bool) (xs ys : List Rec) :=
  test a b h xs (imp ys) = true ∧ test a b h (imp xs) (ys.filter exactLow) = true

abbrev Batch (b : Nat) (ys : List Rec) :=
  (∀ t ∈ ys, Safe b t) ∧ (∀ i : Fin 8, b ≤ i.val+1 → ∀ h : Bool,
    ∀ j : Fin (count (i.val+1) h), good (i.val+1) b h (part (i.val+1) h j.val) ys)

abbrev Full := ∀ j : Fin 8, ∀ h : Bool, ∀ k : Fin (slots (j.val+1) h),
    Batch (j.val+1) (slot (j.val+1) h k.val)

/- Bound the size of each kernel reduction. Levels three through eight
fit together, level two separately, and the large first level in three
source groups. Each group handles at most 600 targets at once. -/
abbrev Level (a b : Nat) (ys : List Rec) := ∀ h : Bool,
  ∀ j : Fin (count a h), good a b h (part a h j.val) ys

theorem cover_tail {b : Nat} {ys : List Rec}
    (tail : ∀ k : Fin 6, Level (k.val+3) b ys) {a : Nat} (ha : 3 ≤ a) (hb : a ≤ 8) :
    Level a b ys := by
  have ht := tail ⟨a-3, by omega⟩
  have he : a-3+3 = a := by omega
  change Level (a-3+3) b ys at ht
  rw [he] at ht; exact ht

theorem first_level {ys : List Rec}
    (low : ∀ j : Fin 3, good 1 1 false (part 1 false j.val) ys)
    (left : ∀ j : Fin 3, good 1 1 true (part 1 true j.val) ys)
    (right : ∀ j : Fin 3, good 1 1 true (part 1 true (j.val+3)) ys) : Level 1 1 ys := by
  intro h
  cases h
  · exact low
  intro j
  have hj : j.val < 6 := j.isLt
  by_cases hh : j.val < 3
  · exact left ⟨j.val,hh⟩
  have ht := right ⟨j.val-3,by omega⟩
  change good 1 1 true (part 1 true (j.val-3+3)) ys at ht
  rw [show j.val-3+3 = j.val by omega] at ht; exact ht

theorem assemble₁ {ys : List Rec}
    (safe : ∀ t ∈ ys, Safe 1 t)
    (one : Level 1 1 ys)
    (two : Level 2 1 ys)
    (tail : ∀ k : Fin 6, Level (k.val+3) 1 ys) : Batch 1 ys := by
  refine ⟨safe,?_⟩
  intro i _
  change Level (i.val+1) 1 ys
  by_cases h : i.val+1 = 1
  · rw [h]; exact one
  by_cases h' : i.val+1 = 2
  · rw [h']; exact two
  exact cover_tail tail (by omega) i.isLt

theorem assemble₂ {ys : List Rec}
    (safe : ∀ t ∈ ys, Safe 2 t)
    (two : Level 2 2 ys)
    (tail : ∀ k : Fin 6, Level (k.val+3) 2 ys) : Batch 2 ys := by
  refine ⟨safe,?_⟩
  intro i hi
  change Level (i.val+1) 2 ys
  by_cases h : i.val+1 = 2
  · rw [h]; exact two
  exact cover_tail tail (by omega) i.isLt

theorem assemble₃ {ys : List Rec}
    (safe : ∀ t ∈ ys, Safe 3 t)
    (tail : ∀ k : Fin 6, Level (k.val+3) 3 ys) : Batch 3 ys := by
  refine ⟨safe,?_⟩
  intro i hi
  exact cover_tail tail hi i.isLt

end SchrijverEulerianOrientations.Mix
