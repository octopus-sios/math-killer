/-!
Small-kernel checker for the exhaustive graph search.
Graphs are stored as 8 rows of 8 bits (low bit first), zero-padded.
A hint is 40 bits: eight 3-bit vertex names, one complement bit and
a 15-bit target index. The sentinel index equal to the table size asks
for a regular six on the first six vertices instead. A branch reads hints
only for the extensions it needs to check.
-/

namespace DysonSix.Search

def mask (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1
def get (a n i : Nat) := Nat.land (Nat.shiftRight a (Nat.mul n i)) (mask n)
def name (h i : Nat) := get h 3 i
def row (a i : Nat) := get a 8 i
def entry (a i : Nat) := get a 64 i

def joinBits (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.lor (f n) (joinBits f n)

def names (h n : Nat) := joinBits (fun i => Nat.shiftLeft 1 (name h i)) n
def rows (a h : Nat) :=
  joinBits (fun i => Nat.shiftLeft (row a (name h i)) (Nat.mul 8 i)) 8
def cols (a h : Nat) :=
  joinBits (fun i => Nat.shiftLeft
    (Nat.land (Nat.shiftRight a (name h i)) 72340172838076673) i) 8
def permute (a h : Nat) := cols (rows a h) h

def allN (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && allN f n

def pop (a : Nat) : Nat := get 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 4 a

def firstSix (a : Nat) :=
  allN (fun i => Nat.beq (pop (Nat.land (row a i) 63)) (pop (Nat.land (row a 0) 63))) 6

def square (n : Nat) := Nat.mul (mask n) (Nat.div (mask (Nat.mul 8 n)) 255)
def flip (b : Nat) := Nat.xor b 0x7fbfdfeff7fbfdfe

def accept (n tab size a h : Nat) :=
  let b := permute a h
  let i := Nat.shiftRight h 25
  Nat.beq (names h n) (mask n) &&
    (bif Nat.beq i size then Nat.ble 6 n && firstSix b
     else Nat.blt i size && Nat.beq (entry tab i)
        (Nat.land (bif Nat.beq (get h 1 24) 1 then flip b else b) (square n)))

def scatter (x : Nat) := get 0x0101010101010101010101010100010101010100010101010101000001010101000101010101010001000101010100000101010101000000010101000101010101010001010001010100010001010101000100000101010000010101010100000100010101000000010101010000000001010001010101010100010101000101000101000101010001010000010100010001010101000100010001010001000001010100010000000101000001010101010000010100010100000100010101000001000001010000000101010100000001000101000000000101010000000000010001010101010100010101010001000101010001010001010100000100010100010101000101000100010001010000010100010100000001000100010101010001000101000100010001000101000100010000010001000001010100010000010001000100000001010001000000000100000101010101000001010100010000010100010100000101000001000001000101010000010001000100000100000101000001000000010000000101010100000001010001000000010001010000000100000100000000010101000000000100010000000000010100000000000000010101010101000101010101000001010101000100010101010000000101010001010001010100010000010101000001000101010000000001010001010100010100010100000101000100010001010001000000010100000101000101000001000001010000000100010100000000000100010101010001000101010000010001010001000100010100000001000100010100010001000100000100010000010001000100000000010000010101000100000101000001000001000100010000010000000100000001010001000000010000010000000001000100000000000000010101010100000101010100000001010100010000010101000000000101000101000001010001000000010100000100000101000000000001000101010000010001010000000100010001000001000100000000010000010100000100000100000001000000010000010000000000000001010101000000010101000000000101000100000001010000000000010001010000000100010000000001000001000000010000000000000001010100000000010100000000000100010000000001000000000000000101000000000001000000000000000100000000000000 56 x

def extend (n a x : Nat) :=
  Nat.lor (Nat.land a (square n)) (Nat.lor (Nat.shiftLeft x (Nat.mul 8 n))
    (Nat.shiftLeft (scatter x) n))

/-- The deletion rule at order eight chooses a most extreme degree.
In particular it commutes with complement, including the 14-edge case. -/
def rank (d : Nat) := bif Nat.ble d 3 then d else Nat.sub 7 d

def keep (n a : Nat) :=
  bif Nat.beq n 7 then
    allN (fun i => Nat.ble (rank (pop (row a 7))) (rank (pop (row a i)))) 7
  else true

def branch (n tab size a : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | x+1, hints =>
    let b := extend n a x
    bif keep n b then
      accept (n+1) tab size b (Nat.land hints (mask 40)) &&
        branch n tab size a x (Nat.shiftRight hints 40)
    else branch n tab size a x hints

def batch (n prev tab size off : Nat) : List Nat → Bool
  | [] => true
  | h :: hs => branch n tab size (entry prev off) (2^n) h &&
      batch n prev tab size (off+1) hs

/-- Only need to consider rows that survive the deletion rule. -/
def Passed (n prev len tab size off : Nat) : Prop :=
  ∀ i, off ≤ i → i < len → ∀ x, x < 2^n →
    let a := extend n (entry prev i) x
    keep n a = true → ∃ h, accept (n+1) tab size a h = true

private theorem branch_spec {n tab size a m hints : Nat}
    (h : branch n tab size a m hints = true) :
    ∀ x, x < m → keep n (extend n a x) = true →
      ∃ k, accept (n+1) tab size (extend n a x) k = true := by
  induction m generalizing hints with
  | zero => intro x hx; omega
  | succ m ih =>
    rw [branch] at h
    intro x hx hk
    cases e : keep n (extend n a m)
    · simp only [e, Bool.cond_false] at h
      have ne : x ≠ m := by rintro rfl; rw [e] at hk; contradiction
      exact ih h _ (by omega) hk
    · simp only [e, Bool.cond_true, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with rfl | lt
      · exact ⟨_,h.1⟩
      · exact ih h.2 _ lt hk

variable {n prev len tab size off : Nat}

theorem combine {hs : List Nat} (h : batch n prev tab size off hs = true)
    (tail : Passed n prev len tab size (off + hs.length)) :
    Passed n prev len tab size off := by
  induction hs generalizing off with
  | nil => simpa using tail
  | cons k ks ih =>
    rw [batch, Bool.and_eq_true] at h
    have t : Passed n prev len tab size (off+1+ks.length) := by
      rwa [show off+1+ks.length = off+(k::ks).length by simp; omega]
    intro i hi hl
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact branch_spec h.1
    · exact ih h.2 t i lt hl

theorem finish : Passed n prev len tab size len := by intro i hi hl; omega

end DysonSix.Search
