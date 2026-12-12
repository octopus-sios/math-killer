import Conjectures.Sheehan.Swaps

/-!
# Notation for the finite witness

A family of representatives on one degree vector is the transpose
of its table: three bit planes per signature give its multiplicity
in every representative. No reachability assumptions on these entries.
The first argument of 'path' and 'paths' is the subset of saturated
positions, as a little-endian bit mask. Other positions are named
endpoints, with 0-based indexing. 'tour' has no exposed endpoints.
-/

namespace Sheehan.Sheet
open Cube

def path (sat : ℕ) (u v : X) (l m h : ℕ) : Row :=
  let e := link u v
  ⟨⟨fun i => if sat.testBit i.val then 2 else e.d i,e.flags⟩,l,m,h⟩

def paths (sat : ℕ) (u v w z : X) (l m h : ℕ) : Row :=
  let a := link u v
  let b := link w z
  ⟨⟨fun i => if sat.testBit i.val then 2 else a.d i + b.d i,mix a.flags b.flags⟩,l,m,h⟩

def tour (b : ℕ) (l m h : ℕ) : Row :=
  ⟨⟨fun i => if i.val < b then 2 else 0, fun r c => if r == c then 0 else full⟩,l,m,h⟩

structure Block where
  size : ℕ
  code : ℕ
  main : Panel

def digits (n code : ℕ) : Deg := fun i =>
  if i.val < n then code / 10 ^ (n - 1 - i.val) % 10 else 0

def Block.d (p : Block) : Deg := digits p.size p.code

def Block.bag (p : Block) := (List.finRange 6).filter (fun i => i.val < p.size)

def reference (b d n : ℕ) (p : Batch) : Block := ⟨b,d,n,p⟩

def vacant (b : ℕ) : Block := reference b 0 1 [⟨blank,1,0,0⟩]

def positive (a : Entry) : Bool :=
  (a.flags false true).testBit 0 ||
    ((a.flags false false).testBit 0 && (List.finRange 6).all fun i => a.d i == 0)

lemma positive_ok {a : Entry} (h : positive a) : Blue a.sig := by
  simp only [positive,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,
    true_implies,beq_iff_eq] at h
  rcases h with h | ⟨h,z⟩
  · exact ⟨True,by simp [Entry.sig,bit,index,h],fun hn => (hn trivial).elim⟩
  · exact ⟨False,by simp [Entry.sig,bit,index,h],fun _ => z⟩

end Sheehan.Sheet
