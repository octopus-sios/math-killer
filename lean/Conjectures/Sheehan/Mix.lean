import Conjectures.Sheehan.Cube

/-! # Closed-form transition on four 64-bit colour masks -/

namespace Sheehan.Cube

abbrev Flags := Bool → Bool → ℕ

def allColours (x : Flags) := x false false ||| x false true ||| x true false ||| x true true

/-- Disjunction convolution of the two colour-presence flags. -/
def mix (x y : Flags) : Flags
  | false,false => x false false &&& y false false
  | true,false => (x true false &&& (y true false ||| y false false)) |||
      (x false false &&& y true false)
  | false,true => (x false true &&& (y false true ||| y false false)) |||
      (x false false &&& y false true)
  | true,true => (x true true &&& allColours y) ||| (allColours x &&& y true true) |||
      (x true false &&& y false true) ||| (x false true &&& y true false)

theorem mix_bit (x y : Flags) (c : Colour) (r b : Bool) :
    bit (mix x y r b) c ↔ ∃ u v w z, bit (x u v) c ∧ bit (y w z) c ∧
      r = (u || w) ∧ b = (v || z) := by
  cases r <;> cases b <;>
    simp [bit,mix,allColours,Nat.testBit_or,Nat.testBit_and,Bool.exists_bool] <;> tauto

structure Entry where
  d : X → ℕ
  flags : Flags

def combine (x y : Entry) : Entry :=
  let d := x.d + y.d
  let hide := (List.finRange 6).filter fun i => d i != 1
  ⟨d,fun r b => projectBits hide (mix x.flags y.flags r b)⟩

noncomputable section
open scoped Classical

def Entry.sig (x : Entry) : Sig X :=
  ⟨x.d,fun c r b => bit (x.flags (decide r) (decide b)) c⟩

theorem combine_correct (x y : Entry) : (combine x y).sig = fuse x.sig y.sig := by
  unfold Entry.sig fuse
  congr 1
  funext c r b
  apply propext
  simp only [combine,projection,mix_bit,List.mem_filter,List.mem_finRange,true_and,
    bne_iff_ne,not_not,Pi.add_apply]
  constructor
  · rintro ⟨g,⟨u,v,w,z,hx,hy,hr,hb⟩,hg⟩
    refine ⟨g,u,v,w,z,?_,?_,hg,?_,?_⟩
    · simpa only [Bool.decide_coe] using hx
    · simpa only [Bool.decide_coe] using hy
    · simpa only [decide_eq_true_eq,Bool.or_eq_true] using (Bool.eq_iff_iff.mp hr)
    · simpa only [decide_eq_true_eq,Bool.or_eq_true] using (Bool.eq_iff_iff.mp hb)
  · rintro ⟨g,u,v,w,z,hx,hy,hg,hr,hb⟩
    refine ⟨g,⟨_,_,_,_,hx,hy,?_,?_⟩,hg⟩
    · exact Bool.eq_iff_iff.mpr (by simpa using hr)
    · exact Bool.eq_iff_iff.mpr (by simpa using hb)

def blank : Entry := ⟨fun _ => 0,fun r b => if r || b then 0 else 2^64-1⟩

def dead (B : List X) (x : Entry) : Bool :=
  (x.flags true true).testBit 0 ||
    ((x.flags true false).testBit 0 && B.any (fun i => x.d i == 0))

theorem dead_correct (B : List X) (x : Entry) :
    dead B x ↔ Dead B.toFinset x.sig := by
  simp only [dead,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,
    Dead,Entry.sig,List.mem_toFinset,bit,decide_true]
  change _ ↔ ∃ b : Prop, (x.flags true (decide b)).testBit 0 = true ∧
    (¬b → ∃ i ∈ B, x.d i = 0)
  constructor
  · rintro (h|⟨h,hx⟩)
    · exact ⟨True,by simpa using h,fun n => (n trivial).elim⟩
    · exact ⟨False,by simpa using h,fun _ => hx⟩
  · rintro ⟨b,h,k⟩
    by_cases hb : b
    · left; simpa [hb] using h
    · right; exact ⟨by simpa [hb] using h,k hb⟩

end
end Sheehan.Cube
