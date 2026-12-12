import Conjectures.Sheehan.Mix

/-! # Initial masks for the empty selection and a selected link -/

namespace Sheehan.Cube
open Finset
noncomputable section
open scoped Classical

def full : ℕ := 2^64 - 1

lemma full_bit (c : Colour) : bit full c := by
  have t : ∀ i : Fin 64, full.testBit i.val = true := by decide +kernel
  exact t ⟨index c,index_lt c⟩

lemma blank_sig (B : Finset X) : blank.sig = sig ∅ B := by
  unfold Entry.sig sig
  congr 1
  · funext i; simp [blank,face,deg]
  funext c r b
  apply propext
  have eq : bit (blank.flags (decide r) (decide b)) c ↔ ¬ r ∧ ¬ b := by
    have := full_bit c
    unfold bit full at this
    by_cases hr : r <;> by_cases hb : b <;> simp [bit,blank,hr,hb]
    exact this
  rw [eq]
  simp [trace,MonoOn,Seen,deg]

def link (i j : X) : Entry :=
  ⟨fun a => if a = i ∨ a = j then 1 else 0, fun r b =>
    match r,b with
    | true,false => full ^^^ (low i ||| low j)
    | false,true => low i &&& low j
    | _,_ => 0⟩

private lemma link_bit (i j : X) (c : Colour) (r b : Prop) :
    bit ((link i j).flags (decide r) (decide b)) c ↔
      c i = c j ∧ (r ↔ c i = true) ∧ (b ↔ c i = false) := by
  have h := full_bit c
  unfold bit at *
  by_cases hr : r <;> by_cases hb : b <;>
    cases hi : c i <;> cases hj : c j <;>
      simp [link,hr,hb,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,h,
        (code c i).1,(code c j).1,hi,hj]

private lemma edeg (i j a : X) :
    deg ({{i,j}} : Edges X) a = if a = i ∨ a = j then 1 else 0 := by
  rw [deg,card_filter,sum_singleton]; simp

private lemma link_seen {i j : X} {g : Colour} (eq : g i = g j) (u : Bool) :
    Seen ({{i,j}} : Edges X) g u ↔ g i = u := by
  constructor
  · rintro ⟨a,h,e⟩
    rw [edeg] at h; split at h <;> grind
  · exact fun h => ⟨i,by simp [edeg],h⟩

theorem link_sig {B : Finset X} {i j : X} (hi : i ∈ B) (hj : j ∈ B) :
    (link i j).sig = sig {{i,j}} B := by
  unfold Entry.sig sig
  congr 1
  · funext a
    simp only [link,face,edeg]
    split_ifs <;> grind
  funext c r b
  apply propext
  rw [link_bit]
  constructor
  · rintro ⟨eq,hr,hb⟩
    refine ⟨c,?_,fun _ _ => rfl,hr.trans (link_seen eq _).symm,hb.trans (link_seen eq _).symm⟩
    simp [MonoOn]
    grind
  · rintro ⟨g,hg,hc,hr,hb⟩
    have e := hg {i,j} (by simp) i (by simp) j (by simp)
    rw [link_seen e] at hr hb
    rw [hc i (by simp [edeg]),hc j (by simp [edeg])]
    exact ⟨e,hr,hb⟩

end
end Sheehan.Cube
