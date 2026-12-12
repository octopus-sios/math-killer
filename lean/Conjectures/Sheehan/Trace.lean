import Conjectures.Sheehan.Cycles

/-!
# Multiplicity tables: a compositional connectivity signature

We use a dual presentation of the path pairing. Colour each connected
component of the *edges* independently with one bit. Retain the possible
colourings of the degree-one ends and the two flags saying which colours
occur on edges. Two path ends are paired precisely when they always have
equal colour. Crucially we need not prove a component classification, or
make a special case for a prematurely completed cycle.
-/

namespace Sheehan
open Finset

variable {V : Type} [DecidableEq V] {G H : Edges V} {x : V}

def Seen (H : Edges V) (f : V → Bool) (b : Bool) : Prop :=
  ∃ x, 0 < deg H x ∧ f x = b

abbrev Test (V : Type) := (V → Bool) → Prop → Prop → Prop

def trace (H : Edges V) : Test V := fun f red blue =>
  ∃ g, MonoOn H g ∧ (∀ x, deg H x = 1 → f x = g x) ∧
    (red ↔ Seen H g true) ∧ (blue ↔ Seen H g false)

def single (t : Test V) : Prop := ∀ f, ¬t f True True

lemma single_iff (hp : ∀ x, 0 < deg H x) : single (trace H) ↔ Connected H := by
  constructor
  · intro h f hf x y
    by_contra n
    apply h f
    refine ⟨f,hf,fun _ _ => rfl,⟨fun _ => ?_,fun _ => trivial⟩,⟨fun _ => ?_,fun _ => trivial⟩⟩
    · cases hfx : f x
      · exact ⟨y,hp y,by grind⟩
      · exact ⟨x,hp x,hfx⟩
    · cases hfx : f x
      · exact ⟨x,hp x,hfx⟩
      · exact ⟨y,hp y,by grind⟩
  · rintro h f ⟨g,hg,_,r,b⟩
    obtain ⟨x,_,hx⟩ := r.mp trivial
    obtain ⟨y,_,hy⟩ := b.mp trivial
    have := h g hg x y
    simp [hx,hy] at this

/-- Boundary degrees are extended by zero to the ambient vertex type. -/
def face (H : Edges V) (B : Finset V) (x : V) : ℕ := if x ∈ B then deg H x else 0

structure Sig (V : Type) where
  d : V → ℕ
  tests : Test V

def sig (H : Edges V) (B : Finset V) : Sig V := ⟨face H B,trace H⟩

def fuse (a b : Sig V) : Sig V where
  d := a.d + b.d
  tests f r s :=
    ∃ (g : V → Bool) (u v w z : Prop), a.tests g u v ∧ b.tests g w z ∧
      (∀ x, a.d x + b.d x = 1 → f x = g x) ∧ (r ↔ u ∨ w) ∧ (s ↔ v ∨ z)

lemma face_union (hd : Disjoint G H) (B : Finset V) :
    face (G ∪ H) B = face G B + face H B := by
  funext x
  simp [face,deg_union hd]
  split <;> simp

private lemma seen_union {f g h : V → Bool} (hd : Disjoint G H)
    (hg : ∀ x, 0 < deg G x → f x = g x) (hh : ∀ x, 0 < deg H x → f x = h x)
    (b : Bool) : Seen (G ∪ H) f b ↔ Seen G g b ∨ Seen H h b := by
  simp only [Seen,deg_union hd]
  constructor
  · rintro ⟨x,hx,he⟩
    by_cases h : 0 < deg G x
    · exact .inl ⟨x,h,(hg x h).symm.trans he⟩
    · have hp : 0 < deg H x := by omega
      exact .inr ⟨x,hp,(hh x hp).symm.trans he⟩
  · rintro (⟨x,hx,he⟩|⟨x,hx,he⟩)
    · exact ⟨x,by omega,(hg x hx).trans he⟩
    · exact ⟨x,by omega,(hh x hx).trans he⟩

private lemma mono_of_agree {f g : V → Bool} (h : MonoOn G g)
    (a : ∀ x, 0 < deg G x → f x = g x) : MonoOn G f := by
  intro e he x hx y hy
  rw [a x (deg_pos.mpr ⟨e,he,hx⟩),a y (deg_pos.mpr ⟨e,he,hy⟩),h e he x hx y hy]

/-- At every intersection both graphs have degree one. Every degree-one
end of the union is exposed. These conditions will follow from the
degree check and interior disjointness. -/
theorem sig_union {B : Finset V} (hd : Disjoint G H)
    (meet : ∀ x, 0 < deg G x → 0 < deg H x → deg G x = 1 ∧ deg H x = 1)
    (ends : ∀ x, deg (G ∪ H) x = 1 → x ∈ B) :
    sig (G ∪ H) B = fuse (sig G B) (sig H B) := by
  have eq (x) : face G B x + face H B x = 1 ↔ deg (G ∪ H) x = 1 := by
    change (face G B + face H B) x = 1 ↔ _
    rw [← face_union hd]
    unfold face
    split <;> grind
  unfold sig fuse
  congr 1
  · exact face_union hd B
  funext f r s
  apply propext
  constructor
  · rintro ⟨g,hg,hf,hr,hs⟩
    refine ⟨g,Seen G g true,Seen G g false,Seen H g true,Seen H g false,
      ⟨g,fun e he => hg e (mem_union_left _ he),fun _ _ => rfl,Iff.rfl,Iff.rfl⟩,
      ⟨g,fun e he => hg e (mem_union_right _ he),fun _ _ => rfl,Iff.rfl,Iff.rfl⟩,
      fun x h => hf x ((eq x).mp h),hr.trans ?_,hs.trans ?_⟩ <;>
      exact seen_union hd (fun _ _ => rfl) (fun _ _ => rfl) _
  · rintro ⟨g,u,v,w,z,⟨p,hp,ap,up,vp⟩,⟨q,hq,aq,wq,zq⟩,hf,hr,hs⟩
    let m := fun x => if 0 < deg G x then p x else q x
    have mp : ∀ x, 0 < deg G x → m x = p x := fun x h => ite_eq_left h
    have mq : ∀ x, 0 < deg H x → m x = q x := by
      intro x h
      unfold m
      split
      · rename_i h'
        obtain ⟨a,b⟩ := meet x h' h
        exact (ap x a).symm.trans (aq x b)
      · rfl
    refine ⟨m,?_,?_,?_,?_⟩
    · intro e he
      rcases mem_union.mp he with h|h
      · exact mono_of_agree hp mp e h
      · exact mono_of_agree hq mq e h
    · intro x hx
      rw [hf x ((eq x).mpr hx)]
      rw [deg_union hd] at hx
      by_cases h : 0 < deg G x
      · exact (ap x (by omega)).trans (mp x h).symm
      · exact (aq x (by omega)).trans (mq x (by omega)).symm
    · rw [seen_union hd mp mq,← up,← wq]
      exact hr
    · rw [seen_union hd mp mq,← vp,← zq]
      exact hs

end Sheehan
