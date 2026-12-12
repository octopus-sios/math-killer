import Conjectures.Alspach.Triples
import Conjectures.Alspach.Packing
import Conjectures.Alspach.Completion

/-! Reading the auxiliary packing as an ordinary rainbow matching. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {I V : Type*} [Fintype I] [Fintype V] {e : I → V → V → Prop} {W : Finset V}
    {i : I} {x y : V} {E : Finset (I ⊕ V)}


local instance (priority := 2000) : DecidableEq (I ⊕ V) := Classical.typeDecidableEq _

def rect (D : Finset (Finset (I ⊕ V))) (U : Finset V) (Y : Finset I) :=
  D.filter fun F => ∃ v ∈ U, ∃ i ∈ Y, Sum.inr v ∈ F ∧ Sum.inl i ∈ F

variable {D : Finset (Finset (I ⊕ V))}

structure Realizes (D : Finset (Finset (I ⊕ V))) (B : Finset V) (p : V → I) : Prop where
  inside : ∀ F ∈ D, ∀ x, Sum.inr x ∈ F → x ∈ B ∧ Sum.inl (p x) ∈ F
  outside : ∀ x ∈ B, ∃ F ∈ D, Sum.inr x ∈ F

lemma realize [Nonempty I] (sub : D ⊆ triples e W)
    (dis : ∀ E ∈ D, ∀ F ∈ D, E ≠ F → Disjoint E F) :
    ∃ B : Finset V, ∃ p, Realizes D B p := by
  let B := univ.filter fun x => ∃ F ∈ D, Sum.inr x ∈ F
  have ex (x : V) (hx : x ∈ B) :
      ∃ i, ∀ F ∈ D, Sum.inr x ∈ F → Sum.inl i ∈ F := by
    obtain ⟨_,F,fd,xf⟩ := mem_filter.mp hx
    obtain ⟨i,u,v,_,_,_,rfl⟩ := tri_iff.mp (sub fd)
    refine ⟨i,fun E ed xe => ?_⟩
    have eq : E = triple i u v :=
      Classical.byContradiction fun ne => disjoint_left.mp (dis E ed _ fd ne) xe xf
    simp [eq,triple]
  choose! p hp using ex
  exact ⟨B,p,fun F fd x xf => by
    have hx : x ∈ B := mem_filter.mpr ⟨mem_univ _,F,fd,xf⟩
    exact ⟨hx,hp x hx F fd xf⟩,fun x hx => (mem_filter.mp hx).2⟩

lemma read_match [Nonempty I] (h : Factors e) (sub : D ⊆ triples e W)
    (dis : ∀ E ∈ D, ∀ F ∈ D, E ≠ F → Disjoint E F) :
    ∃ B ⊆ W, ∃ p : V → I, Active e B p ∧ #D ≤ #(B.image p) ∧
      ∀ U Y, #(rect D U Y) ≤ #(hits B p U Y) := by
  obtain ⟨B,p,r⟩ := realize sub dis
  have linked (x : V) (hx : x ∈ B) :
      ∃ y ∈ B, x ∈ W ∧ p y = p x ∧ e (p x) x y ∧ triple (p x) x y ∈ D := by
    obtain ⟨F,fd,xf⟩ := r.outside x hx
    obtain ⟨i,y,xw,_,ey,rfl⟩ := at_point h (sub fd) xf
    have eq := (r.inside _ fd x xf).2
    simp [triple] at eq
    subst i
    obtain ⟨yb,py⟩ := r.inside _ fd y (by simp [triple])
    exact ⟨y,yb,xw,by simpa [triple] using py,ey,fd⟩
  have act : Active e B p := by
    refine ⟨fun x hx => ?_,fun i => ?_⟩
    · obtain ⟨y,yb,_,py,ey,_⟩ := linked _ hx
      exact ⟨y,yb,py,ey⟩
    by_cases occ : ∃ x ∈ B, p x = i
    · obtain ⟨x,xb,rfl⟩ := occ
      obtain ⟨y,yb,_,py,ey,fd⟩ := linked _ xb
      apply le_trans _ (show #({x,y} : Finset V) ≤ 2 by simp [show x ≠ y by
        rintro rfl; exact h.loop _ _ ey])
      apply card_le_card
      intro z hz
      obtain ⟨zb,eq⟩ := mem_filter.mp hz
      obtain ⟨F,f,xf⟩ := r.outside z zb
      have pf := (r.inside F f z xf).2
      rw [eq] at pf
      have : F = triple (p x) x y := Classical.byContradiction fun ne =>
        disjoint_left.mp (dis F f _ fd ne) pf (by simp [triple])
      simpa [this,triple] using xf
    · have eq : (B.filter fun x => p x = i) = ∅ :=
        eq_empty_of_forall_notMem fun x hx => occ ⟨x,mem_filter.mp hx⟩
      simp [eq]
  refine ⟨B,fun x hx => (linked _ hx).choose_spec.2.1,p,act,?_,?_⟩
  · have row (F) (hf : F ∈ D) : ∃ i ∈ B.image p, Sum.inl i ∈ F := by
      obtain ⟨i,x,y,_,_,_,rfl⟩ := tri_iff.mp (sub hf)
      obtain ⟨xb,pf⟩ := r.inside _ hf x (by simp [triple])
      exact ⟨p x,mem_image_of_mem p xb,pf⟩
    choose! f hf pf using row
    exact card_le_card_of_injOn f hf fun F hF G hG eq =>
      Classical.byContradiction fun ne =>
        disjoint_left.mp (dis F hF G hG ne) (pf F hF) (eq.symm ▸ pf G hG)
  · intro U Y
    by_cases nv : Nonempty V
    · have col (F) (hf : F ∈ rect D U Y) : ∃ x ∈ hits B p U Y, Sum.inr x ∈ F := by
        obtain ⟨fd,x,xu,i,iy,xf,if'⟩ := mem_filter.mp hf
        obtain ⟨xb,px⟩ := r.inside F fd x xf
        obtain ⟨j,u,v,_,_,_,rfl⟩ := tri_iff.mp (sub fd)
        simp [triple] at px if'
        exact ⟨x,mem_filter.mpr ⟨xb,xu,by rw [px,← if']; exact iy⟩,xf⟩
      choose! f hf pf using col
      refine card_le_card_of_injOn f hf ?_
      intro F hF G hG eq
      by_contra ne
      apply disjoint_left.mp (dis F (mem_filter.mp hF).1 G (mem_filter.mp hG).1 ne) (pf F hF)
      rw [eq]
      exact pf G hG
    · rw [show rect D U Y = ∅ from eq_empty_of_forall_notMem
        fun _ hf => nv ⟨(mem_filter.mp hf).2.choose⟩,card_empty]
      exact Nat.zero_le _

end Alspach
