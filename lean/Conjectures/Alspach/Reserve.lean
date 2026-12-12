import Conjectures.Alspach.Augment

/-! Completing a matching with a reserve of vertices. Also gives the
unconditional easy end of the range of orders. -/

open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {I V : Type*} [Fintype I] [Fintype V] {e : I → V → V → Prop}
    {W U : Finset V} {p : V → I} {t a b f : ℕ}


/-- The full rainbow matching conclusion: a pairwise disjoint family
of edges indexed by *all* factors. -/
def Rainbow (e : I → V → V → Prop) :=
  ∃ x y : I → V, (∀ i, e i (x i) (y i)) ∧
    ∀ i j, i ≠ j → Disjoint ({x i,y i} : Finset V) {x j,y j}

lemma Pack.rainbow (pack : Pack e univ univ) :
    Rainbow e := by
  obtain ⟨p,h⟩ := pack
  have aux (i : I) : ∃ x y, e i x y ∧ p x = i ∧ p y = i := by
    obtain ⟨x,_,y,_,rest⟩ := h i (mem_univ i)
    exact ⟨x,y,rest⟩
  choose x y w using aux
  have lab (i : I) (v : V) (hv : v ∈ ({x i,y i} : Finset V)) : p v = i := by
    rw [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact (w i).2.1
    · exact (w i).2.2
  exact ⟨x,y,fun i => (w i).1,fun i j ne =>
    disjoint_left.mpr fun v hi hj => ne ((lab i v hi).symm.trans (lab j v hj))⟩

omit [Fintype I] [Fintype V] in
lemma greedy {S : Finset I} {B : Finset V}
    (avail : ∀ i ∈ S, ∀ T ⊆ B, #T < 2*#S → ∃ x ∈ B \ T, ∃ y ∈ B \ T, e i x y)
    (p : V → I) : Pack e S B := by
  induction S using Finset.induction_on with
  | empty => exact ⟨p,by simp⟩
  | @insert i S ni ih =>
    rw [card_insert_of_notMem ni] at avail
    have prior := ih fun j hj T ts ct => avail j (mem_insert_of_mem hj) T ts (by omega)
    obtain ⟨T,ts,ct,pr⟩ := prior.small
    obtain ⟨x,hx,y,hy,edge⟩ := avail i (mem_insert_self ..) T ts (by omega)
    obtain ⟨xb,nx⟩ := mem_sdiff.mp hx
    obtain ⟨yb,ny⟩ := mem_sdiff.mp hy
    have dis : Disjoint {x,y} T := by simp [disjoint_insert_left,nx,ny]
    have pack := (single edge).union pr dis
    rw [singleton_union] at pack
    exact pack.mono (union_subset (by simp [insert_subset_iff,xb,yb]) ts)

theorem large (h : Factors e) (hI : 0 < Fintype.card I)
    (hn : 4 * Fintype.card I ≤ Fintype.card V) : Rainbow e := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hI
  apply Pack.rainbow
  refine greedy ?_ (fun _ => i)
  intro j hj T ts ct
  apply h.cross
  rw [card_sdiff_of_subset ts,card_univ]
  rw [card_univ] at ct
  omega

end Alspach
