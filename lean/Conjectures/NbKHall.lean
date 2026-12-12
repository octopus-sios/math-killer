import Mathlib.Tactic.FinCases
import Conjectures.NbKAssignment
import Conjectures.NbKSmall

/-! A pair of internally disjoint routes as an assignment with two
source rows and two sink columns. Internal vertices have diagonal
(idle) edges. A Hall violation yields a separator of size at most one. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}
variable {s t a b x y : V} {S X Y : Finset V}

namespace Block
namespace Pair
open Assignment

abbrev Core (S : Finset V) (a b : V) := S \ ({a,b} : Finset V)
abbrev Idx (S : Finset V) (a b : V) := ↥(Core S a b) ⊕ Fin 2

def row : Idx S a b → V
  | .inl x => x.val
  | .inr _ => a

def col : Idx S a b → V
  | .inl x => x.val
  | .inr _ => b

theorem interior {z : V} (hz : z ∈ Core S a b) : z ∈ S ∧ z ≠ a ∧ z ≠ b := by
  simpa [Core] using hz

def slots (G : Net V) (S : Finset V) (a b : V) (i : Idx S a b) :=
  univ.filter (fun j : Idx S a b => row i = col j ∨ col j ∈ G.N (row i))

theorem mem_slots (i j : Idx S a b) :
    j ∈ slots G S a b i ↔ row i = col j ∨ col j ∈ G.N (row i) := by simp [slots]

theorem hall (h : Zone G s t S a b) (atc : Atomic G S a b) : Hall (slots G S a b) := by
  intro T
  classical
  let U := T.biUnion (slots G S a b)
  let clones : Finset (Idx S a b) := {Sum.inr 0, Sum.inr 1}
  let D := T \ clones
  have hc : clones.card = 2 := by simp [clones]
  have sub : D ⊆ U := by
    intro i hi
    obtain ⟨hit,hn⟩ := mem_sdiff.mp hi
    cases i with
    | inl z => exact mem_biUnion.mpr ⟨_,hit,(mem_slots _ _).mpr (Or.inl rfl)⟩
    | inr j => fin_cases j <;> simp [clones] at hn
  have le : T.card ≤ D.card + 2 := by
    have hh : T ⊆ D ∪ clones := by
      intro i hi
      by_cases hm : i ∈ clones
      · exact mem_union_right _ hm
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hm⟩)
    exact (card_le_card hh).trans (by have hu := card_union_le D clones; omega)
  by_contra! hlt
  change U.card < T.card at hlt
  have source : ∃ i ∈ T, row i = a := by
    by_contra! hn
    have ht : T ⊆ U := by
      intro i hi
      have hh := hn i hi
      cases i with
      | inr j => exact (hh rfl).elim
      | inl z => exact mem_biUnion.mpr ⟨_,hi,(mem_slots _ _).mpr (Or.inl rfl)⟩
    exact hlt.not_ge (card_le_card ht)
  let E := U \ D
  have he : E.card ≤ 1 := by
    have hd : E.card = U.card - D.card := card_sdiff_of_subset sub
    omega
  let P (x : V) := ∃ i ∈ T, row i = x
  have nb : ¬P b := by
    rintro ⟨i,_,hi⟩
    cases i with
    | inl z => exact (interior z.property).2.2 hi
    | inr j => exact h.ne hi
  have move (u v : V) (hs : v ∈ S) (hu : P u) (hv : v ∈ G.N u) (hn : ¬P v) :
      ∃ j ∈ E, col j = v := by
    obtain ⟨i,hi,rfl⟩ := hu
    have step (j : Idx S a b) (hj : col j = v) : j ∈ E := by
      have hm : j ∈ U := mem_biUnion.mpr ⟨_,hi,(mem_slots _ _).mpr
        (Or.inr (by rwa [hj]))⟩
      refine mem_sdiff.mpr ⟨hm, fun hd => ?_⟩
      obtain ⟨hjt,hjn⟩ := mem_sdiff.mp hd
      cases j with
      | inl z => exact hn ⟨_,hjt,hj⟩
      | inr z => fin_cases z <;> simp [clones] at hjn
    by_cases h1 : v = a
    · exact (hn (h1.symm ▸ source)).elim
    by_cases h2 : v = b
    · have hsub : clones ⊆ E := by
        intro j hj
        simp only [clones, mem_insert,mem_singleton] at hj
        rcases hj with rfl|rfl <;> exact step _ h2.symm
      have := card_le_card hsub
      omega
    have hm : v ∈ Core S a b := by simp [Core,hs,h1,h2]
    exact ⟨Sum.inl ⟨v,hm⟩,step _ rfl,rfl⟩
  have ex : ∃ u v, v ∈ S ∧ P u ∧ v ∈ G.N u ∧ ¬P v := by
    by_contra hn
    exact nb (h.reach P source (fun u _ v hv hev hu =>
      Classical.byContradiction fun hp => hn ⟨u,v,hv,hu,hev,hp⟩))
  obtain ⟨u,v,hv,hu,hev,hvn⟩ := ex
  obtain ⟨j,hj,hje⟩ := move u v hv hu hev hvn
  have va : v ≠ a := fun e => hvn (e.symm ▸ source)
  have vb : v ≠ b := by
    intro eq
    obtain ⟨i,hi,hie⟩ := hu
    have sub' : clones ⊆ U := by
      intro z hz
      have hz' : col z = v := by
        simp only [clones, mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl <;> exact eq.symm
      exact mem_biUnion.mpr ⟨i,hi,(mem_slots _ _).mpr (Or.inr (by rwa [hz',hie]))⟩
    have hsub : clones ⊆ E := fun z hz => mem_sdiff.mpr
      ⟨sub' hz,fun hd => (mem_sdiff.mp hd).2 hz⟩
    have := card_le_card hsub
    omega
  apply nb
  refine atc v hv va vb P source ?_
  intro x _ y hy hxy px
  by_contra hn
  obtain ⟨k,hk,hke⟩ := move x y (mem_erase.mp hy).2 px hxy hn
  have eq := card_le_one.mp he j hj k hk
  exact (mem_erase.mp hy).1 (hke.symm.trans ((congrArg col eq.symm).trans hje))

end Pair
end Block
end Net
end NbK
