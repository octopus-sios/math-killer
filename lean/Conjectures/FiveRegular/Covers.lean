import Conjectures.FiveRegular.Matchings
import Conjectures.FiveRegular.Binary
import Conjectures.FiveRegular.Ternary
import Conjectures.FiveRegular.Quintic
import Conjectures.FiveRegular.Seven

/-!
The cover theorem for arbitrary ordered Petersen matching pairs.
The choice of signed edge names depends only on the two matchings;
all edge voltages, including those on parallel copies, are independent.
-/

namespace FiveRegular.Voltage

open Cyclic (Vert Edge)

theorem canonical (r : Bool) (p : ℕ) [NeZero p] (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7)
    (d : ℕ) (s : Edge → Fin d → ZMod p) (h : (lift (base r) s).Connected 5) :
    (lift (base r) s).Colorable := by
  rcases hp with rfl|rfl|rfl|rfl
  · exact Binary.cover d r s h
  · exact Ternary.cover d r s h
  · exact Quinary.five d r s h
  · exact Sept.cover d r s h

/-- Name vertices by the chosen Petersen symmetry. The edges retain
their indices, with the orientations transported from the standard base. -/
def named (m n : Edge → Bool) (r : Bool) (g : Move) (h : Presents m n r g) : Graph Vert Edge where
  src e := g.vertex ((base r).src e)
  dst e := g.vertex ((base r).dst e)
  loopless e he := (base r).loopless e (h.2.1 _ _ he)

/-- Vertex renaming preserves all cuts (including multiplicities)
and all incident color lists. -/
private theorem rename {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G H : Graph V E) (f : V → V) (hf : Function.Injective f)
    (hs : ∀ e, H.src e = f (G.src e)) (ht : ∀ e, H.dst e = f (G.dst e))
    (h : G.Connected 5 → G.Colorable) (hh : H.Connected 5) : H.Colorable := by
  have hc : G.Connected 5 := by
    intro s hn hp
    have mem (x : V) : f x ∈ s.image f ↔ x ∈ s := by
      constructor
      · intro h
        obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
        exact hf he ▸ hy
      · exact fun h => Finset.mem_image_of_mem f h
    have ne : s.image f ≠ Finset.univ := by
      intro he
      apply hp
      exact Finset.eq_univ_of_forall (fun x => (mem x).mp (he.symm ▸ Finset.mem_univ _))
    have cut : H.cut (s.image f) = G.cut s := by
      ext e
      simp only [Graph.mem_cut,hs,ht,mem]
    rw [← cut]
    exact hh _ (hn.image _) ne
  obtain ⟨c,hc⟩ := h hc
  refine ⟨c,fun v _ => ?_⟩
  obtain ⟨u,rfl⟩ := Finite.surjective_of_injective hf v
  have star : H.star (f u) = G.star u := by
    ext e
    simp only [Graph.mem_star,hs,ht,hf.eq_iff]
  rw [star]
  exact hc u (Finset.mem_univ _)

/-- For every pair M,N of Petersen perfect matchings we can label P
and the added copies as in 'base'. For that naming and *every*
assignment over the stated groups, edge connectivity five implies
five disjoint perfect matchings. -/
theorem covers (m n : Edge → Bool) (hm : Perfect m) (hn : Perfect n) :
    ∃ (r : Bool) (g : Move) (h : Presents m n r g),
      ∀ (p : ℕ) [NeZero p], (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) →
      ∀ (d : ℕ) (s : Edge → Fin d → ZMod p),
      (lift (named m n r g h) s).Connected 5 → (lift (named m n r g h) s).Colorable := by
  obtain ⟨r,g,h⟩ := standard m n hm hn
  refine ⟨r,g,h,?_⟩
  intro p _ hp d s
  refine rename (lift (base r) s) (lift (named m n r g h) s) (fun z => (g.vertex z.1,z.2)) ?_ (fun _ => rfl)
    (fun _ => rfl) (canonical r p hp d s)
  rintro ⟨u,i⟩ ⟨v,j⟩ hij
  change (g.vertex u,i) = (g.vertex v,j) at hij
  rw [Prod.mk.injEq] at hij ⊢
  exact ⟨h.2.1 _ _ hij.1,hij.2⟩

end FiveRegular.Voltage
