import Conjectures.TuzaFive.Shape

/-! ## Distinct free palettes at nonadjacent leaves -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

def palette (G : Ed V) (S : Finset V) (e : Sym2 V) :=
  by classical exact S.filter (fun i => ∀ x ∈ e, s(x,i) ∈ G)

@[simp] theorem mem_palette {i : V} :
    i ∈ palette G S s(x,y) ↔ i ∈ A G S x ∩ A G S y := by
  simp [palette,Sym2.mem_iff]
  tauto

theorem leaf_free (_c : Paint G S D f) (one : q D x = 1) (e : s(x,y) ∈ D) :
    free G S D f x = (A G S x).erase (f s(x,y)) := by
  have eq : nb D x = {y} := eq_of_subset_of_card_le
    (fun i hi => mem_singleton.mpr (card_le_one.mp one.le i hi y (mem_nb.mpr e)))
    (by rw [card_singleton];exact one.ge)
  ext a
  simp [free,used,eq]
  tauto

theorem erase_diff {V : Type*} [DecidableEq V] (L A B : Finset V)
    (t : 3 ≤ #L) (s : L ⊆ B) (x : V) :
    ∃ y ∈ L, y ≠ x ∧ B.erase y ≠ A := by
  have n : 1 < #(L.erase x) := by
    by_cases h : x ∈ L
    · rw [card_erase_of_mem h];omega
    rw [erase_eq_of_notMem h];omega
  obtain ⟨i,p,j,q,ne⟩ := one_lt_card.mp n
  obtain ⟨ix,il⟩ := mem_erase.mp p
  obtain ⟨jx,jl⟩ := mem_erase.mp q
  by_cases k : B.erase i = A
  · refine ⟨j,jl,jx,?_⟩
    intro w
    have e : i ∈ B.erase i := (w.trans k.symm) ▸ mem_erase.mpr ⟨ne,s il⟩
    exact notMem_erase _ _ e
  exact ⟨i,il,ix,k⟩

theorem Split.color3 (p : Split G S T) (b : Two (J G T)) (m : #(J G T) = 3)
    (hx : q (J G T) x = 1) (hy : q (J G T) y = 1) (xy : x ≠ y) (miss : s(x,y) ∉ J G T) :
    ∃ f, Paint G S (J G T) f ∧ free G S (J G T) f x ≠ free G S (J G T) f y := by
  let D := J G T
  let L := palette G S
  have t (e) (k : e ∈ D) : 3 ≤ #(L e) := by
    induction e using Sym2.ind with
    | _ i j =>
      have eq : L s(i,j) = A G S i ∩ A G S j := by ext;simp [L]
      rw [eq]; exact p.lists b k
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < #(nb D x) from lt_of_lt_of_le (by decide : 0 < 1) hx.ge)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(nb D y) from lt_of_lt_of_le (by decide : 0 < 1) hy.ge)
  have a := mem_nb.mp hu
  have d := mem_nb.mp hv
  have ne : s(x,u) ≠ s(y,v) := by
    intro k
    rcases Sym2.eq_iff.mp k with e|e
    · exact xy e.1
    exact miss (e.2 ▸ a)
  obtain ⟨i,il⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (t _ a))
  obtain ⟨j,jl,ji,diff⟩ := erase_diff _ ((A G S x).erase i) (A G S y) (t _ d)
    (fun _ k => (mem_inter.mp (mem_palette.mp k)).1) i
  have sub : ({s(x,u),s(y,v)} : Ed V) ⊆ D := insert_subset a (singleton_subset_iff.mpr d)
  obtain ⟨e,he⟩ := card_eq_one.mp (show #(D \ {s(x,u),s(y,v)}) = 1 by
    rw [card_sdiff_of_subset sub,card_pair ne]; change #D = 3 at m;omega)
  have he' : e ∈ D \ {s(x,u),s(y,v)} := by rw [he];simp
  obtain ⟨ed,ee⟩ := mem_sdiff.mp he'
  have no : ¬ L e ⊆ {i,j} := fun h =>
    (by decide : ¬3 ≤ 2) ((t _ ed).trans ((card_le_card h).trans card_le_two))
  obtain ⟨k,kl,other⟩ := not_subset.mp no
  let f := fun z => if z = s(x,u) then i else if z = s(y,v) then j else k
  have fe : f e = k := by simp at ee; simp [f,ee]
  have fi : f s(x,u) = i := by simp [f]
  have fj : f s(y,v) = j := by simp [f,ne.symm]
  have split (z) (h : z ∈ D) : z = s(x,u) ∨ z = s(y,v) ∨ z = e := by
    by_cases hz : z ∈ ({s(x,u),s(y,v)} : Ed V)
    · simp at hz; tauto
    exact .inr (.inr (mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨h,hz⟩ : z ∈ ({e} : Ed V))))
  have listed (z) (h : z ∈ D) : f z ∈ L z := by
    rcases split z h with rfl|rfl|rfl <;> simp only [fi,fj,fe] <;> assumption
  have c : Paint G S D f := by
    refine ⟨fun i j h => (mem_inter.mp (mem_palette.mp (listed _ h))).1,?_⟩
    intro a b d ab ad eq
    have := split _ ab
    have := split _ ad
    simp only [mem_insert,mem_singleton] at other
    apply Sym2.congr_right.mp (show s(a,b) = s(a,d) from by grind only)
  refine ⟨f,c,?_⟩
  rw [leaf_free c hx a,leaf_free c hy d,fi,fj]
  exact diff.symm
end
end TuzaFive

