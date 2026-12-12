import Conjectures.TuzaFive.Paint3
import Conjectures.TuzaFive.Fan

/-! ## Excluding three bipartite edges -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

theorem Split.noThree (p : Split G S T) (b : Two (J G T)) (m : #(J G T) = 3) : False := by
  let D := J G T
  have a : ∀ i ∈ T, 1 ≤ q D i := by
    intro i hi
    by_contra! h
    have := p.isolate b hi (by exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))
    omega
  obtain ⟨i,j,h,k,u,w,ne,miss⟩ := two_leaf (show On D T from inside_on _ _) b m a
  obtain ⟨f,c,diff⟩ := p.color3 b m u w ne miss
  obtain ⟨s,t⟩ := p.free_leaf (Subset.refl _) c h u.le u
  obtain ⟨s',t'⟩ := p.free_leaf (Subset.refl _) c k w.le w
  have lim := twoBonus (U := free G S (J G T) f i) (W := free G S (J G T) f j) (p.simple.mono (inside_sub G S)) (inside_on G S) p.five
    (disjoint_right.mp p.sep h) (disjoint_right.mp p.sep k) ne
    (sdiff_subset.trans inter_subset_right) (sdiff_subset.trans inter_subset_right) diff s s' t t'
  have := p.pair_pack (Subset.refl _) c h k
  have := p.bad
  have := p.le
  omega

theorem Split.little (p : Split G S T) (b : Two (J G T)) :
    #T ≤ 4 ∨ (#(J G T) = 1 ∧ ∃ x ∈ T, q (J G T) x = 0) := by
  by_cases hi : 4 ≤ #(J G T)
  · exact .inl (p.shape b hi).1.le
  have ne : #(J G T) ≠ 3 := p.noThree b
  have low : #(J G T) ≤ 2 := by omega
  by_cases iso : ∃ x ∈ T, q (J G T) x = 0
  · obtain ⟨x,hx,z⟩ := iso
    have k := p.isolate b hx z
    by_cases h : #(J G T) = 1
    · exact .inr ⟨h,x,hx,z⟩
    left
    have bound := p.few k
    by_contra! bad
    have eq : #T = 5 := by omega
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #S by rw [p.five];decide)
    have all (y) (hy : y ∈ T) : nb G y = S := by
      apply p.iso hy
      rw [q,card_eq_zero.mp (show #(J G T) = 0 by omega)]
      simp [nb]
    have sub : T ⊆ nb G i := fun j hj => mem_nb.mpr (rev (mem_nb.mp (by rw [all _ hj];exact hi)))
    have ind : Indep G T := by
      intro j hj l hl e
      exact disjoint_left.mp p.sep (by rw [← all j hj];exact mem_nb.mpr e) hl
    have hh := p.indep sub ind (card_pos.mp (by omega))
    have n : #(nb G i) ≤ #(S ∪ T) := card_le_card (fun _ m => (p.ends.ends (mem_nb.mp m)).2)
    have := card_union_le S T
    have := p.five
    omega
  push Not at iso
  left
  by_contra! hn
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #T by omega)
  obtain ⟨U,u,_,g⟩ := ex_side (show On (J G T) T from inside_on _ _) b x
  have := side_bounds (show On (J G T) T from inside_on _ _) g u (k := 1)
    (fun i h => by have := iso i h;omega)
  omega

end
end TuzaFive
