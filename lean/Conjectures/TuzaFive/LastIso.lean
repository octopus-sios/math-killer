import Conjectures.TuzaFive.Fano

/-! ## Finishing the isolate case -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

theorem tiny_cover (s : Simple G) (o : On G U) (t : #U = 6) : cv G ≤ 6 := by
  obtain ⟨A,a,n⟩ := le_card_iff_exists_subset_card.mp (show 3 ≤ #U by omega)
  have m := card_sdiff_add_card_eq_card a
  have up (Y : Finset V) (size : #Y = 3) : #(inside G Y) ≤ 3 := by
    have := bound (s.mono (inside_sub G Y)) (inside_on G Y)
    rw [size] at this
    norm_num [Nat.choose] at this
    omega
  apply le_trans _ (Nat.add_le_add (up A n) (up (U \ A) (by omega)))
  apply le_trans _ (card_union_le _ _)
  apply cover
  intro i j k ij ik jk
  have t := (o.ends ij).1
  have u := (o.ends ij).2
  have v := (o.ends ik).2
  simp only [mem_union,mem_inside,mem_sdiff,ij,ik,jk,t,u,v]
  tauto

theorem Split.last_iso (p : Split G S T) (hi : x ∈ T) (h : q (J G T) x = 0)
    (b : Two (J G T)) : False := by
  let D := J G T
  have low : #D ≤ 1 := p.isolate b hi h
  obtain ⟨f,c⟩ := p.small_paint b (low.trans (by decide))
  have eq := p.iso hi h
  have emp : nb D x = ∅ := card_eq_zero.mp h
  have full : free G S D f x = S := by simp [free,A,eq,used,emp]
  have four := p.toCritical.oct ((congrArg card eq).trans p.five) eq
  have add := p.extra (Subset.refl _) c hi
  change #D + pk (inside G S ∪ star x (free G S D f x)) ≤ pk G at add
  rw [full] at add
  have bad := p.bad
  let F := inside G S
  have n : cv G ≤ #F + #D := p.le
  have high : #F ≤ 10 := ten (p.simple.mono (inside_sub _ _)) (inside_on _ _) p.five
  by_cases sm : #T ≤ 1
  · have := card_pos.mpr (show T.Nonempty from ⟨_,hi⟩)
    have hc := tiny_cover p.simple p.ends (by rw [card_union_of_disjoint p.sep,p.five]; omega)
    omega
  obtain ⟨y,r⟩ := card_pos.mp (show 0 < #(T.erase x) by rw [card_erase_of_mem hi];omega)
  obtain ⟨yx,ht⟩ := mem_erase.mp r
  have qy : q D y ≤ #D := (hub_card _ _).symm.le.trans (card_le_card (hub_sub _ _))
  let W := free G S D f y
  have num : #W + 2 * #D ≥ 5 := by
    have a := p.degree (p.live y ht)
    have e : #(A G S y) + q D y = #(nb G y) := p.d ht
    have t : #(used D f y) ≤ q D y := card_image_le
    have := (card_le_card (show A G S y ∩ used D f y ⊆ used D f y from inter_subset_right)).trans t
    have := card_sdiff_add_card_inter (A G S y) (used D f y)
    unfold W free;omega
  have ws : W ⊆ S := sdiff_subset.trans inter_subset_right
  have exists_z : ∃ z ∈ S, #(S.erase z \ W) ≤ #D := by
    by_cases sub : S ⊆ W
    · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #S by rw [p.five];decide)
      exact ⟨_,hz,by rw [sdiff_eq_empty_iff_subset.mpr ((erase_subset z S).trans sub)];simp⟩
    obtain ⟨z,hz,nz⟩ := not_subset.mp sub
    refine ⟨_,hz,?_⟩
    have sw : W ⊆ S.erase z := fun i hw => mem_erase.mpr ⟨fun e => nz (e ▸ hw),ws hw⟩
    rw [card_sdiff_of_subset sw,card_erase_of_mem hz,p.five]
    omega
  obtain ⟨z,hz,k⟩ := exists_z
  have l := fano_loss (U := S) (W := W) (p.simple.mono (inside_sub G S)) (inside_on G S)
    p.five (disjoint_right.mp p.sep hi) (disjoint_right.mp p.sep ht) yx.symm hz (erase_subset _ _)
  have a : #D + pk (fan (fan F x (free G S D f x)) y W) ≤ pk G := p.pair_pack (Subset.refl _) c hi ht
  rw [full] at a
  unfold F at n high a
  unfold fan at l a
  omega

end
end TuzaFive
