import Conjectures.TuzaFive.LastIso

/-! ## Small remainders in minimum degree six -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

def Near (F : Ed V) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → s(x,y) ∉ F → s(x,z) ∈ F

theorem matching_bound (s : Simple F) (o : On F S)
    (h : ∀ i j k, s(i,j) ∈ F → s(i,k) ∈ F → j = k) : 2 * #F ≤ #S := by
  induction F using Finset.strongInductionOn generalizing S with
  | _ F ih =>
    by_cases n : 0 < #F
    case neg => omega
    obtain ⟨x,y,e⟩ := edge_of_pos n
    have sub : ({x,y} : Finset V) ⊆ S := insert_subset (o.ends e).1 (singleton_subset_iff.mpr (o.ends e).2)
    have small : On (F.erase s(x,y)) (S \ {x,y}) := by
      intro i k
      induction i using Sym2.ind with
      | _ a b =>
        obtain ⟨ne,ab⟩ := mem_erase.mp k
        have no (i j) (p : s(i,j) ∈ F) (t : s(i,j) ≠ s(x,y)) : i ∉ ({x,y} : Finset V) := by
          intro r
          rcases mem_insert.mp r with eq|eq
          · subst i;exact t (Sym2.congr_right.mpr (h _ _ _ p e))
          obtain rfl := mem_singleton.mp eq
          exact t ((Sym2.congr_right.mpr (h _ _ _ p (rev e))).trans Sym2.eq_swap)
        exact mk_sym.mpr ⟨mem_sdiff.mpr ⟨(o.ends ab).1,no _ _ ab ne⟩,
          mem_sdiff.mpr ⟨(o.ends ab).2,no _ _ (rev ab) (fun k => ne (Sym2.eq_swap.trans k))⟩⟩
    have := ih _ (erase_ssubset e) (s.mono (erase_subset _ _)) small
      (fun i j k a b => h i j k (mem_erase.mp a).2 (mem_erase.mp b).2)
    have eq := card_sdiff_add_card_eq_card sub
    rw [card_pair (s.ne e)] at eq
    have := card_erase_add_one e
    omega

theorem Near.lower (s : Simple F) (o : On F S) (five : #S = 5) (near : Near F S) :
    8 ≤ #F := by
  have a : Simple (complete S \ F) := by simp [Simple]
  have b : On (complete S \ F) S := sdiff_subset.trans sdiff_subset
  have lim := matching_bound a b (by
    intro i j k ij ik
    obtain ⟨e,ne⟩ := mem_sdiff.mp ij
    obtain ⟨d,nd⟩ := mem_sdiff.mp ik
    obtain ⟨si,sj,u⟩ := mem_complete.mp e
    obtain ⟨_,sk,v⟩ := mem_complete.mp d
    by_contra n
    exact nd (near _ si _ sj _ sk u v n ne))
  have eq := card_sdiff_add_card_eq_card (sub_complete s o)
  rw [ten_edges five] at eq
  omega

theorem Split.leaf_dense (p : Split G S T) (dense : Dense G)
    (hx : x ∈ T) (one : q (J G T) x = 1) :
    A G S x = S ∧ 8 ≤ #(inside G S) := by
  have d := p.d hx
  have a := dense.2 x (mem_active.mpr (p.live x hx))
  have t := p.five
  have sub : A G S x ⊆ S := inter_subset_right
  have := card_le_card sub
  have six : #(nb G x) = 6 := by omega
  have eq := eq_of_subset_of_card_le sub (by omega)
  have ss : S ⊆ nb G x := eq ▸ (show A G S x ⊆ nb G x from inter_subset_left)
  refine ⟨eq,Near.lower (p.simple.mono (inside_sub _ _)) (inside_on G S) t ?_⟩
  intro i hi j hj k hk ij ik jk miss
  exact mem_inside.mpr ⟨p.six dense six (ss hi) (ss hj) (ss hk) ij ik jk
    (fun e => miss (mem_inside.mpr ⟨e,hi,hj⟩)),hi,hk⟩

theorem Split.full_leaf (p : Split G S T) (dense : Dense G)
    (c : Paint G S (J G T) f) (hx : x ∈ T) (one : q (J G T) x = 1) :
    ∃ z ∈ S, free G S (J G T) f x = S.erase z := by
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 1) one.ge)
  have e := mem_nb.mp hi
  exact ⟨_,(mem_A.mp (c.1 _ _ e)).2,by rw [leaf_free c one e,(p.leaf_dense dense hx one).1]⟩

theorem Split.dense_low (p : Split G S T) (dense : Dense G) (b : Two (J G T))
    (h : ∀ x ∈ T, 1 ≤ q (J G T) x) (t : T.Nonempty)
    (low : #(J G T) ≤ 2) : False := by
  let D := J G T
  have d : On D T := inside_on _ _
  obtain ⟨x,xt⟩ := t
  obtain ⟨U,u,p',g⟩ := ex_side d b x
  have l := side_bounds d g u h
  have n : #D ≤ 2 := low
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 1) (h _ xt))
  have e := mem_nb.mp hy
  have yt := (d.ends e).2
  have ny := (g _ _ e).mp (p' xt)
  have oneU : 0 < #U := card_pos.mpr ⟨_,p' xt⟩
  have oneW : 0 < #(T \ U) := card_pos.mpr ⟨_,mem_sdiff.mpr ⟨yt,ny⟩⟩
  have eq := card_sdiff_add_card_eq_card u
  have bound : 2 ≤ #T := by omega
  have hc : 0 < #D := card_pos.mpr ⟨_,e⟩
  have sm (i) : q D i ≤ #D := (hub_card _ _).symm.le.trans (card_le_card (hub_sub _ _))
  have ex : ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ q D a = 1 ∧ q D b = 1 := by
    by_cases k : #D = 1
    · exact ⟨x,xt,y,yt,by grind only,le_antisymm ((sm x).trans k.le) (h x xt),
        le_antisymm ((sm y).trans k.le) (h y yt)⟩
    have t3 : 3 ≤ #T := by
      by_contra! r
      have := TuzaFive.bound (p.simple.mono (inside_sub G T)) (inside_on G T)
      change #D + #T ≤ _ at this
      rw [show #T = 2 by omega] at this
      norm_num [Nat.choose] at this;omega
    have g' : ∀ i j, s(i,j) ∈ D → (i ∈ T \ U ↔ j ∉ T \ U) := by
      intro i j ij
      have := g i j ij
      simp [(d.ends ij).1,(d.ends ij).2]
      tauto
    obtain ⟨A,a,sz,cut⟩ : ∃ A ⊆ T, #A = 2 ∧ ∀ i j, s(i,j) ∈ D → (i ∈ A ↔ j ∉ A) := by
      by_cases k : #U = 2
      · exact ⟨U,u,k,g⟩
      exact ⟨_,sdiff_subset,by omega,g'⟩
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp sz
    have m := side d cut a
    rw [sum_pair ne] at m
    have it := a (mem_insert_self ..)
    have jt := a (mem_insert_of_mem (mem_singleton_self _))
    have hi : 1 ≤ q D i := h _ it
    have hj : 1 ≤ q D j := h _ jt
    exact ⟨_,it,_,jt,ne,by omega,by omega⟩
  obtain ⟨i,it,j,jt,ne,hi,hj⟩ := ex
  obtain ⟨f,c⟩ := p.small_paint b (low.trans (by decide))
  obtain ⟨z,zs,hz⟩ := p.full_leaf dense c it hi
  obtain ⟨v,vs,hv⟩ := p.full_leaf dense c jt hj
  let F := inside G S
  have eight : 8 ≤ #F := (p.leaf_dense dense it hi).2
  have loss := fano_loss (U := S.erase z) (W := S.erase v)
    (p.simple.mono (inside_sub G S)) (inside_on G S) p.five
    (disjoint_right.mp p.sep it) (disjoint_right.mp p.sep jt) ne zs (Subset.refl _)
  have add := p.pair_pack (Subset.refl _) c it jt
  rw [hz,hv] at add
  have cnt : #(S.erase z \ S.erase v) ≤ 1 := by
    apply card_le_one.mpr
    simp [mem_erase];grind
  have big : #D = 1 → 10 ≤ #F := by
    intro one
    have completeS : complete S ⊆ F := by
      intro e he
      induction e using Sym2.ind with
      | _ a w =>
        obtain ⟨sa,sw,ne⟩ := mem_complete.mp he
        apply mem_inside.mpr
        refine ⟨?_,sa,sw⟩
        by_contra miss
        have ac : a ∈ active G := by
          have sub : S ⊆ nb G i := by
            have := (p.leaf_dense dense it hi).1
            exact this ▸ (show A G S i ⊆ nb G i from inter_subset_left)
          exact mem_active.mpr ⟨i,mem_nb.mpr (rev (mem_nb.mp (sub sa)))⟩
        have sub : insert a (insert w (nb G a)) ⊆ S ∪ T :=
          insert_subset (mem_union_left _ sa) (insert_subset (mem_union_left _ sw)
            (fun _ m => (p.ends.ends (mem_nb.mp m)).2))
        have sz := card_le_card sub
        rw [card_insert_of_notMem (by simp [ne,p.simple.out]),card_insert_of_notMem (by simpa using miss)] at sz
        have := card_union_le S T;have := p.five;have := dense.2 _ ac
        omega
    exact (ten_edges p.five).symm.le.trans (card_le_card completeS)
  have bad := p.bad
  have cv' := p.le
  unfold F at eight big;unfold D at hc n big
  omega

end
end TuzaFive
