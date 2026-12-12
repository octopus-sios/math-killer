import Conjectures.TuzaFive.Shape

/-! ## Packing with spokes at two vertices -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}
variable {W : Finset V}

def fan (F : Ed V) (x : V) (U : Finset V) := F ∪ star x U

theorem Split.pair_pack (p : Split G S T) (sub : D ⊆ J G T) (c : Paint G S D f)
    (_hx : x ∈ T) (_hy : y ∈ T) :
    #D + pk (fan (fan (inside G S) x (free G S D f x)) y (free G S D f y)) ≤ pk G := by
  have a (v) : star v (free G S D f v) ⊆ G :=
    image_subset_iff.mpr (fun _ k => (mem_A.mp (mem_sdiff.mp k).1).1)
  have no (i j v : V) (it : i ∈ T) (jt : j ∈ T) (h : s(i,j) ∈ star v (free G S D f v)) : False := by
    obtain ⟨k,hk,e⟩ := mem_image.mp h
    have := disjoint_left.mp p.sep (mem_A.mp (mem_sdiff.mp hk).1).2
    have := Sym2.eq_iff.mp e
    grind only
  have no' (i j v : V) (it : i ∈ T) (e : s(i,j) ∈ D)
      (k : s(i,f s(i,j)) ∈ star v (free G S D f v)) : False := by
    obtain ⟨w,hw,eq⟩ := mem_image.mp k
    have out := disjoint_left.mp p.sep (mem_A.mp (mem_sdiff.mp hw).1).2
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|u
    · exact (mem_sdiff.mp hw).2 (mem_image_of_mem _ (mem_nb.mpr e))
    grind only
  apply p.packed sub c (union_subset (union_subset (inside_sub _ _) (a _)) (a _))
  · intro i j e k
    obtain ⟨_,it,jt⟩ := mem_J.mp (sub e)
    have l := (mem_union.mp k).resolve_right (no _ _ _ it jt)
    exact disjoint_left.mp p.sep (mem_inside.mp ((mem_union.mp l).resolve_right (no _ _ _ it jt))).2.1 it
  intro i j e k
  have it := (mem_J.mp (sub e)).2.1
  have l := (mem_union.mp k).resolve_right (no' _ _ _ it e)
  exact disjoint_left.mp p.sep (mem_inside.mp ((mem_union.mp l).resolve_right (no' _ _ _ it e))).2.1 it

theorem fan_step (s : Simple F) (o : On F S) (hx : x ∉ S) {e : Sym2 V}
    (he : e ∈ inside F U) :
    1 + pk (F.erase e) ≤ pk (fan F x U) := by
  have a : inside F S = F := inter_eq_left.mpr o
  have := extra_edge s hx (show e ∈ inside (inside F S) U by rw [a];exact he)
  rw [a] at this
  exact this

theorem fan_two (s : Simple F) (o : On F S) (hx : x ∉ S) (hy : y ∉ S) (xy : x ≠ y)
    (us : U ⊆ S) {e g : Sym2 V} (he : e ∈ inside F U) (hg : g ∈ inside F W) (ne : e ≠ g) :
    2 + pk ((F.erase g).erase e) ≤ pk (fan (fan F x U) y W) := by
  have t := inside_sub _ _ he
  have a : On (fan F x U) (insert x S) := by
    apply union_subset
    · exact o.trans (fun _ h => mem_sym2_iff.mpr (fun i k => mem_insert_of_mem (mem_sym2_iff.mp h i k)))
    exact image_subset_iff.mpr (fun i h => mk_sym.mpr ⟨mem_insert_self ..,mem_insert_of_mem (us h)⟩)
  have sf : Simple (fan F x U) := by
    intro i k
    obtain ⟨j,hj,h⟩ := mem_image.mp ((mem_union.mp k).resolve_left (s i))
    have := us hj
    have := Sym2.eq_iff.mp h
    grind only
  have k : g ∈ inside (fan F x U) W := mem_inter.mpr
    ⟨mem_union_left _ (mem_inter.mp hg).1,(mem_inter.mp hg).2⟩
  have step := fan_step sf a (show y ∉ insert x S by simp [xy.symm,hy]) k
  have h := fan_step (s.mono (erase_subset g F)) (o.mono (erase_subset g F)) hx
    (show e ∈ inside (F.erase g) U from mem_inter.mpr ⟨mem_erase.mpr ⟨ne,t⟩,(mem_inter.mp he).2⟩)
  have sub : fan (F.erase g) x U ⊆ (fan F x U).erase g := by
    intro i hi
    rcases mem_union.mp hi with r|r
    · exact mem_erase.mpr ⟨(mem_erase.mp r).1,mem_union_left _ (mem_erase.mp r).2⟩
    refine mem_erase.mpr ⟨fun eq => ?_,mem_union_right _ r⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp r
    exact hx (o.ends (eq.symm ▸ inside_sub F W hg)).1
  have := pk_mono sub
  omega

theorem Split.free_leaf (p : Split G S T) (_sub : D ⊆ J G T) (_c : Paint G S D f)
    (hx : x ∈ T) (h : q D x ≤ 1) (leaf : q (J G T) x = 1) :
    3 ≤ #(free G S D f x) ∧
    (2 ≤ #(inside (inside G S) (free G S D f x)) ∨
      (4 ≤ #(free G S D f x) ∧ #(inside G S) ≤ #(inside (inside G S) (free G S D f x)) + 4)) := by
  let U := free G S D f x
  have us : U ⊆ A G S x := sdiff_subset
  have ss : U ⊆ S := us.trans inter_subset_right
  have n : #(A G S x) ≤ #U + 1 := by
    have := card_sdiff_add_card_inter (A G S x) (used D f x)
    have := (card_le_card (show A G S x ∩ used D f x ⊆ used D f x from inter_subset_right)).trans
      ((card_image_le : #(used D f x) ≤ #(nb D x)).trans h)
    unfold U free;omega
  have := p.d hx
  have := p.degree (p.live x hx)
  have size : 3 ≤ #U := by omega
  refine ⟨size,?_⟩
  by_cases k : 4 ≤ #U
  · exact .inr ⟨k,lose (p.simple.mono (inside_sub _ _)) (inside_on G S) p.five ss k⟩
  have eq : inside (inside G S) U = inside G U := by
    have ns : U.sym2 ⊆ S.sym2 := fun _ h => mem_sym2_iff.mpr (fun i a => ss (mem_sym2_iff.mp h i a))
    unfold inside
    rw [inter_assoc,inter_eq_right.mpr ns]
  exact .inl (eq.symm ▸ p.dense (by omega : #(nb G x) = 5) (us.trans inter_subset_left) size)

theorem sparsePair (s : Simple F) (a : #(U ∩ W) ≤ 2) :
    #(inside F U ∩ inside F W) ≤ 1 := by
  have h : On (inside F U ∩ inside F W) (U ∩ W) := by
    intro e he
    obtain ⟨hu,hw⟩ := mem_inter.mp he
    exact mem_sym2_iff.mpr (fun i k => mem_inter.mpr
      ⟨mem_sym2_iff.mp (mem_inter.mp hu).2 i k,mem_sym2_iff.mp (mem_inter.mp hw).2 i k⟩)
  have b := bound (s.mono (inter_subset_left.trans (inside_sub F U))) h
  interval_cases eq : #(U ∩ W) <;> norm_num only [eq,Nat.choose,Nat.reduceAdd] at b <;> omega


theorem different (s : Simple F) (o : On F S) (five : #S = 5)
    (u : U ⊆ S) (w : W ⊆ S) (v : U ≠ W) (a : 4 ≤ #U) (b : 4 ≤ #W)
    (n : 4 ≤ #F) : 0 < #(inside F U) ∨ 0 < #(inside F W) := by
  by_contra! h
  have wu := card_union_add_card_inter U W
  have low := card_le_card (union_subset u w)
  have size : 3 ≤ #(U ∩ W) := by omega
  have join : U ∪ W = S := by
    by_contra miss
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨union_subset u w,miss⟩)
    have i := card_le_card (show U ∩ W ⊆ U from inter_subset_left)
    have j := card_le_card (show U ∩ W ⊆ W from inter_subset_right)
    apply v
    exact (eq_of_subset_of_card_le inter_subset_left (by omega : #U ≤ #(U ∩ W))).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega))
  have sub : On F (S \ (U ∩ W)) := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨is',js⟩ := o.ends he
      have m : ¬ (i ∈ U ∧ j ∈ U) := fun k =>
        (card_pos.mpr ⟨_,mem_inside.mpr ⟨he,k⟩⟩).not_ge h.1
      have m' : ¬ (i ∈ W ∧ j ∈ W) := fun k =>
        (card_pos.mpr ⟨_,mem_inside.mpr ⟨he,k⟩⟩).not_ge h.2
      rw [← join] at is' js ⊢
      simp only [mk_sym,mem_union,mem_inter,mem_sdiff] at *
      tauto
  have t := bound s sub
  have lt : #(S \ (U ∩ W)) ≤ 2 := by rw [card_sdiff_of_subset (inter_subset_left.trans u)];omega
  interval_cases eq : #(S \ (U ∩ W)) <;> norm_num only [eq,Nat.choose,Nat.reduceAdd] at t <;> omega

theorem twoBonus (s : Simple F) (o : On F S) (five : #S = 5)
    (xS : x ∉ S) (yS : y ∉ S) (xy : x ≠ y)
    (u : U ⊆ S) (w : W ⊆ S) (v : U ≠ W)
    (a : 3 ≤ #U) (b : 3 ≤ #W)
    (i : 2 ≤ #(inside F U) ∨ (4 ≤ #U ∧ #F ≤ #(inside F U) + 4))
    (j : 2 ≤ #(inside F W) ∨ (4 ≤ #W ∧ #F ≤ #(inside F W) + 4)) :
    #F ≤ 2 * pk (fan (fan F x U) y W) + 3 := by
  let K := fan (fan F x U) y W
  have right : fan F y W ⊆ K := union_subset_union subset_union_left (Subset.refl _)
  have left : fan F x U ⊆ K := subset_union_left
  have add (e) (he : e ∈ inside F U) : 1 + pk (F.erase e) ≤ pk K :=
    (fan_step s o xS he).trans (pk_mono left)
  by_cases small : #F ≤ 5
  · by_cases lo : #F ≤ 3
    · omega
    have pos : 0 < #(inside F U) ∨ 0 < #(inside F W) := by
      by_cases ha : 4 ≤ #U
      · by_cases hb : 4 ≤ #W
        · exact different s o five u w v ha hb (by omega)
        omega
      omega
    rcases pos with p|p
    · obtain ⟨e,he⟩ := card_pos.mp p
      have := add _ he
      change #F ≤ 2 * pk K + 3; omega
    obtain ⟨e,he⟩ := card_pos.mp p
    have := (fan_step s o yS he).trans (pk_mono right)
    change #F ≤ 2 * pk K + 3; omega
  obtain ⟨e,he,g,hg,eg⟩ := one_lt_card.mp (show 1 < #(inside F U) by omega)
  have m : #F ≤ 10 := ten s o five
  have drop (a) (ha : a ∈ inside F U) : #(F.erase a) + 1 = #F :=
    card_erase_add_one (inside_sub _ _ ha)
  change #F ≤ 2 * pk K + 3
  by_cases big : 9 ≤ #F
  · have := eight (s.mono (erase_subset e F)) (o.mono (erase_subset e F)) five (by have := drop _ he;omega)
    have := add _ he
    by_cases t : 10 ≤ #F
    · obtain ⟨r,hr,l,hl,ne⟩ := one_lt_card.mp (show 1 < #(inside F W) by omega)
      have ex : ∃ t ∈ inside F W, e ≠ t := by
        by_cases tt : e = r
        · exact ⟨l,hl,by grind only⟩
        exact ⟨r,hr,tt⟩
      obtain ⟨f,hf,ef⟩ := ex
      have z := fan_two s o xS yS xy u he hf ef
      have ds := card_erase_add_one (inside_sub _ _ hf)
      have er := card_erase_add_one (mem_erase.mpr ⟨ef,inside_sub _ _ he⟩)
      have := eight ((s.mono (erase_subset f F)).mono (erase_subset e _))
        ((o.mono (erase_subset f F)).mono (erase_subset e _)) five (by omega)
      change 2 + _ ≤ pk K at z
      omega
    omega
  by_cases mid : #F ≤ 7
  · by_cases sev : 7 ≤ #F
    · have := avoid s o five sev eg
      have := add _ he;have := add _ hg
      omega
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < #(inside F W) by omega)
    have ex : ∃ t ∈ inside F U, t ≠ r := by
      by_cases er : e = r
      · exact ⟨g,hg,by grind only⟩
      exact ⟨e,he,er⟩
    obtain ⟨f,hf,fr⟩ := ex
    have z := fan_two s o xS yS xy u hf hr fr
    change 2 + _ ≤ pk K at z
    omega
  have ex : ∃ r ∈ inside F W, 2 ≤ #((inside F U).erase r) := by
    have z : 2 ≤ #(inside F W) := by omega
    by_cases t : 3 ≤ #(inside F U)
    · obtain ⟨r,hr⟩ := card_pos.mp (show 0 < #(inside F W) by omega)
      refine ⟨r,hr,?_⟩
      by_cases rr : r ∈ inside F U
      · rw [card_erase_of_mem rr];omega
      rw [erase_eq_of_notMem rr];omega
    have no : ¬ inside F W ⊆ inside F U := by
      intro sub
      have wu : #W < 4 := by
        by_contra! h
        have := lose s o five w h
        have := card_le_card sub
        omega
      have uu : #U < 4 := by
        by_contra! h
        have := lose s o five u h
        omega
      have r : #(U ∩ W) ≤ 2 := by
        by_contra! h
        exact v ((eq_of_subset_of_card_le inter_subset_left (show #U ≤ #(U ∩ W) by omega)).symm.trans
          (eq_of_subset_of_card_le inter_subset_right (by omega)))
      have := sparsePair s r
      rw [inter_eq_right.mpr sub] at this
      omega
    obtain ⟨r,hr,out⟩ := not_subset.mp no
    exact ⟨r,hr,by rw [erase_eq_of_notMem out]; omega⟩
  obtain ⟨r,hr,n⟩ := ex
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp n
  have ds := card_erase_add_one (inside_sub _ _ hr)
  have := avoid (s.mono (erase_subset r F)) (o.mono (erase_subset r F)) five (by omega) ne
  have lift (z) (hz : z ∈ (inside F U).erase r) : 2 + pk ((F.erase r).erase z) ≤ pk K :=
    fan_two s o xS yS xy u (mem_erase.mp hz).2 hr (mem_erase.mp hz).1
  have := lift _ hi;have := lift _ hj
  omega
end
end TuzaFive

