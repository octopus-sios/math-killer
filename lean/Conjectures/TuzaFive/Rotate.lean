import Conjectures.TuzaFive.Cycle

/-! ## Moving the exceptional set to a five-vertex link -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

theorem Split.local_lists (p : Split G S T) (h : MaxD (J G T) 2)
    (e : s(x,y) ∈ J G T) :
    2 ≤ #(palette G S s(x,y)) ∧
    (3 ≤ #(palette G S s(x,y)) ∨ 3 ≤ #((J G T).biUnion (palette G S))) := by
  let D := J G T
  have good (i j) (ij : s(i,j) ∈ D) (small : #(A G S i) < 4) :
      2 ≤ #(palette G S s(i,j)) ∧ 3 ≤ #(D.biUnion (palette G S)) := by
    obtain ⟨e,it,jt⟩ := mem_J.mp ij
    have := p.degree (p.live i it)
    have := p.d it
    have := h i
    have d : #(nb G i) = 5 := by omega
    have a : #(A G S i) = 3 := by omega
    have deg : q (J G T) i = 2 := by omega
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < #((nb D i).erase j) by
      rw [card_erase_of_mem (mem_nb.mpr ij),show #(nb D i) = 2 from deg]; decide)
    obtain ⟨kj,hk⟩ := mem_erase.mp hk
    have ik := mem_nb.mp hk
    obtain ⟨g,_,kt⟩ := mem_J.mp ik
    have no (u) (hu : u ∈ A G S i) : u ∉ T :=
      disjoint_left.mp p.sep (mem_A.mp hu).2
    have diff : #(A G S i \ palette G S s(i,j)) ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      obtain ⟨u1,u2⟩ := mem_sdiff.mp hu
      obtain ⟨v1,v2⟩ := mem_sdiff.mp hv
      by_contra ne
      have := no u u1; have := no v v1
      have miss : s(j,u) ∉ G := fun h =>
        u2 (mem_palette.mpr (mem_inter.mpr ⟨u1,mem_A.mpr ⟨h,(mem_A.mp u1).2⟩⟩))
      have jv := p.rich d (mem_inter.mp u1).1 (mem_inter.mp v1).1 (mem_nb.mpr e)
        ne (by grind only) (by grind only) miss
      exact v2 (mem_palette.mpr (mem_inter.mpr ⟨v1,mem_A.mpr ⟨jv,(mem_A.mp v1).2⟩⟩))
    constructor
    · have sub : palette G S s(i,j) ⊆ A G S i :=
        fun _ h => (mem_inter.mp (mem_palette.mp h)).1
      have := card_sdiff_add_card_eq_card sub
      omega
    rw [← a]
    apply card_le_card
    intro u hu
    have := no u hu
    have us := (mem_A.mp hu).2
    by_cases ju : s(j,u) ∈ G
    · exact mem_biUnion.mpr ⟨_,ij,mem_palette.mpr (mem_inter.mpr ⟨hu,mem_A.mpr ⟨ju,us⟩⟩)⟩
    have uk := p.rich d (mem_nb.mpr e) (mem_nb.mpr g) (mem_inter.mp hu).1
      kj.symm (by grind only) (by grind only) (fun h => ju (rev h))
    exact mem_biUnion.mpr ⟨_,ik,mem_palette.mpr (mem_inter.mpr ⟨hu,mem_A.mpr ⟨rev uk,us⟩⟩)⟩
  by_cases a : #(A G S x) < 4
  · have := good _ _ e a;exact ⟨this.1,.inr this.2⟩
  by_cases b : #(A G S y) < 4
  · have := good _ _ (rev e) b
    rw [Sym2.eq_swap]
    exact ⟨this.1,.inr this.2⟩
  have eq : palette G S s(x,y) = A G S x ∩ A G S y := by ext; simp
  rw [eq]
  have := card_union_add_card_inter (A G S x) (A G S y)
  have := card_le_card (show A G S x ∪ A G S y ⊆ S from union_subset
    inter_subset_right inter_subset_right)
  have := p.five
  exact ⟨by omega,.inl (by omega)⟩

theorem Split.rotate_paint (p : Split G S T) (hx : x ∈ T) (t : #T ≤ 4)
    (q0 : q (J G T) x = 0) : ∃ f, Paint G S (J G T) f := by
  let : Nonempty V := ⟨x⟩
  let D := J G T
  let R := T.erase x
  have r : #R ≤ 3 := by unfold R; rw [card_erase_of_mem hx];omega
  have no (i) (e : s(x,i) ∈ D) : False :=
    (card_pos.mpr (show (nb D x).Nonempty from ⟨i,mem_nb.mpr e⟩)).ne' q0
  have onR : On D R := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨_,at',bt⟩ := mem_J.mp he
      exact mk_sym.mpr ⟨mem_erase.mpr ⟨fun k => no b (k ▸ he),at'⟩,
        mem_erase.mpr ⟨fun k => no a (k ▸ rev he),bt⟩⟩
  have s : Simple D := p.simple.mono (inside_sub G T)
  have lim : #D ≤ 3 := by
    have h := TuzaFive.bound s onR
    interval_cases eq : #R <;> norm_num only [eq,Nat.choose,Nat.reduceAdd] at h <;> omega
  have h : MaxD D 2 := by
    intro i
    by_cases u : i ∈ R
    · have ss : nb D i ⊆ R.erase i := fun j hj =>
        mem_erase.mpr ⟨(s.ne (mem_nb.mp hj)).symm,(onR.ends (mem_nb.mp hj)).2⟩
      exact (card_le_card ss).trans (by rw [card_erase_of_mem u];omega)
    rw [q_zero onR u];decide
  have hall : ∀ A ⊆ D, #A ≤ #(A.biUnion (palette G S)) := by
    intro A a
    by_cases b : A.Nonempty
    · obtain ⟨e,he⟩ := b
      induction e using Sym2.ind with
      | _ i j =>
        obtain ⟨lo,more⟩ := p.local_lists h (a he)
        have ss : palette G S s(i,j) ⊆ A.biUnion (palette G S) :=
          fun _ k => mem_biUnion.mpr ⟨_,he,k⟩
        have := card_le_card ss
        have := card_le_card a
        rcases more with k|k
        · omega
        by_cases small : #A ≤ 2
        · omega
        rw [eq_of_subset_of_card_le a (by omega)]
        exact lim.trans k
    simp [not_nonempty_iff_eq_empty.mp b]
  obtain ⟨f,inj,hf⟩ := sdr hall
  exact ⟨f,fun _ _ k => (mem_inter.mp (mem_palette.mp (hf _ k))).1,
    fun _ _ _ a b eq => Sym2.congr_right.mp (inj a b eq)⟩

theorem Critical.notFive (p : Critical G) (small : #(active G) ≤ 9)
    (d : #(nb G x) = 5) : False := by
  let S := nb G x
  let T := active G \ S
  have a : S ⊆ active G := fun _ h => ((active_on G).ends (mem_nb.mp h)).2
  have eq : S ∪ T = active G := (union_comm _ _).trans (sdiff_union_of_subset a)
  have split : Split G S T := ⟨p,d,by rw [eq]; exact active_on _,disjoint_left.mpr
    (fun _ h k => (mem_sdiff.mp k).2 h),fun _ h => mem_active.mp (mem_sdiff.mp h).1⟩
  have xt : x ∈ T := mem_sdiff.mpr ⟨mem_active.mpr (card_pos.mp (by omega)),p.simple.out x⟩
  have low : #T ≤ 4 := by
    have := card_sdiff_add_card_eq_card a
    change #S = 5 at d
    unfold T
    omega
  let D := J G T
  have emp : nb D x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i h
    obtain ⟨k,_,t⟩ := mem_J.mp (mem_nb.mp h)
    exact (mem_sdiff.mp t).2 (mem_nb.mpr k)
  have zero : q D x = 0 := by rw [q,emp,card_empty]
  obtain ⟨f,c⟩ := split.rotate_paint xt low zero
  have full : free G S D f x = S := by simp [free,A,emp,S,used]
  have add : #D + pk (inside G S ∪ star x (free G S D f x)) ≤ pk G :=
    split.extra (Subset.refl _) c xt
  rw [full] at add
  have octa := p.oct d (show nb G x = S from rfl)
  have lim := ten (p.simple.mono (inside_sub G S)) (inside_on G S) split.five
  have := p.bad
  have : cv G ≤ #(inside G S) + #D := split.le
  have m : #D ≤ 1 := by omega
  apply split.last_iso xt zero
  by_cases n : 0 < #D
  · obtain ⟨i,j,e⟩ := edge_of_pos n
    have ne := p.simple.ne (mem_J.mp e).1
    refine ⟨fun z => decide (z = i),?_⟩
    intro u v k
    have eq := Sym2.eq_iff.mp (card_le_one.mp m _ k _ e)
    simp; grind only
  exact ⟨fun _ => false, fun _ _ h => (n (card_pos.mpr ⟨_,h⟩)).elim⟩

end
end TuzaFive
