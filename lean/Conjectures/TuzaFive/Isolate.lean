import Conjectures.TuzaFive.Leaf

/-! ## Packing with an isolated exterior vertex -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

/-- Four even-parity triangles of K(2,2,2). -/
theorem oct (s : Simple G) {a b c d e : V} (va : v ≠ a)
    (bc : b ≠ c) (de : d ≠ e)
    (vb : s(v,b) ∈ G) (vc : s(v,c) ∈ G) (vd : s(v,d) ∈ G) (ve : s(v,e) ∈ G)
    (ab : s(a,b) ∈ G) (ac : s(a,c) ∈ G) (ad : s(a,d) ∈ G) (ae : s(a,e) ∈ G)
    (bd : s(b,d) ∈ G) (be : s(b,e) ∈ G) (cd : s(c,d) ∈ G) (ce : s(c,e) ∈ G) :
    4 ≤ pk G := by
  let H := triangleEdges v b d ∪ triangleEdges v c e
  have sub : H ⊆ G := by
    apply union_subset <;> simp [triangleEdges,insert_subset_iff, *]
  have bv := s.ne vb; have cv' := s.ne vc; have dv := s.ne vd; have ev := s.ne ve
  have ba := s.ne ab; have ca := s.ne ac; have da := s.ne ad; have ea := s.ne ae
  have nb1 := s.ne bd; have nb2 := s.ne be; have nc1 := s.ne cd; have nc2 := s.ne ce
  have one : 2 ≤ pk H := two_tri (s.mono sub) (a := v) (b := b) (c := d) (d := c) (e := e)
    (by simp [H]) (by simp [H]) (by simp [H]) (by simp [H]) (by simp [H]) (by simp [H])
    bc nb2 nc1.symm de
  have two : 2 ≤ pk (G \ H) := by
    apply two_tri (s.mono sdiff_subset) (a := a) (b := b) (c := e) (d := c) (e := d)
      _ _ _ _ _ _ bc nb1 nc2.symm de.symm <;>
      simp only [H,mem_sdiff,mem_union,mem_triangleEdges,Sym2.eq_iff] <;> grind only
  exact (Nat.add_le_add one two).trans
    (pk_add (disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h) sub sdiff_subset)

theorem Critical.oct (p : Critical G) (d : #(nb G v) = 5)
    (eq : nb G v = S) :
    4 ≤ pk (inside G S ∪ star v S) := by
  subst S
  let S := nb G v
  let H := inside G S ∪ star v S
  have sub : H ⊆ G := union_subset (inside_sub _ _) (image_subset_iff.mpr (fun _ => mem_nb.mp))
  have pair : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ∀ a ∈ S, a ≠ x → a ≠ y → s(x,a) ∈ G ∧ s(y,a) ∈ G := by
    by_cases miss : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ s(x,y) ∉ G
    · obtain ⟨x,hx,y,hy,xy,n⟩ := miss
      exact ⟨x,hx,y,hy,xy,fun a ha u w =>
        ⟨p.rich d hy ha hx w.symm xy.symm u n,
          p.rich d hx ha hy u.symm xy w (fun h => n (rev h))⟩⟩
    push Not at miss
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < #S by unfold S; omega)
    exact ⟨x,hx,y,hy,xy,fun a ha u w => ⟨miss _ hx _ ha u.symm,miss _ hy _ ha w.symm⟩⟩
  obtain ⟨x,hx,y,hy,xy,all⟩ := pair
  obtain ⟨a,b,c,ha,hb,hc,xa,xb,xc,ya,yb,yc,ab,ac,bc,_⟩ := enumerate d hx hy xy
  have pack (u i j : V) (hu : u ∈ S) (hi : i ∈ S) (hj : j ∈ S)
      (ux : x ≠ u) (uy : y ≠ u) (ix : x ≠ i) (iy : y ≠ i)
      (jx : x ≠ j) (jy : y ≠ j) (ij : i ≠ j) (ui : s(u,i) ∈ G) (uj : s(u,j) ∈ G) :
      4 ≤ pk H := by
    have lift {r t} (k : r ∈ S) (l : t ∈ S) (a : s(r,t) ∈ G) : s(r,t) ∈ H :=
      mem_union_left _ (mem_inside.mpr ⟨a,k,l⟩)
    have sp {r} (k : r ∈ S) : s(v,r) ∈ H := mem_union_right _ (spoke _ k)
    obtain ⟨xu,yu⟩ := all _ hu ux.symm uy.symm
    obtain ⟨xi,yi⟩ := all _ hi ix.symm iy.symm
    obtain ⟨xj,yj⟩ := all _ hj jx.symm jy.symm
    exact TuzaFive.oct (p.simple.mono sub) (p.simple.ne (mem_nb.mp hu)) xy ij
      (sp hx) (sp hy) (sp hi) (sp hj) (lift hu hx (rev xu)) (lift hu hy (rev yu))
      (lift hu hi ui) (lift hu hj uj) (lift hx hi xi) (lift hx hj xj)
      (lift hy hi yi) (lift hy hj yj)
  by_cases e : s(a,b) ∈ G
  · by_cases g : s(a,c) ∈ G
    · exact pack a b c ha hb hc xa ya xb yb xc yc bc e g
    exact pack b a c hb ha hc xb yb xa ya xc yc ac (rev e)
      (rev (p.rich d ha hb hc ab ac bc (fun h => g (rev h))))
  exact pack c a b hc ha hb xc yc xa ya xb yb ab
    (rev (p.rich d hb hc ha bc ab.symm ac.symm e))
    (rev (p.rich d ha hc hb ac ab bc.symm (fun h => e (rev h))))

theorem Split.iso (p : Split G S T) (hv : v ∈ T) (qv : q (J G T) v = 0) :
    nb G v = S := by
  have hh := p.degree (p.live v hv)
  have size := p.d hv
  have five := p.five
  have sub : A G S v ⊆ S := inter_subset_right
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact (eq_of_subset_of_card_le (show A G S v ⊆ nb G v from inter_subset_left) (by omega)).symm.trans eq

theorem Split.isolate (p : Split G S T) (b : Two (J G T))
    (hv : v ∈ T) (qv : q (J G T) v = 0) : #(J G T) ≤ 1 := by
  obtain ⟨D,s,h,n⟩ := b.cut (p.four b)
  obtain ⟨f,c⟩ := p.color b s h
  have eq := p.iso hv qv
  have m : nb D v = ∅ := by
    have sub : nb D v ⊆ nb (J G T) v := fun _ h => mem_nb.mpr (s (mem_nb.mp h))
    exact card_eq_zero.mp (Nat.eq_zero_of_le_zero ((card_le_card sub).trans qv.le))
  have fe : free G S D f v = S := by simp [free,A,eq,used,m]
  have add := p.extra s c hv
  rw [fe] at add
  have := p.toCritical.oct (show #(nb G v) = 5 from eq.symm ▸ p.five) eq
  have := ten (p.simple.mono (inside_sub G S)) (inside_on G S) p.five
  have := p.bad
  have := p.le
  omega


theorem Split.few (p : Split G S T) (small : #(J G T) ≤ 1) : #T ≤ 5 := by
  by_contra! h
  have ex : ∃ U ⊆ T, 4 ≤ #U ∧ ∀ x ∈ U, q (J G T) x = 0 := by
    by_cases hn : 0 < #(J G T)
    · obtain ⟨e,he⟩ := card_eq_one.mp (show #(J G T) = 1 by omega)
      induction e using Sym2.ind with
      | _ a b =>
        refine ⟨T \ {a,b},sdiff_subset,?_,?_⟩
        · rw [card_sdiff]
          have := (card_le_card (show ({a,b} : Finset V) ∩ T ⊆ {a,b} from inter_subset_left)).trans card_le_two
          omega
        intro x hx
        rw [q,he,card_eq_zero]
        simp only [mem_sdiff,mem_insert,mem_singleton] at hx
        ext y
        simp
        grind
    refine ⟨T,Subset.refl _,by omega,?_⟩
    intro x hx
    rw [q,card_eq_zero.mp (show #(J G T) = 0 by omega)]
    simp [nb]
  obtain ⟨U,sub,sz,zero⟩ := ex
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #S by rw [p.five]; decide)
  have ss (x) (hx : x ∈ U) : nb G x = S := p.iso (sub hx) (zero x hx)
  have adj : U ⊆ nb G a := fun x hx => mem_nb.mpr (rev (mem_nb.mp (by rw [ss x hx];exact ha)))
  have ind : Indep G U := by
    intro x hx y hy xy
    exact disjoint_left.mp p.sep (by rw [← ss x hx];exact mem_nb.mpr xy) (sub hy)
  have up : U.biUnion (fun x => nb G a ∩ nb G x) ⊆ S.erase a := by
    intro i hi
    obtain ⟨x,hx,t⟩ := mem_biUnion.mp hi
    rw [ss x hx] at t
    exact mem_erase.mpr ⟨(p.simple.ne (mem_nb.mp (mem_inter.mp t).1)).symm,(mem_inter.mp t).2⟩
  have := (p.hall adj ind (card_pos.mp (by omega))).trans_le (card_le_card up)
  rw [card_erase_of_mem ha,p.five] at this
  omega
end
end TuzaFive

