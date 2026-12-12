import Conjectures.TuzaFive.Near

/-! ## Reserving one more core edge on the four-cycle -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

theorem Split.list4 (p : Split G S T) (dense : Dense G) (b : Two (J G T))
    (h : ∀ i ∈ T, q (J G T) i = 2)
    (e : s(x,y) ∈ J G T) : 4 ≤ #(A G S x ∩ A G S y) := by
  obtain ⟨xy,xt,yt⟩ := mem_J.mp e
  have n (i) (t : i ∈ T) : 4 ≤ #(A G S i) := by
    have := dense.2 i (mem_active.mpr (p.live _ t))
    have := p.d t
    have := h i t
    omega
  by_cases k : 5 ≤ #(A G S x)
  · have eq := eq_of_subset_of_card_le (show A G S x ⊆ S from inter_subset_right)
      (by rw [p.five];exact k)
    rw [eq,inter_eq_right.mpr (show A G S y ⊆ S from inter_subset_right)]
    exact n _ yt
  suffices sub : A G S x ⊆ A G S y by rw [inter_eq_left.mpr sub];exact n _ xt
  have d : #(nb G x) = 6 := by have := n x xt;have := p.d xt;have := h x xt;omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #((nb (J G T) x).erase y) by
    rw [card_erase_of_mem (mem_nb.mpr e),show #(nb (J G T) x) = 2 from h _ xt];decide)
  obtain ⟨ne,hz⟩ := mem_erase.mp hz
  obtain ⟨xz,_,zt⟩ := mem_J.mp (mem_nb.mp hz)
  have no : s(y,z) ∉ G := fun k =>
    indep_link b x y (mem_nb.mpr e) z hz (mem_J.mpr ⟨k,yt,zt⟩)
  intro i hi
  obtain ⟨xi,is'⟩ := mem_A.mp hi
  have ni := disjoint_left.mp p.sep is'
  exact mem_A.mpr ⟨p.six dense d (mem_nb.mpr xy) (mem_nb.mpr xz) (mem_nb.mpr xi)
    ne.symm (by grind only) (by grind only) no,is'⟩

theorem Split.precolor (p : Split G S T) (dense : Dense G) (b : Two (J G T))
    (h : ∀ i ∈ T, q (J G T) i = 2)
    (a : #U ≤ 2) : ∃ f, Paint G S (J G T) f ∧ ∀ x, Disjoint U (used (J G T) f x) := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #S by rw [p.five]; decide)
  let : Nonempty V := ⟨v⟩
  let D := J G T
  have mx : MaxD D 2 := by
    intro x
    by_cases xt : x ∈ T
    · exact (h x xt).le
    rw [q_zero (show On D T from inside_on _ _) xt];decide
  obtain ⟨l,r,he,sep⟩ := b.orient
  let L := fun e => palette G S e \ U
  have big (e) (k : e ∈ D) : 2 ≤ #(L e) := by
    induction e using Sym2.ind with
    | _ i j =>
      have eq : palette G S s(i,j) = A G S i ∩ A G S j := by ext; simp
      unfold L
      rw [eq,card_sdiff]
      have := card_le_card (show U ∩ (A G S i ∩ A G S j) ⊆ U from inter_subset_left)
      have := p.list4 dense b h k
      omega
  obtain ⟨f,hf,cf⟩ := galvin (d := 2) (l := l) (r := r) (D := D)
    (fun x => (fiber_bound he x).trans (mx x))
    (fun x => (fiber_bound (D := D) (l := r) (r := l) (fun i k => (he i k).trans Sym2.eq_swap) x).trans (mx x))
    L big
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro a i k
    exact (mem_inter.mp (mem_palette.mp (mem_sdiff.mp (cf _ k)).1)).1
  · intro a i j k t eq
    suffices s(a,i) = s(a,j) from Sym2.congr_right.mp this
    apply hf k t eq
    have := Sym2.eq_iff.mp (he _ k); have := Sym2.eq_iff.mp (he _ t)
    have := sep _ k _ t; have := sep _ t _ k
    grind only
  intro i
  apply disjoint_left.mpr
  intro z hu hz
  obtain ⟨j,ij,rfl⟩ := mem_image.mp hz
  exact (mem_sdiff.mp (cf _ (mem_nb.mp ij))).2 hu

theorem Split.four_cycle (p : Split G S T) (dense : Dense G) (b : Two (J G T))
    (n : 4 ≤ #(J G T)) : False := by
  obtain ⟨t,m,h⟩ := p.shape b n
  let D := J G T
  let F := inside G S
  have o : On F S := inside_on _ _
  have s : Simple F := p.simple.mono (inside_sub G S)
  have up : #F ≤ 10 := ten s o p.five
  obtain ⟨x,xt⟩ := card_pos.mp (show 0 < #T by omega)
  have u : A G S x ⊆ S := inter_subset_right
  have four : 4 ≤ #(A G S x) := by
    have := dense.2 x (mem_active.mpr (p.live _ xt))
    have := p.d xt
    have := h x xt
    omega
  have cost : cv G ≤ #F + 4 := m ▸ p.le
  have loss (e) (he : e ∈ inside F (A G S x)) : 5 + pk (F.erase e) ≤ pk G := by
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨ij,ia,ja⟩ := mem_inside.mp he
      obtain ⟨f,c,k⟩ := p.precolor dense b h (@card_le_two V _ i j)
      have fi : i ∈ free G S D f x :=
        mem_sdiff.mpr ⟨ia,disjoint_left.mp (k x) (mem_insert_self ..)⟩
      have fj : j ∈ free G S D f x :=
        mem_sdiff.mpr ⟨ja,disjoint_left.mp (k x) (mem_insert_of_mem (mem_singleton_self _))⟩
      have step := fan_step s o (disjoint_right.mp p.sep xt) (mem_inside.mpr ⟨ij,fi,fj⟩)
      have add : #D + pk (fan F x (free G S D f x)) ≤ pk G := p.extra (Subset.refl _) c xt
      change #D = 4 at m
      omega
  have bad := p.bad
  obtain ⟨f,c,_⟩ := p.precolor dense b h (show #(∅ : Finset V) ≤ 2 by simp)
  have g : 2 * (#D + pk F) < #F + #D := p.gain (Subset.refl _) c
  have cnt := lose s o p.five u four
  change #D = 4 at m
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < #(inside F (A G S x)) by omega)
  have step := loss e he
  by_cases big : 9 ≤ #F
  · have z := card_erase_add_one (inside_sub _ _ he)
    have := eight (s.mono (erase_subset e F)) (o.mono (erase_subset e F)) p.five (by omega)
    omega
  have seven : 7 ≤ #F := by omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < #(inside F (A G S x)) by omega)
  have := avoid s o p.five seven ne
  have := loss _ hi;have := loss _ hj
  omega

end
end TuzaFive
