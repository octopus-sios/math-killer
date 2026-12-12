import Conjectures.Alspach.Free

/-! Spend four palettes to install one new colour. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {I V : Type*} [Fintype I] [Fintype V] {e : I → V → V → Prop}
    {W U : Finset V} {p : V → I} {t a b f : ℕ}


omit [Fintype I] [Fintype V] in
lemma Active.complete (m : Active e W p) : Pack e (W.image p) W := by
  refine ⟨p,fun i hi => ?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,eq,edge⟩ := m.pair x hx
  exact ⟨x,hx,y,hy,edge,rfl,eq⟩

omit [Fintype I] in
lemma Active.card_eq (h : Factors e) (m : Active e W p) : #W = 2 * #(W.image p) := by
  have large (i : I) (hi : i ∈ W.image p) : 2 ≤ #(W.filter fun x => p x = i) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,eq,edge⟩ := m.pair x hx
    by_contra! hsmall
    have := card_le_one.mp (show #(W.filter fun z => p z = p x) ≤ 1 by omega)
      x (mem_filter.mpr ⟨hx,rfl⟩) y (mem_filter.mpr ⟨hy,eq⟩)
    exact h.loop _ _ (this ▸ edge)
  have hc : ∑ i ∈ W.image p, #(W.filter fun x => p x = i) = #W := by
    simpa using sum_fiberwise_of_maps_to (s := W) (t := W.image p)
      (g := p) (fun _ hx => mem_image_of_mem p hx) (fun _ => (1 : ℕ))
  rw [← hc,mul_comm]
  exact le_antisymm (count_bound (fun i _ => m.fiber i)) (count_lower large)

omit [Fintype I] in
lemma Active.distinct (h : Factors e) (m : Active e W p)
    {i : I} (ni : i ∉ W.image p) {x y : V} (hx : x ∈ W) (hy : y ∈ W) (edge : e i x y) :
    p x ≠ p y := by
  intro eq
  obtain ⟨z,hz,ez,xz⟩ := m.pair x hx
  have yz : y ≠ z := by
    rintro rfl
    exact ni ((h.uniq xz edge) ▸ mem_image_of_mem p hx)
  have xy : x ≠ y := by rintro rfl; exact h.loop _ _ edge
  have xz' : x ≠ z := by rintro rfl; exact h.loop _ _ xz
  have sub : ({x,y,z} : Finset V) ⊆ W.filter fun v => p v = p x := by
    simp [insert_subset_iff,hx,hy,hz,eq,ez]
  have := (card_le_card sub).trans (m.fiber _)
  simp [xy,xz',yz] at this

omit [Fintype I] in
lemma Factors.cross (h : Factors e) (i : I) {X Y : Finset V}
    (big : Fintype.card V < #X + #Y) : ∃ x ∈ X, ∃ y ∈ Y, e i x y := by
  by_contra! no
  let B := univ \ Y
  have low : #X * 2 ≤ ∑ x ∈ X, #(B.filter (e i x)) := by
    refine count_lower fun x hx => (h.deg i x).symm.le.trans (card_le_card ?_)
    intro y hy
    obtain ⟨yu,ey⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨yu,fun yy => no x hx y yy ey⟩,ey⟩
  rw [count_flip _ _ (e i)] at low
  have up : ∑ y ∈ B, #(X.filter fun x => e i x y) ≤ #B * 2 := by
    refine count_bound fun y _ => le_trans ?_ (h.deg i y).le
    exact card_le_card fun _ hx => mem_filter.mpr ⟨mem_univ _,h.sym (mem_filter.mp hx).2⟩
  have : #B = Fintype.card V - #Y := by simp [B,card_sdiff_of_subset]
  have := card_le_univ Y
  omega

omit [Fintype I] in
lemma join_loose {D : Finset V} {n : ℕ} (h : Factors e) (m : Active e W p)
    (du : Disjoint U D) (dw : Disjoint (U ∪ D) W)
    {i : I} (ni : i ∉ W.image p) {x y : V} (hx : x ∈ W) (hy : y ∈ W) (edge : e i x y)
    (lx : Loose e W p U n x) (ly : Loose e W p D n y) (hn : 1 ≤ n) :
    ∃ T ⊆ W.image p, #T ≤ 2*n ∧ Pack e (insert i T) ((U ∪ D) ∪ area W p T) := by
  have ne := Active.distinct h m ni hx hy edge
  obtain ⟨S,hs,cs,xs,ds,ps⟩ := lx {p y} (by simpa using ne) (by simpa using hn)
  have ny := disjoint_left.mp ds.symm (mem_singleton_self _)
  obtain ⟨T,ht,ct,yt,dt,pt⟩ := ly S ny cs
  have dis : Disjoint (U ∪ area W p S) (D ∪ area W p T) := by
    rw [disjoint_union_left] at dw
    simp only [disjoint_union_left,disjoint_union_right]
    refine ⟨⟨du,dw.2.symm.mono_left (filter_subset _ _)⟩,
      dw.1.mono_right (filter_subset _ _),disjoint_left.mpr ?_⟩
    exact fun _ a b => disjoint_left.mp dt (mem_filter.mp b).2 (mem_filter.mp a).2
  have nx := disjoint_left.mp dis (mem_union_right _ (mem_filter.mpr ⟨hx,xs⟩))
  have ny' := disjoint_left.mp dis.symm (mem_union_right _ (mem_filter.mpr ⟨hy,yt⟩))
  have q := ps.union pt (dis.mono (erase_subset ..) (erase_subset ..))
  have d : Disjoint {x,y} (((U ∪ area W p S).erase x) ∪ ((D ∪ area W p T).erase y)) := by
    simp [disjoint_insert_left,nx,ny']
  have pack := (single edge).union q d
  rw [singleton_union] at pack
  refine ⟨S ∪ T,union_subset hs ht,(card_union_le _ _).trans (by omega),pack.mono ?_⟩
  intro v hv
  simp only [area,mem_union,mem_filter,mem_erase,mem_insert,mem_singleton] at hv ⊢
  rcases hv with (rfl|rfl)|hv|hv <;> tauto

end Alspach
