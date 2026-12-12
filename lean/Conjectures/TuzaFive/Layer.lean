import Conjectures.TuzaFive.Konig

/-! ## Peeling an independent color class one vertex at a time -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

def layer (G : Ed V) (x : V) := inside G (nb G x)
def rest (G : Ed V) (x : V) (M : Ed V) := G \ (M ∪ hub G x)

theorem layer_mem : s(y,z) ∈ layer G x ↔ s(y,z) ∈ G ∧ s(x,y) ∈ G ∧ s(x,z) ∈ G := by
  simp [layer]

theorem Matching.layer_pk (h : Matching F) (s : Simple G) (sub : F ⊆ layer G x) :
    #F + pk (rest G x F) ≤ pk G := by
  let K := F ∪ hub G x
  have sk : K ⊆ G := union_subset (sub.trans (inside_sub _ _)) (hub_sub _ _)
  have st : #F ≤ pk K := by
    let T := fun e : Sym2 V => insert e (star x e.toFinset)
    have eq (a b : V) : T s(a,b) = triangleEdges x a b := by
      ext i
      simp only [T,star,mem_triangleEdges,mem_insert,mem_image,Sym2.mem_toFinset,Sym2.mem_iff]
      constructor
      · rintro (k | ⟨j,rfl|rfl,rfl⟩) <;> tauto
      rintro (rfl|rfl|rfl)
      · exact .inr ⟨a,.inl rfl,rfl⟩
      · exact .inr ⟨b,.inr rfl,rfl⟩
      exact .inl rfl
    apply pack_family T
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨ab,xa,xb⟩ := layer_mem.mp (sub he)
        rw [eq]
        refine mem_trianglesOn.mpr ⟨isTriangle_triangleEdges (s.ne xa) (s.ne xb) (s.ne ab),?_⟩
        simp only [triangleEdges,insert_subset_iff,singleton_subset_iff]
        exact ⟨mem_union_right _ (hub_iff.mpr ⟨xa,.inl rfl⟩),
          mem_union_right _ (hub_iff.mpr ⟨xb,.inl rfl⟩),mem_union_left _ he⟩
    intro e he i hi ne
    induction e using Sym2.ind with
    | _ a b =>
      induction i using Sym2.ind with
      | _ c d =>
        obtain ⟨ab,xa,xb⟩ := layer_mem.mp (sub he)
        obtain ⟨cd,xc,xd⟩ := layer_mem.mp (sub hi)
        have dis (u v w z) (p : s(u,v) ∈ F) (q : s(w,z) ∈ F) (n : s(u,v) ≠ s(w,z)) : u ≠ w := by
          rintro rfl
          exact n (Sym2.congr_right.mpr (h _ _ _ p q))
        have := dis _ _ _ _ he hi ne
        have := dis _ _ _ _ (rev he) hi (by rw [Sym2.eq_swap (a := b)];exact ne)
        have := dis _ _ _ _ he (rev hi) (by rw [Sym2.eq_swap (a := d)];exact ne)
        have := dis _ _ _ _ (rev he) (rev hi)
          (by rw [Sym2.eq_swap (a := b),Sym2.eq_swap (a := d)];exact ne)
        have := s.ne xa; have := s.ne xb;have := s.ne xc;have := s.ne xd
        simp only [eq,disjoint_left,mem_triangleEdges]
        grind only [Sym2.eq_iff]
  exact (Nat.add_le_add_right st _).trans (pk_add
    (disjoint_left.mpr fun _ e p => (mem_sdiff.mp p).2 e) sk sdiff_subset)

theorem Matching.pack (h : Matching F) (s : Simple G) (sub : F ⊆ layer G x) :
    #F ≤ pk G := (Nat.le_add_right _ _).trans (h.layer_pk s sub)

theorem layer_cv {Q : Finset V} (h : VC (layer G x \ F) Q) :
    cv G ≤ cv (rest G x F) + #F + #Q := by
  obtain ⟨C,c,k⟩ := exists_minimumCover (trianglesOn (rest G x F)) (fun _ => trianglesOn_nonempty)
  let A := C ∪ F ∪ star x Q
  have hc : IsCover (trianglesOn G) A := by
    intro T ht
    obtain ⟨tri,sub⟩ := mem_trianglesOn.mp ht
    by_cases small : T ⊆ rest G x F
    · exact c.mono (subset_union_left.trans subset_union_left) T (mem_trianglesOn.mpr ⟨tri,small⟩)
    obtain ⟨e,he,hn⟩ := not_subset.mp small
    have d : e ∈ F ∪ hub G x := by rw [mem_union]; apply or_iff_not_imp_left.mpr; simpa [rest,sub he] using hn
    rcases mem_union.mp d with m|m
    · exact ⟨e,mem_inter.mpr ⟨he,mem_union_left _ (mem_union_right _ m)⟩⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp m
    obtain ⟨z,xz,yz⟩ := third tri he
    by_cases f : s(y,z) ∈ F
    · exact ⟨_,mem_inter.mpr ⟨yz,mem_union_left _ (mem_union_right _ f)⟩⟩
    rcases h y z (mem_sdiff.mpr ⟨layer_mem.mpr ⟨sub yz,sub he,sub xz⟩,f⟩) with a|a
    · exact ⟨_,mem_inter.mpr ⟨he,mem_union_right _ (spoke _ a)⟩⟩
    exact ⟨_,mem_inter.mpr ⟨xz,mem_union_right _ (spoke _ a)⟩⟩
  apply hc.number_le.trans
  exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add_right k.le _)) (star_le _ _))

theorem layer_other (ne : y ≠ x) (miss : s(x,y) ∉ G) (sub : F ⊆ layer G x) :
    layer G y \ F ⊆ layer (rest G x F) y := by
  have keep (i) (p : s(y,i) ∈ G) : s(y,i) ∈ rest G x F := by
    refine mem_sdiff.mpr ⟨p,fun k => ?_⟩
    rcases mem_union.mp k with h|h
    · exact miss (layer_mem.mp (sub h)).2.1
    rcases (hub_iff.mp h).2 with r|r
    · exact ne r
    exact miss (r ▸ rev p)
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨u,n⟩ := mem_sdiff.mp he
    obtain ⟨ab,ya,yb⟩ := layer_mem.mp u
    refine layer_mem.mpr ⟨mem_sdiff.mpr ⟨ab,fun k => ?_⟩,keep _ ya,keep _ yb⟩
    rcases (hub_iff.mp ((mem_union.mp k).resolve_left n)).2 with r|r
    · exact miss (r ▸ rev ya)
    exact miss (r ▸ rev yb)

end
end TuzaFive
