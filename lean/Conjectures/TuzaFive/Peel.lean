import Conjectures.TuzaFive.Fano

/-! ## Peeling essential edges and bounding the triangle core -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

def Flat (G : Ed V) := ∀ e ∈ G, pk (G.erase e) = pk G

theorem cv_delete (G : Ed V) (e : Sym2 V) : cv G ≤ cv (G.erase e) + 1 := by
  obtain ⟨C,c,k⟩ := exists_minimumCover (trianglesOn (G.erase e)) (fun _ => trianglesOn_nonempty)
  have hc : IsCover (trianglesOn G) (insert e C) := by
    intro T ht
    by_cases h : e ∈ T
    · exact ⟨e,mem_inter.mpr ⟨h,mem_insert_self ..⟩⟩
    obtain ⟨u,t⟩ := mem_trianglesOn.mp ht
    exact c.mono (subset_insert _ _) T (mem_trianglesOn.mpr ⟨u,fun j hj =>
      mem_erase.mpr ⟨fun p => h (p ▸ hj),t hj⟩⟩)
  exact hc.number_le.trans ((card_insert_le _ _).trans (Nat.add_le_add_right k.le _))

theorem peel (bad : 2 * pk G < cv G) :
    ∃ H ⊆ G, Flat H ∧ 2 * pk H < cv H ∧ #G + pk H = #H + pk G := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases g : Flat G
    · exact ⟨G,Subset.refl _,g,bad,rfl⟩
    unfold Flat at g
    push Not at g
    obtain ⟨e,h,ne⟩ := g
    have := pk_mono (erase_subset e G)
    have := cv_delete G e
    have lose := pk_loss (erase_subset e G)
    have eq := card_erase_add_one h
    obtain ⟨H,sub,hf,b,k⟩ := ih _ (erase_ssubset h) (by omega)
    exact ⟨H,sub.trans (erase_subset e G),hf,b,by omega⟩

def vertices (G : Ed V) := G.biUnion Sym2.toFinset

theorem both {e : Sym2 V} (h : e ∈ G) {v : V} (m : v ∈ e) : v ∈ vertices G :=
  mem_biUnion.mpr ⟨_,h,Sym2.mem_toFinset.mpr m⟩

theorem v_bound (G : Ed V) : #(vertices G) ≤ #G * 2 := by
  apply card_biUnion_le_card_mul
  intro i _
  induction i using Sym2.ind with
  | _ a b =>
    exact (card_le_card (show s(a,b).toFinset ⊆ {a,b} from
      fun _ h => by simpa [Sym2.mem_iff] using h)).trans card_le_two

theorem packed_hits {P : Finset (Ed V)} (p : IsMaximumPacking (trianglesOn G) P)
    (t : F ∈ trianglesOn G) : ∃ e ∈ F, e ∈ support P := by
  by_contra! h
  have dj := disjoint_left.mpr h
  have k := p.2 _ (packing_insert p.1 t dj)
  have out : F ∉ P := by
    intro u
    obtain ⟨e,he⟩ := trianglesOn_nonempty t
    exact h e he (mem_support.mpr ⟨F,u,he⟩)
  rw [card_insert_of_notMem out] at k
  omega

/-- All triangles over a single edge live on O(k) vertices: take an equally
large packing omitting that edge, which must still hit every triangle. -/
theorem Flat.book (p : Flat G) (e : Sym2 V) (g : e ∈ G) :
    ∃ S : Finset V, #S ≤ 6 * pk G + 2 ∧
        ∀ T ∈ trianglesOn G, e ∈ T → T ⊆ S.sym2 := by
  obtain ⟨P,hP⟩ := exists_maximumPacking (trianglesOn (G.erase e))
  have eq : #P = pk G := hP.card_eq.trans (p e g)
  have m : IsMaximumPacking (trianglesOn G) P :=
    (hP.1.mono_family (trianglesOn_mono (erase_subset e G))).maximum_of_card_eq eq
  refine ⟨vertices (insert e (support P)),?_,?_⟩
  · have size := m.1.card_support_uniform (fun T hT => trianglesOn_card (m.1.1 hT))
    have := v_bound (insert e (support P))
    have := card_insert_le e (support P)
    omega
  intro T ht he
  obtain ⟨f,hf,k⟩ := packed_hits m ht
  have ne : f ≠ e := by
    obtain ⟨U,hu,h⟩ := mem_support.mp k
    exact (mem_erase.mp ((mem_trianglesOn.mp (hP.1.1 hu)).2 h)).1
  let S := vertices (insert e (support P))
  have a : ∀ i ∈ e, i ∈ S := fun _ h => both (mem_insert_self ..) h
  have b : ∀ i ∈ f, i ∈ S := fun _ h => both (mem_insert_of_mem k) h
  obtain ⟨⟨x,y,z,_,_,_,rfl⟩,_⟩ := mem_trianglesOn.mp ht
  rcases mem_triangleEdges.mp he with rfl|rfl|rfl <;>
    rcases mem_triangleEdges.mp hf with rfl|rfl|rfl <;>
    simp only [Sym2.mem_iff,triangleEdges,insert_subset_iff,singleton_subset_iff,mk_sym] at a b ⊢ <;>
    grind only

def Core (G : Ed V) (K : Finset V) := ∀ T ∈ trianglesOn G, T ⊆ K.sym2

theorem Flat.core (p : Flat G) :
    ∃ K : Finset V, Core G K ∧ #K ≤ 3 * pk G * (6 * pk G + 2) := by
  classical
  obtain ⟨P,hP⟩ := exists_maximumPacking (trianglesOn G)
  have ex (e : Sym2 V) : ∃ S : Finset V, #S ≤ 6 * pk G + 2 ∧
        ∀ T ∈ trianglesOn G, e ∈ T → T ⊆ S.sym2 := by
    by_cases g : e ∈ G
    · exact p.book e g
    exact ⟨∅,by simp,fun _ t k => (g ((mem_trianglesOn.mp t).2 k)).elim⟩
  choose S sz sub using ex
  refine ⟨(support P).biUnion S,?_,?_⟩
  · intro T ht e he
    obtain ⟨i,hi,k⟩ := packed_hits hP ht
    exact mem_sym2_iff.mpr (fun x hx =>
      mem_biUnion.mpr ⟨_,k,mem_sym2_iff.mp (sub i T ht hi he) x hx⟩)
  have eq : #(support P) = 3 * pk G := by
    have := hP.1.card_support_uniform (fun T hT => trianglesOn_card (hP.1.1 hT))
    have := (show #P = pk G from hP.card_eq)
    omega
  rw [← eq]
  exact card_biUnion_le_card_mul _ _ _ (fun i _ => sz i)

end
end TuzaFive
