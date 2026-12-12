import Conjectures.TuzaFive.Fano

/-! ## Padding both sides without changing any triangle -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

variable {X Y B C : Finset V}

def cross (X Y : Finset V) : Ed V :=
  (X ×ˢ Y).image (fun (t : V × V) => s(t.1,t.2))

@[simp] theorem mem_cross :
    s(x,y) ∈ cross X Y ↔ (x ∈ X ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ X) := by
  simp only [cross,mem_image,Prod.exists,mem_product,Sym2.eq_iff]
  constructor
  · rintro ⟨i,j,h,eq⟩;grind only
  rintro (h|h)
  · exact ⟨x,y,h,.inl ⟨rfl,rfl⟩⟩
  exact ⟨y,x,h.symm,.inr ⟨rfl,rfl⟩⟩

theorem cross_size (d : Disjoint X Y) : #(cross X Y) = #X * #Y := by
  unfold cross
  rw [card_image_of_injOn,card_product]
  rintro ⟨a,b⟩ ha ⟨c,e⟩ hc eq
  rcases Sym2.eq_iff.mp eq with h|h
  · exact Prod.ext h.1 h.2
  exact (disjoint_left.mp d (mem_product.mp ha).1 (h.1.symm ▸ (mem_product.mp hc).2)).elim

theorem empty_side (onG : On G S) (sx : Disjoint S X) (hx : x ∈ X) :
    s(x,y) ∉ G := fun h => disjoint_left.mp sx (onG.ends h).1 hx

theorem cross_add (onG : On G S) (sx : Disjoint S X)
    (xy : Disjoint X Y) (ind : Indep G Y) :
    trianglesOn (G ∪ cross X Y) = trianglesOn G ∧
    #(G ∪ cross X Y) = #G + #X * #Y ∧ Simple (cross X Y) := by
  have dj : Disjoint G (cross X Y) := by
    refine disjoint_left.mpr ?_
    intro e he ce
    induction e using Sym2.ind with
    | _ a b =>
      rcases mem_cross.mp ce with k|k
      · exact empty_side onG sx k.1 he
      exact empty_side onG sx k.2 (rev he)
  refine ⟨?_,by rw [card_union_of_disjoint dj,cross_size xy],?_⟩
  · have no {a b c} (ab : s(a,b) ∈ G ∪ cross X Y) (ac : s(a,c) ∈ G ∪ cross X Y)
        (bc : s(b,c) ∈ G ∪ cross X Y) : a ∉ X := by
      intro ax
      have ay := disjoint_left.mp xy ax
      have by' := ((mem_cross.mp ((mem_union.mp ab).resolve_left (empty_side onG sx ax))).resolve_right
        (fun h => ay h.1)).2
      have cy := ((mem_cross.mp ((mem_union.mp ac).resolve_left (empty_side onG sx ax))).resolve_right
        (fun h => ay h.1)).2
      rcases mem_cross.mp ((mem_union.mp bc).resolve_left (ind _ by' _ cy)) with k|k
      · exact disjoint_left.mp xy k.1 by'
      exact disjoint_left.mp xy k.2 cy
    refine Subset.antisymm ?_ (trianglesOn_mono subset_union_left)
    intro T ht
    obtain ⟨⟨a,b,c,u,v,w,rfl⟩,s⟩ := mem_trianglesOn.mp ht
    simp only [triangleEdges,insert_subset_iff,singleton_subset_iff] at s
    obtain ⟨ab,ac,bc⟩ := s
    have := no ab ac bc
    have := no (rev ab) bc ac
    have := no (rev ac) (rev bc) ab
    refine mem_trianglesOn.mpr ⟨isTriangle_triangleEdges u v w,?_⟩
    simp only [mem_union,mem_cross,triangleEdges,insert_subset_iff,singleton_subset_iff] at ab ac bc ⊢
    tauto
  intro i h
  rcases mem_cross.mp h with k|k
  · exact disjoint_left.mp xy k.1 k.2
  exact disjoint_left.mp xy k.2 k.1

theorem pad (s : Simple G) (onG : On G S)
    (b : B ⊆ S) (c : C ⊆ S) (d : Disjoint B C)
    (i : Indep G B) (l : Indep G C) (sx : Disjoint S X) (sy : Disjoint S Y) (xy : Disjoint X Y) :
    ∃ H : Ed V, Simple H ∧ trianglesOn H = trianglesOn G ∧
      #H = #G + #X * #C + #Y * (#B + #X) := by
  have xb := (Disjoint.mono_left b sx)
  have xc := (Disjoint.mono_left c sx)
  obtain ⟨t,n,h⟩ := cross_add onG sx xc.symm l
  let F := G ∪ cross X C
  have f : On F (S ∪ X) := by
    apply union_subset
    · exact onG.trans (fun _ m => mem_sym2_iff.mpr (fun _ k => mem_union_left _ (mem_sym2_iff.mp m _ k)))
    apply image_subset_iff.mpr
    rintro ⟨a,e⟩ p
    exact mk_sym.mpr ⟨mem_union_right _ (mem_product.mp p).1,mem_union_left _ (c (mem_product.mp p).2)⟩
  have ind : Indep F (B ∪ X) := by
    intro a ha e he ae
    have nc (a) (k : a ∈ B ∪ X) : a ∉ C := by
      rcases mem_union.mp k with k|k
      · exact disjoint_left.mp d k
      exact disjoint_right.mp xc k
    rcases mem_union.mp ae with k|k
    · have ka := disjoint_left.mp sx (onG.ends k).1
      have ke := disjoint_left.mp sx (onG.ends k).2
      exact i _ ((mem_union.mp ha).resolve_right ka) _ ((mem_union.mp he).resolve_right ke) k
    exact (mem_cross.mp k).elim (fun k => nc _ he k.2) (fun k => nc _ ha k.1)
  have yf := disjoint_union_left.mpr ⟨sy,xy⟩
  obtain ⟨t',n',h'⟩ := cross_add f yf (disjoint_union_right.mpr ⟨(Disjoint.mono_left b sy).symm,xy.symm⟩) ind
  refine ⟨F ∪ cross Y (B ∪ X),?_,t'.trans t,?_⟩
  · intro a k
    exact (mem_union.mp k).elim (fun p => (mem_union.mp p).elim (s a) (h a)) (h' a)
  rw [n',card_union_of_disjoint xb]
  exact congrArg (· + #Y * (#B + #X)) n

end
end TuzaFive
