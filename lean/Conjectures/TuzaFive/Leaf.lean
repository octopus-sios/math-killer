import Conjectures.TuzaFive.Split

/-! ## Recuperating an extra triangle at a leaf -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

theorem lose (s : Simple F) (o : On F S) (five : #S = 5)
    (hu : U ⊆ S) (four : 4 ≤ #U) : #F ≤ #(inside F U) + 4 := by
  by_cases h : U = S
  · rw [h, inside,inter_eq_left.mpr o]; omega
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hu,h⟩)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show #(S \ U) = 1 by rw [card_sdiff_of_subset hu]; omega)
  have miss (i : V) (a : i ∈ S) (b : i ∉ U) : i = x :=
    mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨a,b⟩ : i ∈ ({x} : Finset V))
  have sub : F ⊆ inside F U ∪ star x U := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨as',bs⟩ := o.ends he
      by_cases ha : a ∈ U
      · by_cases hb : b ∈ U
        · exact mem_union_left _ (mem_inside.mpr ⟨he,ha,hb⟩)
        rw [miss _ bs hb]
        exact mem_union_right _ (rev (spoke _ ha))
      have hb : b ∈ U := by
        by_contra hb
        exact s.ne he ((miss _ as' ha).trans (miss _ bs hb).symm)
      rw [miss _ as' ha]
      exact mem_union_right _ (spoke _ hb)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := star_le x U
  omega

theorem Critical.dense (h : Critical G) (d : #(nb G v) = 5)
    (hu : U ⊆ nb G v) (three : 3 ≤ #U) : 2 ≤ #(inside G U) := by
  obtain ⟨R,sub,n⟩ := le_card_iff_exists_subset_card.mp three
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp n
  simp only [insert_subset_iff,singleton_subset_iff] at sub
  obtain ⟨i,j,k⟩ := sub
  have two {x y z} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (ne : y ≠ z)
      (e : s(x,y) ∈ G) (g : s(x,z) ∈ G) : 2 ≤ #(inside G U) :=
    one_lt_card.mpr ⟨_,mem_inside.mpr ⟨e,hx,hy⟩,_,mem_inside.mpr ⟨g,hx,hz⟩,
      fun p => ne (Sym2.congr_right.mp p)⟩
  by_cases p : s(a,b) ∈ G
  · by_cases q : s(a,c) ∈ G
    · exact two i j k bc p q
    exact two j i k ac (rev p) (rev (h.rich d (hu i) (hu j) (hu k) ab ac bc
      (fun e => q (rev e))))
  exact two k i j ab (rev (h.rich d (hu j) (hu k) (hu i) bc ab.symm ac.symm p))
    (rev (h.rich d (hu i) (hu k) (hu j) ac ab bc.symm (fun e => p (rev e))))

theorem extra_edge (s : Simple G) (hv : v ∉ S) {e : Sym2 V} (he : e ∈ inside (inside G S) U) :
    1 + pk ((inside G S).erase e) ≤ pk (inside G S ∪ star v U) := by
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨ab,p,q⟩ := mem_inside.mp he
    have ne := s.ne (mem_inside.mp ab).1
    have va : v ≠ a := fun e => hv (e.symm ▸ (mem_inside.mp ab).2.1)
    have vb : v ≠ b := fun e => hv (e.symm ▸ (mem_inside.mp ab).2.2)
    let H := triangleEdges v a b
    have t : H ∈ trianglesOn H := mem_trianglesOn.mpr
      ⟨isTriangle_triangleEdges va vb ne,Subset.refl _⟩
    have one : 1 ≤ pk H := by
      have hp : IsPacking (trianglesOn H) {H} := ⟨singleton_subset_iff.mpr t,by simp⟩
      simpa [pk] using hp.card_le
    have sub : H ⊆ inside G S ∪ star v U := by
      simp only [H,triangleEdges,insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_union_right _ (spoke _ p),mem_union_right _ (spoke _ q),mem_union_left _ ab⟩
    have dj : Disjoint H ((inside G S).erase s(a,b)) := by
      simp [H,triangleEdges,hv]
    exact (Nat.add_le_add_right one _).trans (pk_add dj sub
      ((erase_subset _ _).trans subset_union_left))

theorem Split.leaf (p : Split G S T) (sub : D ⊆ J G T) (c : Paint G S D f)
    (hv : v ∈ T) (one : q (J G T) v = 1)
    (budget : #(J G T) + 4 ≤ 2 * #D) : False := by
  let F := inside G S
  let U := free G S D f v
  have ss : U ⊆ A G S v := sdiff_subset
  have us : U ⊆ S := ss.trans inter_subset_right
  have sz : #(A G S v) ≤ #U + 1 := by
    have a : nb D v ⊆ nb (J G T) v := fun _ h => mem_nb.mpr (sub (mem_nb.mp h))
    have b : #(used D f v) ≤ 1 := card_image_le.trans ((card_le_card a).trans one.le)
    have bound := card_le_card (show A G S v ⊆ U ∪ used D f v from by
      intro i hi; by_cases h : i ∈ used D f v
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))
    have := card_union_le U (used D f v)
    omega
  have l := p.degree (p.live v hv)
  have d := p.d hv
  have extra : 2 * (#D + pk (F ∪ star v U)) < #F + #(J G T) :=
    (Nat.mul_le_mul_left 2 (p.extra sub c hv)).trans_lt (p.bad.trans_le p.le)
  have gain : 2 * (#D + pk F) < #F + #(J G T) := p.gain sub c
  have large : 5 ≤ #F := by omega
  have sf : Simple F := p.simple.mono (inside_sub _ _)
  have onF : On F S := inside_on _ _
  have ge : 2 ≤ #(inside F U) ∨ (0 < #(inside F U) ∧ #F ≤ 6) := by
    by_cases four : 4 ≤ #U
    · have := lose sf onF p.five us four
      omega
    left
    have eq : inside F U = inside G U := by
      have h : U.sym2 ⊆ S.sym2 := fun _ k => mem_sym2_iff.mpr
        (fun a ha => us (mem_sym2_iff.mp k a ha))
      unfold F inside
      rw [inter_assoc, inter_eq_right.mpr h]
    rw [eq]
    exact p.dense (by omega : #(nb G v) = 5) (ss.trans inter_subset_left) (by omega)
  have pos : 0 < #(inside F U) := by omega
  obtain ⟨e,he⟩ := card_pos.mp pos
  have ext (a) (ha : a ∈ inside F U) : 1 + pk (F.erase a) ≤ pk (F ∪ star v U) :=
    extra_edge p.simple (disjoint_right.mp p.sep hv) ha
  have step := ext e he
  by_cases sev : 7 ≤ #F
  case neg => omega
  by_cases big : 9 ≤ #F
  · have eq := card_erase_add_one (inside_sub F U he)
    have := eight (sf.mono (erase_subset e F)) (onF.mono (erase_subset e F)) p.five (by omega)
    have := ten sf onF p.five
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < #(inside F U) by omega)
  have := ext a ha
  have := ext b hb
  have := avoid sf onF p.five sev ab
  omega

end
end TuzaFive

