import Conjectures.TuzaFive.Six

/-! ## Fano plane packing and deletion -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

theorem pk_loss {H : Ed V} (p : H ⊆ G) :
    pk G + #H ≤ pk H + #G := by
  obtain ⟨P,hP⟩ := exists_maximumPacking (trianglesOn G)
  let A := P.filter (fun t => t ⊆ H)
  have h : IsPacking (trianglesOn H) A := by
    refine ⟨?_,(hP.1.subfamily (show A ⊆ P from filter_subset _ _)).2⟩
    intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp ht
    exact mem_trianglesOn.mpr ⟨(mem_trianglesOn.mp (hP.1.1 a)).1,b⟩
  have b : #(P \ A) ≤ #(G \ H) := by
    have hh : ∀ t : ↥(P \ A), ∃ e, e ∈ (t : Ed V) ∧ e ∉ H := by
      intro t
      obtain ⟨a,b⟩ := mem_sdiff.mp t.property
      exact not_subset.mp (fun k => b (mem_filter.mpr ⟨a,k⟩))
    choose f hf nh using hh
    rw [← card_attach]
    apply card_le_card_of_injOn f
    · intro t _
      exact mem_sdiff.mpr ⟨(mem_trianglesOn.mp (hP.1.1 (mem_sdiff.mp t.property).1)).2 (hf t),nh t⟩
    intro t _ u _ eq
    apply Subtype.ext
    by_contra ne
    exact disjoint_left.mp (hP.1.2 (mem_sdiff.mp t.property).1 (mem_sdiff.mp u.property).1 ne)
      (hf t) (eq.symm ▸ hf u)
  have := card_sdiff_add_card_eq_card p
  have := card_sdiff_add_card_eq_card (show A ⊆ P from filter_subset _ _)
  have a : #A ≤ pk H := h.card_le
  have := (show #P = pk G from hP.card_eq)
  omega

/-- The six triples off one line of a Fano plane. -/
theorem six_fano (s : Simple G) {a b c d z : V}
    (axy : x ≠ y) (axz : x ≠ z) (ayz : y ≠ z)
    (ab : s(a,b) ∈ G) (ac : s(a,c) ∈ G) (ad : s(a,d) ∈ G)
    (bc : s(b,c) ∈ G) (bd : s(b,d) ∈ G) (cd : s(c,d) ∈ G)
    (xa : s(x,a) ∈ G) (xb : s(x,b) ∈ G) (xc : s(x,c) ∈ G) (xd : s(x,d) ∈ G)
    (ya : s(y,a) ∈ G) (yb : s(y,b) ∈ G) (yc : s(y,c) ∈ G) (yd : s(y,d) ∈ G)
    (za : s(z,a) ∈ G) (zb : s(z,b) ∈ G) (zc : s(z,c) ∈ G) (zd : s(z,d) ∈ G) :
    6 ≤ pk G := by
  let B := triangleEdges z a b ∪ triangleEdges z c d
  have p : B ⊆ G := by
    apply union_subset <;> simp [triangleEdges,insert_subset_iff, *]
  have k : 2 ≤ pk B := two_tri (s.mono p) (a := z) (b := a) (c := b) (d := c) (e := d)
    (by simp [B]) (by simp [B]) (by simp [B]) (by simp [B]) (by simp [B]) (by simp [B])
    (s.ne ac) (s.ne ad) (s.ne bc) (s.ne bd)
  have t := s.ne ab;have t1 := s.ne ac;have t2 := s.ne ad
  have t3 := s.ne bc;have t4 := s.ne bd;have t5 := s.ne cd
  have t6 := s.ne xa;have t7 := s.ne xb;have t8 := s.ne xc;have t9 := s.ne xd
  have u := s.ne ya;have u1 := s.ne yb;have u2 := s.ne yc;have u3 := s.ne yd
  have u4 := s.ne za;have u5 := s.ne zb;have u6 := s.ne zc;have u7 := s.ne zd
  have h : 4 ≤ pk (G \ B) := by
    apply oct (s.mono sdiff_subset) axy t t5 <;>
      simp only [B,mem_sdiff,mem_union,mem_triangleEdges,Sym2.eq_iff] <;> grind only
  exact (Nat.add_le_add k h).trans (pk_add
    (disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h) p sdiff_subset)

def complete (S : Finset V) := S.sym2 \ S.image (fun i => s(i,i))

@[simp] theorem mem_complete : s(x,y) ∈ complete S ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  simp [complete]
  grind

theorem sub_complete (s : Simple G) (o : On G S) : G ⊆ complete S := by
  intro e he
  induction e using Sym2.ind with
  | _ a b => exact mem_complete.mpr ⟨(o.ends he).1,(o.ends he).2,s.ne he⟩

theorem ten_edges (n : #S = 5) : #(complete S) = 10 := by
  have p : S.image (fun i => s(i,i)) ⊆ S.sym2 := image_subset_iff.mpr (fun i h => mk_sym.mpr ⟨h,h⟩)
  have i : Function.Injective (fun i : V => s(i,i)) := by intro x y; simp
  rw [complete,card_sdiff_of_subset p,card_image_of_injective _ i,card_sym2,n]
  decide

theorem four_eq (h : #U = 4) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ U = {a,b,c,d} := by
  obtain ⟨a,A,ha,eq,t⟩ := card_eq_succ.mp h
  obtain ⟨b,c,d,bc,bd,cd,rfl⟩ := card_eq_three.mp t
  exact ⟨a,b,c,d,by simp at ha;tauto,by simp at ha;tauto,by simp at ha;tauto,bc,bd,cd,eq.symm⟩

theorem fano_loss (s : Simple F) (o : On F S) (five : #S = 5)
    (xs : x ∉ S) (ys : y ∉ S) (xy : x ≠ y) {W : Finset V}
    (zs : z ∈ S) (u : S.erase z ⊆ U) :
    #F + 6 ≤ pk (fan (fan F x U) y W) + 10 + #(S.erase z \ W) := by
  let R := S.erase z
  let B := fan (fan (complete S) x R) y R
  let A := fan (fan F x U) y W
  have t : #R = 4 := by rw [show R = S.erase z from rfl,card_erase_of_mem zs,five]
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,eq⟩ := four_eq t
  have si : a ∈ R ∧ b ∈ R ∧ c ∈ R ∧ d ∈ R := by simp [eq]
  have sp (v) (h : v ∈ R) : s(x,v) ∈ B ∧ s(y,v) ∈ B ∧ s(z,v) ∈ B := by
    obtain ⟨vz,vs⟩ := mem_erase.mp h
    exact ⟨mem_union_left _ (mem_union_right _ (spoke _ h)),mem_union_right _ (spoke _ h),
      mem_union_left _ (mem_union_left _ (mem_complete.mpr ⟨zs,vs,vz.symm⟩))⟩
  have simple : Simple B := by
    intro v h
    have out (i) (p : i ∉ S) (k : s(v,v) ∈ star i R) : False := by
      obtain ⟨j,hj,e⟩ := mem_image.mp k
      have := (mem_erase.mp hj).2
      have := Sym2.eq_iff.mp e
      grind only
    have k := (mem_union.mp h).resolve_right (out y ys)
    exact (mem_complete.mp ((mem_union.mp k).resolve_right (out x xs))).2.2 rfl
  have edge {i j} (hi : i ∈ R) (hj : j ∈ R) (ij : i ≠ j) : s(i,j) ∈ B :=
    mem_union_left _ (mem_union_left _ (mem_complete.mpr ⟨(mem_erase.mp hi).2,(mem_erase.mp hj).2,ij⟩))
  obtain ⟨a',b',c',d'⟩ := si
  have h := six_fano simple xy (show x ≠ z by grind only) (show y ≠ z by grind only)
    (edge a' b' ab) (edge a' c' ac) (edge a' d' ad) (edge b' c' bc) (edge b' d' bd) (edge c' d' cd)
    (sp _ a').1 (sp _ b').1 (sp _ c').1 (sp _ d').1
    (sp _ a').2.1 (sp _ b').2.1 (sp _ c').2.1 (sp _ d').2.1
    (sp _ a').2.2 (sp _ b').2.2 (sp _ c').2.2 (sp _ d').2.2
  have sub : B \ A ⊆ complete S \ F ∪ star y (R \ W) := by
    intro e he
    obtain ⟨b,n⟩ := mem_sdiff.mp he
    rcases mem_union.mp b with r|r
    · rcases mem_union.mp r with k|k
      · exact mem_union_left _ (mem_sdiff.mpr ⟨k,fun m => n (mem_union_left _ (mem_union_left _ m))⟩)
      obtain ⟨i,p,rfl⟩ := mem_image.mp k
      exact (n (mem_union_left _ (mem_union_right _ (spoke _ (u p))))).elim
    obtain ⟨i,p,rfl⟩ := mem_image.mp r
    exact mem_union_right _ (spoke _ (mem_sdiff.mpr ⟨p,fun iw => n (mem_union_right _ (spoke _ iw))⟩))
  have b := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (star_le _ _) _))
  have k := card_sdiff_add_card_eq_card (sub_complete s o)
  rw [ten_edges five] at k
  have := pk_loss (show B ∩ A ⊆ B from inter_subset_left)
  have := pk_mono (show B ∩ A ⊆ A from inter_subset_right)
  have := card_sdiff_add_card_inter B A
  change #F + 6 ≤ pk A + 10 + #(R \ W)
  omega

end
end TuzaFive
