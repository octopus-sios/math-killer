import Conjectures.TuzaFive.Critical

/-! ## Packing inside a five-vertex set -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G F : Ed V} {S A B : Finset V} {x y z v : V}

def inside (G : Ed V) (S : Finset V) := G ∩ S.sym2
def On (F : Ed V) (S : Finset V) := F ⊆ S.sym2
@[simp] theorem mk_sym : s(x,y) ∈ S.sym2 ↔ x ∈ S ∧ y ∈ S := by
  simp [mem_sym2_iff,Sym2.mem_iff]
@[simp] theorem mem_inside : s(x,y) ∈ inside G S ↔ s(x,y) ∈ G ∧ x ∈ S ∧ y ∈ S := by
  simp [inside]
theorem inside_sub (G : Ed V) (S : Finset V) : inside G S ⊆ G := inter_subset_left
theorem inside_on (G : Ed V) (S : Finset V) : On (inside G S) S := inter_subset_right
theorem On.mono (h : On G S) (s : F ⊆ G) : On F S := s.trans h
theorem On.ends (h : On G S) (e : s(x,y) ∈ G) : x ∈ S ∧ y ∈ S := mk_sym.mp (h e)

theorem bound (s : Simple G) (o : On G S) :
    #G + #S ≤ (#S+1).choose 2 := by
  let D := S.image (fun i => s(i,i))
  have sub : G ∪ D ⊆ S.sym2 := union_subset o (image_subset_iff.mpr (fun i hi => mk_sym.mpr ⟨hi,hi⟩))
  have dj : Disjoint G D := by
    refine disjoint_left.mpr ?_
    intro e he hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact s _ he
  have eq : #D = #S := card_image_of_injective _ (fun i j h => by simpa [Sym2.eq_iff] using h)
  simpa only [card_union_of_disjoint dj,eq,card_sym2] using card_le_card sub

theorem ten (s : Simple G) (o : On G S) (h : #S = 5) : #G ≤ 10 := by
  have := bound s o
  rw [h] at this
  norm_num [Nat.choose] at this
  omega

theorem edge_of_pos (h : 0 < #G) : ∃ a b, s(a,b) ∈ G := by
  obtain ⟨e,he⟩ := card_pos.mp h
  induction e using Sym2.ind with | _ a b => exact ⟨a,b,he⟩

theorem two_tri {a b c d e : V} (s : Simple G)
    (ab : s(a,b) ∈ G) (ac : s(a,c) ∈ G) (bc : s(b,c) ∈ G)
    (ad : s(a,d) ∈ G) (ae : s(a,e) ∈ G) (de : s(d,e) ∈ G)
    (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) :
    2 ≤ pk G := by
  have p : triangleEdges a b c ⊆ G := by simp [triangleEdges,insert_subset_iff,ab,ac,bc]
  have q : triangleEdges a d e ⊆ G := by simp [triangleEdges,insert_subset_iff,ad,ae,de]
  have dj : Disjoint (triangleEdges a b c) (triangleEdges a d e) := by
    have := s.ne ab; have := s.ne ac; have := s.ne ad; have := s.ne ae
    simp only [disjoint_left,mem_triangleEdges]
    grind [Sym2.eq_iff]
  apply le_trans _ (pk_add dj p q)
  exact Nat.add_le_add (tri_pk (s.mono p) (x := a) (y := b) (z := c) (by simp) (by simp) (by simp))
    (tri_pk (s.mono q) (x := a) (y := d) (z := e) (by simp) (by simp) (by simp))

def wt (G : Ed V) (x y : V) := if s(x,y) ∈ G then 1 else 0
theorem wt_le (G : Ed V) (x y : V) : wt G x y ≤ 1 := by unfold wt; split <;> decide

theorem enumerate (h : #S = 5) (xS : x ∈ S) (yS : y ∈ S) (xy : x ≠ y) :
    ∃ a b c, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧
      x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {x,y,a,b,c} := by
  let D := S \ {x,y}
  have sub : ({x,y} : Finset V) ⊆ S := by simp [insert_subset_iff,xS,yS]
  have eq : #D = 3 := by simp [D,card_sdiff_of_subset sub,xy,h]
  obtain ⟨a,b,c,ab,ac,bc,eq'⟩ := card_eq_three.mp eq
  have hd : a ∈ D ∧ b ∈ D ∧ c ∈ D := by simp [eq']
  simp [D] at hd
  refine ⟨a,b,c,by grind,by grind,by grind,?_⟩
  have := sdiff_union_of_subset sub
  rw [show S \ {x,y} = _ from eq'] at this
  refine ⟨by grind,by grind,by grind,by grind,by grind,by grind,ab,ac,bc,?_⟩
  rw [← this]
  ext; simp; tauto

theorem edge_count (s : Simple G) {a b c d e : V} (o : On G {a,b,c,d,e}) :
    #G ≤ wt G a b + wt G a c + wt G a d + wt G a e + wt G b c +
      wt G b d + wt G b e + wt G c d + wt G c e + wt G d e := by
  let T (u v : V) := ({s(u,v)} : Ed V) ∩ G
  have cardT (u v : V) : #(T u v) ≤ wt G u v := by
    unfold wt
    split
    · exact (card_le_card inter_subset_left).trans (card_singleton _).le
    · simp [T, singleton_inter_of_notMem, *]
  have ss : G ⊆ T a b ∪ T a c ∪ T a d ∪ T a e ∪ T b c ∪
      T b d ∪ T b e ∪ T c d ∪ T c e ∪ T d e := by
    intro i hi
    induction i using Sym2.ind with
    | _ u v =>
      have := o.ends hi
      have := s.ne hi
      simp only [mem_insert,mem_singleton] at *
      simp only [T,mem_union,mem_inter,mem_singleton,hi,Sym2.eq_iff]
      grind
  apply (card_le_card ss).trans
  repeat' first | exact cardT _ _ | apply (card_union_le _ _).trans; apply Nat.add_le_add

theorem eight (s : Simple G) (o : On G S) (h : #S = 5) (n : 8 ≤ #G) :
    2 ≤ pk G := by
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < #S by omega)
  obtain ⟨a,b,c,_,_,_,xa,xb,xc,ya,yb,yc,ab,ac,bc,rfl⟩ := enumerate h hx hy xy
  have cnt := edge_count s o
  by_contra hn
  have no (u v w i j : V) (p : v ≠ i) (q : v ≠ j) (r : w ≠ i) (t : w ≠ j) :
      wt G u v + wt G u w + wt G v w + wt G u i + wt G u j + wt G i j ≤ 5 := by
    have imp : s(u,v) ∈ G → s(u,w) ∈ G → s(v,w) ∈ G → s(u,i) ∈ G → s(u,j) ∈ G → s(i,j) ∈ G → False :=
      fun h1 h2 h3 h4 h5 h6 => hn (two_tri s h1 h2 h3 h4 h5 h6 p q r t)
    unfold wt
    grind

  have := no x y c a b (by grind) (by grind) (by grind) (by grind)
  have := no x a c y b (by grind) (by grind) (by grind) (by grind)
  have := no x b c y a (by grind) (by grind) (by grind) (by grind)
  have := no y x c a b (by grind) (by grind) (by grind) (by grind)
  have := no y a c x b (by grind) (by grind) (by grind) (by grind)
  have := no y b c x a (by grind) (by grind) (by grind) (by grind)
  have := no a x c y b (by grind) (by grind) (by grind) (by grind)
  have := no a y c x b (by grind) (by grind) (by grind) (by grind)
  have := no a b c x y (by grind) (by grind) (by grind) (by grind)
  have := no b x c y a (by grind) (by grind) (by grind) (by grind)
  have := no b y c x a (by grind) (by grind) (by grind) (by grind)
  have := no b a c x y (by grind) (by grind) (by grind) (by grind)
  have := no c x b y a (by grind) (by grind) (by grind) (by grind)
  have := no c y b x a (by grind) (by grind) (by grind) (by grind)
  have := no c a b x y (by grind) (by grind) (by grind) (by grind)
  have sw (a b : V) : wt G a b = wt G b a := by unfold wt; rw [Sym2.eq_swap (a := a)]
  have := wt_le G x y
  have := wt_le G x a
  have := wt_le G x b
  have := wt_le G x c
  have := wt_le G y a
  have := wt_le G y b
  have := wt_le G y c
  have := wt_le G a b
  have := wt_le G a c
  have := wt_le G b c
  simp only [sw] at *
  grind

theorem seven (s : Simple G) (o : On G S) (h : #S = 5) (n : 7 ≤ #G)
    (hx : x ∈ S) (hy : y ∈ S) (xy : x ≠ y) :
    ∃ u v w, (u = x ∨ u = y) ∧ s(u,v) ∈ G ∧ s(u,w) ∈ G ∧ s(v,w) ∈ G := by
  obtain ⟨a,b,c,_,_,_,xa,xb,xc,ya,yb,yc,ab,ac,bc,rfl⟩ := enumerate h hx hy xy
  have cnt := edge_count s o
  by_contra! hn
  have no (u v w : V) (hu : u = x ∨ u = y) : wt G u v + wt G u w + wt G v w ≤ 2 := by
    have := hn u v w hu
    unfold wt
    grind
  have := no x a b (.inl rfl)
  have := no x a c (.inl rfl)
  have := no x b c (.inl rfl)
  have := no y a b (.inr rfl)
  have := no y a c (.inr rfl)
  have := no y b c (.inr rfl)
  have := no x y a (.inl rfl)
  have := no x y b (.inl rfl)
  have := no x y c (.inl rfl)
  have := wt_le G x y; have := wt_le G a b; have := wt_le G a c; have := wt_le G b c
  omega

theorem cost (s : Simple G) (o : On G S) (h : #S = 5) :
    #G ≤ 2 * pk G + 6 := by
  have := ten s o h
  by_cases n : 8 ≤ #G
  · have := eight s o h n
    omega
  by_cases n' : 7 ≤ #G
  · obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < #S by omega)
    obtain ⟨u,v,w,_,p,q,r⟩ := seven s o h n' hx hy xy
    have := tri_pk s p q r
    omega
  omega

theorem avoid (s : Simple G) (o : On G S) (h : #S = 5)
    (n : 7 ≤ #G) {e f : Sym2 V} (ne : e ≠ f) :
    1 ≤ pk (G.erase e) ∨ 1 ≤ pk (G.erase f) := by
  have ex (p : V) (hp : p ∈ S) (q : V) (hq : q ∈ S) (pq : p ≠ q) :
      ∃ U : Finset V, U ⊆ S ∧ #U = 3 ∧ (p ∈ U ∨ q ∈ U) ∧
        (1 ≤ pk (G.erase e) ∨ e ∈ U.sym2) ∧ (1 ≤ pk (G.erase f) ∨ f ∈ U.sym2) := by
    obtain ⟨u,v,w,or,p1,p2,p3⟩ := seven s o h n hp hq pq
    let U : Finset V := {u,v,w}
    have a (g : Sym2 V) : 1 ≤ pk (G.erase g) ∨ g ∈ U.sym2 := by
      by_cases hg : g ∈ U.sym2
      · exact .inr hg
      exact .inl (tri_pk (s.mono (erase_subset _ _)) (x := u) (y := v) (z := w)
        (mem_erase.mpr ⟨by rintro rfl; simp [U] at hg,p1⟩)
        (mem_erase.mpr ⟨by rintro rfl; simp [U] at hg,p2⟩)
        (mem_erase.mpr ⟨by rintro rfl; simp [U] at hg,p3⟩))
    obtain ⟨uS,vS⟩ := o.ends p1
    have wS := (o.ends p2).2
    exact ⟨U,by simp [U,insert_subset_iff,uS,vS,wS],by simp [U,s.ne p1,s.ne p2,s.ne p3],
      by rcases or with rfl|rfl <;> simp [U],a e,a f⟩
  by_contra! hn
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < #S by omega)
  obtain ⟨U,us,cu,_,eu,fu⟩ := ex a ha b hb ab
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (show 1 < #(S \ U) by rw [card_sdiff_of_subset us];omega)
  obtain ⟨W,ws,cw,hit,ew,fw⟩ := ex p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1 pq
  have lt : #(U ∩ W) ≤ 2 := by
    have ss : U ∩ W ⊂ W := by
      refine ⟨inter_subset_right, fun k => ?_⟩
      rcases hit with hit|hit
      · exact (mem_sdiff.mp hp).2 (mem_inter.mp (k hit)).1
      exact (mem_sdiff.mp hq).2 (mem_inter.mp (k hit)).1
    have := card_lt_card ss
    omega
  have sub : ({e,f} : Ed V) ⊆ (U ∩ W).sym2 := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_sym2_iff,mem_inter]
    simp only [mem_sym2_iff] at eu fu ew fw
    exact ⟨fun i hi => ⟨eu.resolve_left hn.1.not_ge _ hi,ew.resolve_left hn.1.not_ge _ hi⟩,
      fun i hi => ⟨fu.resolve_left hn.2.not_ge _ hi,fw.resolve_left hn.2.not_ge _ hi⟩⟩
  by_cases he : e ∈ G
  · by_cases hf : f ∈ G
    · have h' := bound (s.mono (show ({e,f} : Ed V) ⊆ G by simp [insert_subset_iff,he,hf])) sub
      rw [card_pair ne] at h'
      interval_cases hc : #(U ∩ W) <;> norm_num [hc,Nat.choose] at h'
    rw [erase_eq_of_notMem hf] at hn
    have := cost s o h
    omega
  rw [erase_eq_of_notMem he] at hn
  have := cost s o h
  omega

end
end TuzaFive
