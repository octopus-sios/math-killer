import Conjectures.TuzaFive.Core

/-! ## Spokes, lists and the bipartite part of a critical graph -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
structure Split (G : Ed V) (S T : Finset V) : Prop extends Critical G where
  five : #S = 5
  ends : On G (S ∪ T)
  sep : Disjoint S T
  live : ∀ x ∈ T, (nb G x).Nonempty

def Two (J : Ed V) := ∃ c : V → Bool, ∀ x y, s(x,y) ∈ J → c x ≠ c y

def A (G : Ed V) (S : Finset V) (x : V) := nb G x ∩ S
def J (G : Ed V) (T : Finset V) := inside G T
def q (D : Ed V) (x : V) := #(nb D x)
def MaxD (D : Ed V) (d : ℕ) := ∀ x, q D x ≤ d

variable {G D F : Ed V} {S T : Finset V} {x y z v : V}
@[simp] theorem mem_J : s(x,y) ∈ J G T ↔ s(x,y) ∈ G ∧ x ∈ T ∧ y ∈ T := mem_inside
@[simp] theorem mem_A : y ∈ A G S x ↔ s(x,y) ∈ G ∧ y ∈ S := by simp [A]

theorem Split.le (p : Split G S T) : cv G ≤ #(inside G S) + #(J G T) := by
  apply le_trans _ (card_union_le _ _)
  apply cover
  intro a b c ab ac bc
  have := p.ends.ends ab
  have := p.ends.ends ac
  simp only [mem_union,mem_inside,mem_J,ab,ac,bc,true_and] at *
  tauto

theorem Split.d (p : Split G S T) (hx : x ∈ T) :
    #(A G S x) + q (J G T) x = #(nb G x) := by
  have eq : nb (J G T) x = nb G x \ S := by
    ext y
    simp only [mem_nb, mem_J, mem_sdiff,hx,true_and]
    have d : y ∈ S → y ∉ T := fun h => disjoint_left.mp p.sep h
    have h : s(x,y) ∈ G → y ∈ S ∨ y ∈ T := fun h => mem_union.mp (p.ends.ends h).2
    tauto
  rw [q,eq,A,card_inter_add_card_sdiff]

theorem indep_link (b : Two D) (v : V) : Indep D (nb D v) := by
  obtain ⟨c,hc⟩ := b
  intro x hx y hy xy
  have := hc _ _ (mem_nb.mp hx)
  have := hc _ _ (mem_nb.mp hy)
  have := hc _ _ xy
  clear hc; cases u : c v <;> cases a : c x <;> cases i : c y <;> grind

theorem Split.lt (p : Split G S T) (b : Two (J G T)) (hx : x ∈ T) :
    q (J G T) x < #(A G S x) := by
  have d := p.d hx
  have := p.degree (p.live x hx)
  by_cases hn : (nb (J G T) x).Nonempty
  · have hh := p.indep (S := nb (J G T) x) (v := x)
      (fun _ h => mem_nb.mpr (mem_J.mp (mem_nb.mp h)).1) (by
        intro a ha i hi e
        exact indep_link b x _ ha _ hi (mem_J.mpr ⟨e,(mem_J.mp (mem_nb.mp ha)).2.2,
          (mem_J.mp (mem_nb.mp hi)).2.2⟩)) hn
    unfold q at *
    omega
  have ze : q (J G T) x = 0 := by rw [q, not_nonempty_iff_eq_empty.mp hn,card_empty]
  omega

theorem Split.three (p : Split G S T) (b : Two (J G T)) (hx : x ∈ T) :
    3 ≤ #(A G S x) := by
  have := p.lt b hx
  have := p.degree (p.live x hx)
  have := p.d hx
  omega

theorem q_zero (o : On D T) (h : x ∉ T) : q D x = 0 := by
  simp only [q,card_eq_zero]
  exact eq_empty_of_forall_notMem fun i hi => h (o.ends (mem_nb.mp hi)).1

theorem Split.four (p : Split G S T) (b : Two (J G T)) : MaxD (J G T) 4 := by
  intro v
  by_cases hv : v ∈ T
  · have := p.lt b hv
    have := card_le_card (show A G S v ⊆ S from inter_subset_right)
    have := p.five
    omega
  rw [q_zero (show On (J G T) T from inside_on G T) hv]
  decide

theorem Split.small (p : Split G S T) (b : Two (J G T)) (e : s(x,y) ∈ J G T)
    (t : #(A G S x) ≤ 3) : A G S x ⊆ A G S y := by
  obtain ⟨xy,hx,hy⟩ := mem_J.mp e
  have := p.lt b hx
  have := p.degree (p.live x hx)
  have := p.d hx
  have d : #(nb G x) = 5 := by omega
  have qx : #(nb (J G T) x) = 2 := by change q _ _ = _; omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #((nb (J G T) x).erase y) by
    rw [card_erase_of_mem (mem_nb.mpr e),qx];decide)
  obtain ⟨ne,hz⟩ := mem_erase.mp hz
  obtain ⟨xz,_,zt⟩ := mem_J.mp (mem_nb.mp hz)
  have no : s(y,z) ∉ G := fun h =>
    indep_link b x y (mem_nb.mpr e) z hz (mem_J.mpr ⟨h,hy,zt⟩)
  intro i hi
  obtain ⟨xi,is'⟩ := mem_A.mp hi
  have out := disjoint_left.mp p.sep is'
  exact mem_A.mpr ⟨p.rich d (mem_nb.mpr xz) (mem_nb.mpr xi) (mem_nb.mpr xy)
    (by grind) ne (by grind) no,is'⟩

theorem Split.lists (p : Split G S T) (b : Two (J G T)) (e : s(x,y) ∈ J G T) :
    3 ≤ #(A G S x ∩ A G S y) := by
  obtain ⟨_,hx,hy⟩ := mem_J.mp e
  by_cases h : #(A G S x) ≤ 3
  · rw [inter_eq_left.mpr (p.small b e h)]
    exact p.three b hx
  by_cases k : #(A G S y) ≤ 3
  · rw [inter_eq_right.mpr (p.small b (rev e) k)]
    exact p.three b hy
  have := card_union_add_card_inter (A G S x) (A G S y)
  have := card_le_card (show A G S x ∪ A G S y ⊆ S from union_subset
    inter_subset_right inter_subset_right)
  have := p.five
  omega

/-- Projections are used only to apply the coloring results, not to
count undirected edges. -/
theorem Two.orient (b : Two D) :
    ∃ l r : Sym2 V → V, (∀ e ∈ D, e = s(l e,r e)) ∧
      ∀ e ∈ D, ∀ i ∈ D, l e ≠ r i := by
  classical
  obtain ⟨c,hc⟩ := b
  have ex (e : Sym2 V) : ∃ a b, e = s(a,b) ∧ (e ∈ D → c a = false ∧ c b = true) := by
    induction e using Sym2.ind with
    | _ a b =>
      by_cases h : s(a,b) ∈ D
      · have := hc a b h
        cases u : c a <;> cases v : c b
        · grind
        · exact ⟨a,b,rfl,by simp [u,v]⟩
        · exact ⟨b,a,Sym2.eq_swap,by simp [u,v]⟩
        grind
      exact ⟨a,b,rfl,by simp [h]⟩
  choose l r he hp using ex
  exact ⟨l,r,fun e _ => he e,fun e a i k h =>
    Bool.false_ne_true (((hp e a).1.symm.trans (congrArg c h)).trans (hp i k).2)⟩

theorem fiber_bound {l r : Sym2 V → V} (h : ∀ e ∈ D, e = s(l e,r e)) (x : V) :
    #(row l D x) ≤ q D x := by
  apply card_le_card_of_injOn r
  · intro a ha
    obtain ⟨hd,eq⟩ := mem_row.mp ha
    apply mem_nb.mpr; rwa [← eq,← h a hd]
  intro a ha i hi eq
  obtain ⟨ad,ax⟩ := mem_row.mp ha
  obtain ⟨id,ix⟩ := mem_row.mp hi
  exact (h a ad).trans (by rw [ax,eq,← ix,← h i id])

theorem fiber_max {l r : Sym2 V → V} {d : ℕ} (h : ∀ e ∈ D, e = s(l e,r e))
    (sep : ∀ e ∈ D, ∀ i ∈ D, l e ≠ r i)
    (hl : Bdd l D d) (hr : Bdd r D d) : MaxD D d := by
  intro x
  by_cases u : x ∈ D.image l
  · obtain ⟨i,hi,ix⟩ := mem_image.mp u
    apply le_trans _ (hl x)
    apply card_le_card_of_injOn (fun y => s(x,y))
    · intro y hy
      have hd := mem_nb.mp hy
      have hh := Sym2.eq_iff.mp (h _ hd)
      have := sep _ hi _ hd
      exact mem_row.mpr ⟨hd,by grind⟩
    exact fun _ _ _ _ hh => Sym2.congr_right.mp hh
  apply le_trans _ (hr x)
  apply card_le_card_of_injOn (fun y => s(x,y))
  · intro y hy
    have hd := mem_nb.mp hy
    have hh := Sym2.eq_iff.mp (h _ hd)
    have : l s(x,y) ≠ x := fun k => u (mem_image.mpr ⟨_,hd,k⟩)
    exact mem_row.mpr ⟨hd,by grind⟩
  exact fun _ _ _ _ hh => Sym2.congr_right.mp hh


def Paint (G : Ed V) (S : Finset V) (D : Ed V) (f : Sym2 V → V) :=
  (∀ a b, s(a,b) ∈ D → f s(a,b) ∈ A G S a) ∧
  ∀ a b c, s(a,b) ∈ D → s(a,c) ∈ D → f s(a,b) = f s(a,c) → b = c

theorem Two.cut (b : Two D) (h : MaxD D 4) :
    ∃ B ⊆ D, MaxD B 3 ∧ #D - #D / 4 ≤ #B := by
  obtain ⟨l,r,he,sep⟩ := b.orient
  obtain ⟨B,hb,hl,hr,n⟩ := discard (d := 3) (l := l) (r := r)
    (fun x => (fiber_bound he x).trans (h x))
    (fun x => (fiber_bound (D := D) (l := r) (r := l) (fun e p => (he e p).trans Sym2.eq_swap) x).trans (h x))
  exact ⟨B,hb,fiber_max (fun i a => he _ (hb a)) (fun e p i q => sep _ (hb p) _ (hb q)) hl hr,n⟩

theorem Split.color (p : Split G S T) (b : Two (J G T)) (sub : D ⊆ J G T)
    (h : MaxD D 3) : ∃ f, Paint G S D f := by
  have hn := card_pos.mp (show 0 < #S by rw [p.five]; decide)
  let : Nonempty V := ⟨hn.choose⟩
  have tb : Two D := by
    obtain ⟨c,hc⟩ := b
    exact ⟨c,fun a b e => hc a b (sub e)⟩
  obtain ⟨l,r,he,sep⟩ := tb.orient
  obtain ⟨f,hf,cf⟩ := galvin (d := 3) (l := l) (r := r) (D := D)
    (fun x => (fiber_bound he x).trans (h x))
    (fun x => (fiber_bound (D := D) (l := r) (r := l) (fun i k => (he i k).trans Sym2.eq_swap) x).trans (h x))
    (fun e => A G S (l e) ∩ A G S (r e))
    (fun i k => p.lists b (by rw [← he i k]; exact sub k))
  refine ⟨f,?_,?_⟩
  · intro a i k
    have := mem_inter.mp (cf _ k)
    rcases Sym2.eq_iff.mp (he _ k) with hh|hh <;> grind only
  intro a i j k t eq
  suffices s(a,i) = s(a,j) from Sym2.congr_right.mp this
  apply hf k t eq
  have u := Sym2.eq_iff.mp (he _ k)
  have w := Sym2.eq_iff.mp (he _ t)
  have := sep _ k _ t; have := sep _ t _ k
  grind only


variable {f : Sym2 V → V}
def used (D : Ed V) (f : Sym2 V → V) (x : V) :=
  (nb D x).image (fun y => f s(x,y))

theorem Paint.both (c : Paint G S D f) (h : s(x,y) ∈ D) :
    f s(x,y) ∈ A G S y := by
  rw [Sym2.eq_swap]
  exact c.1 _ _ (rev h)

theorem Split.packed (p : Split G S T) (sub : D ⊆ J G T) (c : Paint G S D f)
    (a : F ⊆ G) (avoidJ : ∀ x y, s(x,y) ∈ D → s(x,y) ∉ F)
    (avoidS : ∀ x y, s(x,y) ∈ D → s(x,f s(x,y)) ∉ F) :
    #D + pk F ≤ pk G := by
  induction D using Finset.strongInductionOn generalizing F with
  | _ D ih =>
    by_cases hn : 0 < #D
    case neg =>
      rw [show #D = 0 by omega,zero_add]
      exact pk_mono a
    obtain ⟨x,y,xy⟩ := edge_of_pos hn
    obtain ⟨g,xt,yt⟩ := mem_J.mp (sub xy)
    let z := f s(x,y)
    have xz := mem_A.mp (c.1 _ _ xy)
    have yz := mem_A.mp (c.both xy)
    let H := triangleEdges x y z
    have hg : H ⊆ G := by simp [H,triangleEdges,z,insert_subset_iff,g,xz.1,yz.1]
    have one : 1 ≤ pk H := tri_pk (p.simple.mono hg) (x := x) (y := y) (z := z)
      (by simp [H]) (by simp [H]) (by simp [H])
    have dj : Disjoint H F := by
      have ny := avoidS _ _ (rev xy)
      rw [Sym2.eq_swap (a := y) (b := x)] at ny
      simp [H,triangleEdges,z,avoidJ _ _ xy,avoidS _ _ xy,ny]
    have add := pk_add dj (G := H ∪ F) subset_union_left subset_union_right
    have rm := erase_subset s(x,y) D
    have small : Paint G S (D.erase s(x,y)) f :=
      ⟨fun i j h => c.1 _ _ (rm h),fun i j k u w => c.2 _ _ _ (rm u) (rm w)⟩
    have step : #(D.erase s(x,y)) + pk (H ∪ F) ≤ pk G := by
      apply ih _ (erase_ssubset xy) (rm.trans sub) small (union_subset hg a)
      · intro i j ij e
        have := (mem_erase.mp ij).1
        obtain ⟨_,it,jt⟩ := mem_J.mp (sub (rm ij))
        have no : z ∉ T := disjoint_left.mp p.sep xz.2
        have e' : s(i,j) ∈ H := (mem_union.mp e).resolve_right (avoidJ _ _ (rm ij))
        simp only [H,mem_triangleEdges,Sym2.eq_iff] at e'
        grind only [Sym2.eq_iff]
      intro i j ij e
      have e' : s(i,f s(i,j)) ∈ H := (mem_union.mp e).resolve_right (avoidS _ _ (rm ij))
      have neq := (mem_erase.mp ij).1
      have it := (mem_J.mp (sub (rm ij))).2.1
      have no : z ∉ T := disjoint_left.mp p.sep xz.2
      have no' : f s(i,j) ∉ T := disjoint_left.mp p.sep (mem_A.mp (c.1 _ _ (rm ij))).2
      have k : (i = x ∨ i = y) ∧ f s(i,j) = z := by
        simp only [H,mem_triangleEdges,Sym2.eq_iff] at e'
        grind only
      rcases k.1 with rfl|rfl
      · exact neq (Sym2.congr_right.mpr (c.2 _ _ _ (rm ij) xy k.2))
      have eq : f s(i,j) = f s(i,x) := k.2.trans (congrArg f Sym2.eq_swap)
      exact neq ((Sym2.congr_right.mpr (c.2 _ _ _ (rm ij) (rev xy) eq)).trans Sym2.eq_swap)
    have := card_erase_add_one xy
    omega

def free (G : Ed V) (S : Finset V) (D : Ed V) (f : Sym2 V → V) (x : V) :=
  A G S x \ used D f x

theorem Split.extra (p : Split G S T) (sub : D ⊆ J G T) (c : Paint G S D f)
    (_hv : v ∈ T) :
    #D + pk (inside G S ∪ star v (free G S D f v)) ≤ pk G := by
  apply p.packed sub c
  · apply union_subset (inside_sub G S)
    exact image_subset_iff.mpr (fun _ k => (mem_A.mp (mem_sdiff.mp k).1).1)
  · intro a b e hi
    obtain ⟨_,at',bt⟩ := mem_J.mp (sub e)
    rcases mem_union.mp hi with m|m
    · exact disjoint_left.mp p.sep (mem_inside.mp m).2.1 at'
    obtain ⟨w,hw,eq⟩ := mem_image.mp m
    have no := disjoint_left.mp p.sep (mem_A.mp (mem_sdiff.mp hw).1).2
    rcases Sym2.eq_iff.mp eq with u|u <;> grind only
  intro a b e hi
  have at' := (mem_J.mp (sub e)).2.1
  rcases mem_union.mp hi with m|m
  · exact disjoint_left.mp p.sep (mem_inside.mp m).2.1 at'
  obtain ⟨w,hw,eq⟩ := mem_image.mp m
  have no := disjoint_left.mp p.sep (mem_A.mp (mem_sdiff.mp hw).1).2
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|u
  · exact (mem_sdiff.mp hw).2 (mem_image_of_mem _ (mem_nb.mpr e))
  grind only

theorem Split.gain (p : Split G S T) (sub : D ⊆ J G T) (c : Paint G S D f) :
    2 * (#D + pk (inside G S)) < #(inside G S) + #(J G T) := by
  have l : #D + pk (inside G S) ≤ pk G := p.packed sub c (inside_sub _ _)
    (fun _ _ h e => disjoint_left.mp p.sep (mem_inside.mp e).2.1 (mem_J.mp (sub h)).2.1)
    (fun _ _ h e => disjoint_left.mp p.sep (mem_inside.mp e).2.1 (mem_J.mp (sub h)).2.1)
  exact (Nat.mul_le_mul_left _ l).trans_lt (p.bad.trans_le p.le)

theorem Split.limit (p : Split G S T) (sub : D ⊆ J G T) (c : Paint G S D f) :
    2 * #D < #(J G T) + 6 := by
  have := p.gain sub c
  have := cost (p.simple.mono (inside_sub G S)) (inside_on G S) p.five
  omega

theorem Split.nine (p : Split G S T) (b : Two (J G T)) : #(J G T) ≤ 9 := by
  obtain ⟨D,s,h,n⟩ := b.cut (p.four b)
  obtain ⟨f,c⟩ := p.color b s h
  have := p.limit s c
  omega
end
end TuzaFive

