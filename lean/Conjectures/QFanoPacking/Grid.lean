import Conjectures.QFanoPacking.Quad

/-! For a chosen isotropic spread S, the other isotropic lines D form the nodes
of a cubic graph. Each quotient point is on two nodes and gives an edge.
We prove the girth bound directly and use it to force at least two doubled
points among any five nodes. In particular S has no disjoint isotropic spread. -/

noncomputable section
open Finset Submodule
open scoped Classical
namespace QFanoPacking
attribute [local instance] Fintype.ofFinite
set_option linter.unusedSectionVars false
variable {E : Type*} [AddCommGroup E] [Module 𝔽 E] [Finite E]

variable {R P Q U F A B C : Space E} {S T D : Finset (Space E)} {b : Form E}

def adj (R A B : Space E) := A ≠ B ∧ ∃ P ∈ points R A, P ≤ B
lemma adj.rev (a : adj R A B) : adj R B A := by
  obtain ⟨n,P,p,u⟩ := a
  exact ⟨n.symm,P,mq.mpr ⟨(mq.mp p).1,(mq.mp p).2.1,u⟩,(mq.mp p).2.2⟩
lemma node.three (a : node b R F A) : #(points R A) = 3 := cq a.1 a.2.2.1
lemma node.inter (a : node b R F A) (c : node b R F B) (n : A ≠ B) :
    cnt (points R A) (· ≤ B) ≤ 1 := by
  apply cle.mpr
  intro P p u Q q v
  by_contra r
  exact n ((tie p q r (mq.mp p).2.2 (mq.mp q).2.2 a.2.2.1).symm.trans (tie p q r u v c.2.2.1))
lemma node.inc (a : node b R F A) (c : node b R F B) (n : A ≠ B) :
    cnt (points R A) (· ≤ B) = if adj R A B then 1 else 0 := by
  have ub := a.inter c n
  have : adj R A B ↔ 0 < cnt (points R A) (· ≤ B) := by
    rw [adj,and_iff_right n,cpos]
  rw [this]; split <;> omega

lemma node.meet (a : node b R F A) (c : node b R F B) (n : A ≠ B)
    (p : P ∈ points R F) (u : P ≤ A) (v : P ≤ B) :
    A ⊓ B = P := by
  have t := strict (inf_le_left : A ⊓ B ≤ A) (fun h => n (de (inf_eq_left.mp h)
    (by rw [a.2.2.1,c.2.2.1])))
  exact (de (le_inf u v) (by rw [(mq.mp p).2.1]; rw [a.2.2.1] at t; omega)).symm

lemma node.transfer (_a : node b R F A) (p : P ∈ points R F) (u : P ≤ A) : P ∈ points R A :=
  mq.mpr ⟨(mq.mp p).1,(mq.mp p).2.1,u⟩

lemma node.left (a : node b R F A) (p : P ∈ points R A) : P ∈ points R F := qmono a.2.1 p

lemma node.unique (a : node b R F A) (c : node b R F B)
    (e : node b R F C) (n : B ≠ C) (p : P ∈ points R F) (u : P ≤ B) (v : P ≤ C)
    (i : adj R A B) (j : adj R A C) (w : Quad b R F) : P ≤ A := by
  obtain ⟨_,Q,q,s⟩ := i
  obtain ⟨_,U,r,t⟩ := j
  by_cases l : Q = U
  · subst U
    have := c.meet e n (a.left q) s t
    rw [← this] at q
    exact (le_inf u v).trans (mq.mp q).2.2
  rw [← w.self_perp a.2.2.2 a.2.1 a.2.2.1]
  intro x hx
  have g : A ≤ (b x).ker := by
    rw [← tie q r l (mq.mp q).2.2 (mq.mp r).2.2 a.2.2.1]
    exact sup_le (fun _ hy => c.2.2.2 (u hx) (s hy)) (fun _ hy => e.2.2.2 (v hx) (t hy))
  exact mo.mpr ⟨(mq.mp p).2.2 hx,fun _ hy => g hy⟩

def spread (b : Form E) (R F : Space E) (S : Finset (Space E)) :=
  (∀ A ∈ S, node b R F A) ∧ ∀ P ∈ points R F, cnt S (P ≤ ·) = 1

structure Grid (b : Form E) (R F : Space E) (S D : Finset (Space E)) : Prop
    extends Quad b R F where
  sp : spread b R F S
  rest : ∀ A, A ∈ D ↔ node b R F A ∧ A ∉ S

lemma grid_of (w : Quad b R F) (s : spread b R F S) : ∃ D, Grid b R F S D :=
  ⟨univ.filter (fun A => node b R F A ∧ A ∉ S),w,s,fun _ => by simp⟩

lemma total_nodes (l : ∀ A ∈ T, node b R F A) :
    ∑ P ∈ points R F, cnt T (P ≤ ·) = #T * 3 := by
  rw [flip (points R F) T (· ≤ ·)]
  apply se
  intro A h
  have q : (points R F).filter (· ≤ A) = points R A := by
    ext; simp; exact ⟨fun ⟨⟨i,j,_⟩,k⟩ => ⟨i,j,k⟩,
      fun ⟨i,j,k⟩ => ⟨⟨i,j,k.trans (l _ h).2.1⟩,k⟩⟩
  rw [cnt,q,(l _ h).three]

lemma adj_count (a : node b R F A) (l : ∀ B ∈ T, node b R F B) (n : A ∉ T) :
    cnt T (adj R A) = ∑ P ∈ points R A, cnt T (P ≤ ·) := by
  rw [flip (points R A) T (· ≤ ·)]
  have g : ∀ B ∈ T, cnt (points R A) (· ≤ B) = if adj R A B then 1 else 0 :=
    fun B h => a.inc (l _ h) (by rintro rfl; contradiction)
  rw [sum_congr rfl g,ind]

namespace Grid
variable (g : Grid b R F S D)
include g
lemma nd (h : A ∈ D) : node b R F A := ((g.rest A).mp h).1
lemma ns (h : A ∈ D) : A ∉ S := ((g.rest A).mp h).2

lemma deg (p : P ∈ points R F) : cnt D (P ≤ ·) = 2 := by
  have eq : S.filter (P ≤ ·) ∪ D.filter (P ≤ ·) =
      univ.filter (fun A => node b R F A ∧ P ≤ A) := by
    ext A; simp [g.rest]; by_cases h : A ∈ S
    · simp [h,g.sp.1 A h]
    · simp [h]
  have z : Disjoint (S.filter (P ≤ ·)) (D.filter (P ≤ ·)) :=
    disjoint_left.mpr fun _ h j => g.ns (mem_filter.mp j).1 (mem_filter.mp h).1
  have t := g.degree p
  have u := g.sp.2 _ p
  rw [← eq,card_union_of_disjoint z] at t
  unfold cnt at *; omega

lemma sizes : #S = 5 ∧ #D = 10 := by
  have t := total_nodes g.sp.1
  have u := total_nodes (fun _ h => g.nd h)
  rw [se g.sp.2,cq g.sub g.dim] at t
  rw [se (fun _ h => g.deg h),cq g.sub g.dim] at u; omega

lemma nbr (h : A ∈ D) : cnt S (adj R A) = 3 := by
  rw [adj_count (g.nd h) g.sp.1 (g.ns h),se (s:=points R A)
    (f:=fun P => cnt S (P ≤ ·)) (fun _ p => g.sp.2 _ ((g.nd h).left p)),(g.nd h).three]

lemma erase_deg (h : A ∈ D) (p : P ∈ points R A) : cnt (D.erase A) (P ≤ ·) = 1 := by
  have e := g.deg ((g.nd h).left p)
  unfold cnt at *
  rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨h,(mq.mp p).2.2⟩),e]

lemma cubic (h : A ∈ D) : cnt D (adj R A) = 3 := by
  have t := adj_count (g.nd h) (T:=D.erase A)
    (fun _ j => g.nd (mem_erase.mp j).2) (notMem_erase _ _)
  rw [se (fun _ p => g.erase_deg h p),(g.nd h).three,mul_one] at t
  unfold cnt at *
  rwa [filter_erase,erase_eq_of_notMem (by simp [adj])] at t

lemma no_tri (a : A ∈ D) (c : B ∈ D) (e : C ∈ D)
    (i : adj R A B) (j : adj R A C) (l : adj R B C) : False := by
  obtain ⟨n,P,p,v⟩ := l
  have u := (mq.mp p).2.2
  have x := (g.nd c).left p
  have z := (g.nd a).unique (g.nd c) (g.nd e) n x u v i j g.toQuad
  obtain ⟨_,_,r⟩ := uniq.mp (g.erase_deg a ((g.nd a).transfer x z))
  exact n ((r _ ⟨mem_erase.mpr ⟨i.1.symm,c⟩,u⟩).trans
    (r _ ⟨mem_erase.mpr ⟨j.1.symm,e⟩,v⟩).symm)

lemma no_square {L : Space E} (a : A ∈ D) (c : B ∈ D) (i : C ∈ D) (j : L ∈ D)
    (n : A ≠ B) (r : adj R A C) (s : adj R B C) (t : adj R A L) (u : adj R B L) :
    C = L := by
  by_contra v
  have dis : ¬ adj R A B := fun h => g.no_tri a c i h r s
  obtain ⟨P,p,h⟩ := r.rev.2
  obtain ⟨Q,q,k⟩ := s.rev.2
  have gP := (g.nd i).left p
  have gQ := (g.nd i).left q
  obtain ⟨X,x⟩ := card_pos.mp (show 0 < #((points R C) \ {P,Q}) by
    have := card_le_card (s:=points R C) (t:=(points R C \ {P,Q}) ∪ {P,Q})
      (by intro Z hz; simp only [mem_union,mem_sdiff]; tauto)
    have := card_union_le (points R C \ {P,Q}) {P,Q}
    have := card_insert_le P {Q}
    rw [card_singleton] at this
    have := (g.nd i).three; omega)
  simp at x
  have xc : X ∈ points R C := mq.mpr x.1
  have noA : ¬ X ≤ A := fun xa => x.2.1
    (cle.mp ((g.nd i).inter (g.nd a) r.1.symm) X xc xa P p h)
  have noB : ¬ X ≤ B := fun xb => x.2.2
    (cle.mp ((g.nd i).inter (g.nd c) s.1.symm) X xc xb Q q k)
  obtain ⟨Y,y,l⟩ := cpos.mp (show 0 < cnt S (X ≤ ·) by
    rw [g.sp.2 _ ((g.nd i).left xc)]; decide)
  have iy : C ≠ Y := fun w => g.ns i (w.symm ▸ y)
  have ya : ¬ adj R A Y := fun m => noA ((g.nd a).unique (g.nd i) (g.sp.1 _ y)
    iy ((g.nd i).left xc) (mq.mp xc).2.2 l r m g.toQuad)
  have yb : ¬ adj R B Y := fun m => noB ((g.nd c).unique (g.nd i) (g.sp.1 _ y)
    iy ((g.nd i).left xc) (mq.mp xc).2.2 l s m g.toQuad)
  let M := (S.filter (adj R A)) ∩ (S.filter (adj R B))
  have big : 2 ≤ #M := by
    have z : S.filter (adj R A) ∪ S.filter (adj R B) ⊆ S.erase Y := by
      intro Z hz
      simp only [mem_union,mem_filter] at hz
      exact mem_erase.mpr ⟨by rintro rfl; tauto,by tauto⟩
    have l := card_le_card z
    rw [card_erase_of_mem y,g.sizes.1] at l
    have w := card_union_add_card_inter (S.filter (adj R A)) (S.filter (adj R B))
    change _ + #M = cnt S (adj R A) + cnt S (adj R B) at w
    rw [g.nbr a,g.nbr c] at w; omega
  let T := insert C (insert L M)
  have sub : ∀ Z ∈ T, node b R F Z ∧ adj R A Z ∧ adj R B Z := by
    intro Z z
    simp [T,M] at z
    rcases z with rfl|rfl|⟨⟨w,m⟩,_,d⟩
    · exact ⟨g.nd i,r,s⟩
    · exact ⟨g.nd j,t,u⟩
    · exact ⟨g.sp.1 _ w,m,d⟩
  have eq := flip T (points R A) (fun Z U => U ≤ Z)
  have hi : ∀ Z ∈ T, cnt (points R A) (· ≤ Z) = 1 := by
    intro Z z
    have w := sub Z z
    rw [(g.nd a).inc w.1 w.2.1.1,ite_eq_left w.2.1]
  have lo : ∀ U ∈ points R A, cnt T (U ≤ ·) ≤ 1 := by
    intro U o
    apply cle.mpr
    intro Z z m W w d
    by_contra ne
    exact dis ⟨n,U,o,(g.nd c).unique (sub _ z).1 (sub _ w).1 ne ((g.nd a).left o)
      m d (sub _ z).2.2 (sub _ w).2.2 g.toQuad⟩
  have le := sl lo
  rw [← eq,se hi,mul_one,sum_const,(g.nd a).three] at le
  have lS : M ⊆ S := fun _ h => (mem_filter.mp (mem_inter.mp h).1).1
  have ne : L ∉ M := fun w => g.ns j (lS w)
  have ne' : C ∉ insert L M := fun w => (mem_insert.mp w).elim v (fun z => g.ns i (lS z))
  dsimp only [T] at le
  rw [card_insert_of_notMem ne',card_insert_of_notMem ne,smul_eq_mul] at le; omega

end Grid

lemma triple {α : Type*} {s : Finset α} (e : 3 ≤ #s) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a,h⟩ := card_pos.mp (show 0 < #s by omega)
  obtain ⟨b,j,c,k,n⟩ := one_lt_card.mp (show 1 < #(s.erase a) by rw [card_erase_of_mem h]; omega)
  exact ⟨a,h,b,(mem_erase.mp j).2,c,(mem_erase.mp k).2,(mem_erase.mp j).1.symm,
    (mem_erase.mp k).1.symm,n⟩

lemma union3 {α : Type*} {X Y Z : Finset α} (a : #(X ∩ Y) ≤ 1) (c : #(X ∩ Z) ≤ 1)
    (e : #(Y ∩ Z) ≤ 1) :
    #X + #Y + #Z ≤ #(X ∪ Y ∪ Z) + 3 := by
  have t := card_union_add_card_inter X Y
  have u := card_union_add_card_inter (X ∪ Y) Z
  rw [union_inter_distrib_right] at u
  have := card_union_le (X ∩ Z) (Y ∩ Z); omega

def doubled (R F : Space E) (T : Finset (Space E)) :=
  (points R F).filter (fun P => 1 < cnt T (P ≤ ·))

lemma Grid.doubles (g : Grid b R F S D) (s : T ⊆ D) (h : #T = 5) :
    2 ≤ #(doubled R F T) := by
  let V := D \ T
  have v : #V = 5 := by rw [card_sdiff_of_subset s,g.sizes.2,h]
  let Z := T.filter (fun A => ∀ B ∈ T, ¬ adj R A B)
  have q : ∀ A ∈ Z, D.filter (adj R A) ⊆ V := by
    intro A a B m
    exact mem_sdiff.mpr ⟨(mem_filter.mp m).1,
      fun n => (mem_filter.mp a).2 B n (mem_filter.mp m).2⟩
  have z : #Z < 3 := by
    by_contra! e
    obtain ⟨A,a,B,b,C,c,i,j,k⟩ := triple e
    have r : Z ⊆ D := (filter_subset _ _).trans s
    have u : ∀ U ∈ Z, ∀ W ∈ Z, U ≠ W →
        #(D.filter (adj R U) ∩ D.filter (adj R W)) ≤ 1 := by
      intro U l W m n
      apply card_le_one.mpr
      intro X x Y y
      simp only [mem_inter,mem_filter] at x y
      exact g.no_square (r l) (r m) x.1.1 y.1.1 n x.1.2 x.2.2 y.1.2 y.2.2
    have t := union3 (u _ a _ b i) (u _ a _ c j) (u _ b _ c k)
    have w := card_le_card (union_subset (union_subset (q _ a) (q _ b)) (q _ c))
    have l := g.cubic (r a)
    have m := g.cubic (r b)
    have n := g.cubic (r c)
    have ww := t.trans (Nat.add_le_add_right w 3)
    change cnt D (adj R A) + cnt D (adj R B) + cnt D (adj R C) ≤ #V + 3 at ww
    omega
  by_contra! low
  obtain ⟨A,a,B,b,C,c,i,j,k⟩ := triple (show 3 ≤ #(T \ Z) by
    rw [card_sdiff_of_subset (show Z ⊆ T from filter_subset _ _)]; omega)
  have u : ∀ U ∈ T \ Z, ∃ P ∈ doubled R F T, P ≤ U := by
    intro U l
    obtain ⟨m,n⟩ := mem_sdiff.mp l
    have r : ¬ ∀ B ∈ T, ¬ adj R U B := fun w => n (mem_filter.mpr ⟨m,w⟩)
    push Not at r
    obtain ⟨W,t,f,P,p,e⟩ := r
    have x := (mq.mp p).2.2
    exact ⟨P,mem_filter.mpr ⟨(g.nd (s m)).left p,ctwo.mpr ⟨U,m,x,W,t,e,f⟩⟩,x⟩
  obtain ⟨P,p,l⟩ := u A a
  obtain ⟨Q,q,m⟩ := u B b
  obtain ⟨L,w,n⟩ := u C c
  have r := card_le_one.mp (show #(doubled R F T) ≤ 1 by omega)
  obtain rfl := r P p Q q
  obtain rfl := r P p L w
  have v := (mem_filter.mp p).1
  have ra := s (mem_sdiff.mp a).1
  have rb := s (mem_sdiff.mp b).1
  have rc := s (mem_sdiff.mp c).1
  exact g.no_tri ra rb rc ⟨i,P,(g.nd ra).transfer v l,m⟩
    ⟨j,P,(g.nd ra).transfer v l,n⟩ ⟨k,P,(g.nd rb).transfer v m,n⟩

lemma Grid.obstruction (g : Grid b R F S D) (u : spread b R F T) (n : Disjoint T S) :
    False := by
  have s : T ⊆ D := fun A a => (g.rest _).mpr ⟨u.1 _ a,disjoint_left.mp n a⟩
  have h := total_nodes u.1
  rw [se u.2,cq g.sub g.dim] at h
  obtain ⟨P,p⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
    (g.doubles s (by omega)))
  exact (u.2 P (mem_filter.mp p).1).not_gt (mem_filter.mp p).2
end QFanoPacking
