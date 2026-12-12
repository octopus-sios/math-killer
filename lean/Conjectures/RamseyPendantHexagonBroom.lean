import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Closing the broom: Shah's Question 6.1 (arXiv:2612.03131)

See results/ramsey-pendant-hexagon-broom/PROOF.md. The final theorem
`PendantCycle.shah` gives the least order forcing the graph. Colours are
relations, with no restriction on the colours of non-edges of the copy.

* `Path` records precisely its vertex set. `Route` also records a second
  set of distinct connectors. Marking each step with two functions
  allows cutting the same oriented cycle at any two specified edges.
* `Ready.cover` is the bipartite covering lemma used here, proved via
  `Tight.zero`, `Tight.one`, `Tight.many` according to the number of
  contacts with the omitted vertex. In the 2d-1 case we retain two
  distinct neighbourhoods with intersection of size at least two;
  `twoTypes` handles the failure of this condition.
* `Side.dense` gives the balanced case after double counting, using
  `erdosGallai` and path rotation. `crossCycle` and `afterBlue` give the
  unbalanced case. No external graph-theoretic hypotheses are used.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
namespace PendantCycle
open Finset
open scoped Classical
noncomputable section

section

variable {V : Type} [DecidableEq V] {R S : V → V → Prop}
  {P Q X Y A B T : Finset V} {x y z a b v : V} {m k h n : ℕ}

/-- A simple path from x to y using precisely P, including the endpoints. -/
inductive Path (R : V → V → Prop) : V → Finset V → V → Prop
  | one (x : V) : Path R x {x} x
  | step {x y z : V} {P : Finset V} (e : R x y) (fresh : x ∉ P)
      (p : Path R y P z) : Path R x (insert x P) z

lemma Path.ends (p : Path R a P b) : a ∈ P ∧ b ∈ P := by
  induction p with
  | one => simp
  | step _ _ _ ih => simp [ih.2]

lemma Path.snoc (p : Path R a P b) (e : R b z) (hz : z ∉ P) :
    Path R a (insert z P) z := by
  induction p with
  | one b =>
    rw [show ({z,b} : Finset V) = {b,z} by ext; grind]
    exact .step e (by simp_all [ne_comm]) (.one _)
  | @step x y b P ex hx p ih =>
    rw [Finset.insert_comm]
    simp only [mem_insert, not_or] at hz
    exact .step ex (by simp [Ne.symm hz.1, hx]) (ih e hz.2)

lemma Path.different (p : Path R a P b) (hP : 2 ≤ P.card) : a ≠ b := by
  cases p with
  | one => simp at hP
  | step _ hx q => exact fun hab => hx (hab.symm ▸ q.ends.2)

lemma Path.grow (s : x ∈ T) (len : 1 ≤ n) (deg : ∀ a ∈ T, n ≤ (T.filter (R a)).card) :
    ∃ b P, Path R x P b ∧ P ⊆ T ∧ P.card = n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · exact ⟨x, _, .one _, singleton_subset_iff.mpr s, by simp [hn]⟩
    obtain ⟨b, P, p, sub, cnt⟩ := ih (by omega) fun a ha => (deg a ha).trans' (by omega)
    obtain ⟨c, hc, fresh⟩ := exists_mem_notMem_of_card_lt_card
      (show P.card < (T.filter (R b)).card by rw [cnt]; exact deg b (sub p.ends.2))
    exact ⟨c, _, p.snoc (mem_filter.mp hc).2 fresh,
      insert_subset (mem_filter.mp hc).1 sub, by rw [card_insert_of_notMem fresh, cnt]⟩

def nb (R : V → V → Prop) (A : Finset V) (x : V) := A.filter (R x)

@[simp] lemma mem_nb : y ∈ nb R A x ↔ y ∈ A ∧ R x y := mem_filter

lemma nb_sub : nb R A x ⊆ A := filter_subset _ _

/-- The path and centre v form the cycle; any k of the indicated
off-cycle neighbours give the non-induced leaves. -/
def Copy (R : V → V → Prop) (F : Finset V) (m k : ℕ) : Prop :=
  ∃ v ∈ F, ∃ a P b, Path R a P b ∧ P ⊆ F ∧ v ∉ P ∧ P.card + 1 = 2*m ∧
    R v a ∧ R v b ∧ k ≤ (nb R (F.erase v) v \ P).card

structure Pair (R S : V → V → Prop) : Prop where
  sym : ∀ {a b}, R a b → R b a
  irr : ∀ a, ¬ R a a
  sym' : ∀ {a b}, S a b → S b a
  irr' : ∀ a, ¬ S a a
  comp : ∀ {a b}, a ≠ b → (R a b ↔ ¬ S a b)

lemma Pair.flip (c : Pair R S) : Pair S R :=
  ⟨c.sym', c.irr', c.sym, c.irr, fun h => by rw [c.comp h, not_not]⟩

variable {F : Finset V}

lemma copy_of (c : Pair R S) (vF : v ∈ F) (p : Path R a P b)
    (ps : P ⊆ F) (pv : v ∉ P) (len : P.card + 1 = 2*m)
    (va : R v a) (vb : R v b) (ys : Y ⊆ F)
    (rs : ∀ y ∈ Y, R v y) (left : k + (P ∩ Y).card ≤ Y.card) :
    Copy R F m k := by
  refine ⟨v,vF,a,P,b,p,ps,pv,len,va,vb,?_⟩
  have sub : Y \ P ⊆ nb R (F.erase v) v \ P := by
    intro y hy
    obtain ⟨hy, h⟩ := mem_sdiff.mp hy
    have ne : y ≠ v := by
      intro he
      subst y
      exact c.irr _ (rs _ hy)
    exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨mem_erase.mpr ⟨ne,ys hy⟩,rs _ hy⟩,h⟩
  apply le_trans _ (card_le_card sub)
  rw [card_sdiff]
  omega

lemma degree_sum (c : Pair R S) (ne : x ∉ Y) :
    (nb R Y x).card + (nb S Y x).card = Y.card := by
  have un : nb R Y x ∪ nb S Y x = Y := by
    ext y
    by_cases h : y ∈ Y
    · have hxy : x ≠ y := by rintro rfl; contradiction
      simp [h,c.comp hxy]; tauto
    · simp [h]
  have dis : Disjoint (nb R Y x) (nb S Y x) := by
    refine disjoint_left.mpr fun y h g => ?_
    have hxy : x ≠ y := by rintro rfl; exact ne (mem_nb.mp h).1
    exact (c.comp hxy).mp (mem_nb.mp h).2 (mem_nb.mp g).2
  rw [← card_union_of_disjoint dis, un]

def inc (R : V → V → Prop) (X Y : Finset V) := ∑ x ∈ X, (nb R Y x).card

lemma inc_flip (c : Pair R S) (X Y : Finset V) : inc R X Y = inc R Y X := by
  simp only [inc, nb, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [show R x y ↔ R y x from ⟨c.sym,c.sym⟩]

lemma attach (c : Pair R S) (vF : v ∈ F) (aF : A ⊆ F) (bF : B ⊆ F)
    (d : Disjoint A B) (vB : v ∉ B) (red : ∀ z ∈ A, R v z)
    (p : Path R x P y) (ps : P ⊆ B) (len : P.card + 3 = 2*m)
    (ax : a ∈ nb R A x) (by' : b ∈ nb R A y) (ab : a ≠ b)
    (big : k+2 ≤ A.card) : Copy R F m k := by
  obtain ⟨aa,xa⟩ := mem_nb.mp ax
  obtain ⟨ba,yb⟩ := mem_nb.mp by'
  have ap : a ∉ P := fun g => disjoint_left.mp d aa (ps g)
  have bp : b ∉ P := fun g => disjoint_left.mp d ba (ps g)
  have va : v ≠ a := by rintro rfl; exact c.irr _ (red _ aa)
  have vb : v ≠ b := by rintro rfl; exact c.irr _ (red _ ba)
  refine copy_of c vF (.step (c.sym xa) (by simp [ab,ap]) (p.snoc yb bp))
    (insert_subset (aF aa) (insert_subset (aF ba) (ps.trans bF)))
    (by simp [va,vb,show v ∉ P from fun h => vB (ps h)]) ?_
    (red _ aa) (red _ ba) aF red ?_
  · rw [card_insert_of_notMem (by simp [ab,ap]),card_insert_of_notMem bp]; omega
  · have sub : insert a (insert b P) ∩ A ⊆ {a,b} := by
      intro z hz
      have h := mem_inter.mp hz
      have zn : z ∉ P := fun g => disjoint_left.mp d h.2 (ps g)
      simp_all only [mem_insert, mem_singleton]; tauto
    have := (card_le_card sub).trans (show ({a,b} : Finset V).card ≤ 2 by simpa using card_insert_le a ({b} : Finset V))
    omega

lemma nb_drop (c : Pair R S) (x : V) (Y : Finset V) :
    nb R (Y.erase x) x = nb R Y x := by
  ext y
  by_cases e : y = x
  · subst y; simp [c.irr]
  · simp [e]

lemma nb_add (d : Disjoint A B) (eq : insert v (A ∪ B) = F) (e : ¬ R x v) :
    (nb R A x).card + (nb R B x).card = (nb R F x).card := by
  rw [← card_union_of_disjoint (d.mono (show nb R A x ⊆ A from nb_sub)
    (show nb R B x ⊆ B from nb_sub))]
  congr 1
  subst F
  ext y
  simp
  grind

lemma inc_self (c : Pair R S) (d : Disjoint A B) (eq : insert v (A ∪ B) = F)
    (rb : ∀ b ∈ B, S v b) (ca : A.card = h)
    (dr : ∀ z ∈ F, (nb R F z).card = h) : inc R B B = inc S B A := by
  apply sum_congr rfl
  intro b hb
  have bf : b ∈ F := by rw [← eq]; simp [hb]
  have bv : b ≠ v := by rintro rfl; exact c.irr' _ (rb _ hb)
  have f := nb_add (R := R) (x := b) d eq
    (by intro eb; exact (c.comp bv).mp eb (c.sym' (rb _ hb)))
  have g := degree_sum c (disjoint_right.mp d hb)
  rw [dr b bf] at f
  omega

private def within (C : V → Prop) (x y : V) := x ≠ y ∧ (C x ↔ C y)
private def across (C : V → Prop) (x y : V) := ¬ (C x ↔ C y)

private lemma inside {C : V → Prop} (p : Path (within C) x P y) :
    ∀ z ∈ P, C x ↔ C z := by
  induction p with
  | one => simp
  | step g _ _ ih =>
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · rfl
    · exact g.2.trans (ih z h)

private lemma opposite {C : V → Prop} (p : Path (across C) x P y)
    (Q : Finset V) (f : ∀ z ∈ P, (z ∈ Q ↔ across C v z)) :
    P.card + (if across C v x then 1 else 0) ≤ 2*(P ∩ Q).card + 1 := by
  induction p with
  | one x =>
    by_cases g : across C v x
    · have h := (f x (by simp)).mpr g
      simp [g,h]
    · simp [g]
  | @step x y z P e fresh p ih =>
    specialize ih fun a ha => f a (mem_insert_of_mem ha)
    have fx := f x (mem_insert_self _ _)
    have sw : across C v x ↔ ¬ across C v y := by unfold across at e ⊢; tauto
    rw [card_insert_of_notMem fresh]
    by_cases ex : across C v x
    · have h := fx.mpr ex
      rw [ite_eq_left ex, show insert x P ∩ Q = insert x (P ∩ Q) by ext; simp; grind,
        card_insert_of_notMem (by simp [fresh])]
      rw [ite_eq_right (sw.mp ex)] at ih
      omega
    · have h : x ∉ Q := fun g => ex (fx.mp g)
      rw [ite_eq_right ex,show insert x P ∩ Q = P ∩ Q by ext; simp; grind]
      rw [ite_eq_left (by exact (not_not.mp (mt sw.mpr ex)) : across C v y)] at ih
      omega

lemma lower (hkpos : 1 ≤ k) (hn : n ≤ 2*h) (hk : k+m=h+1) :
    ∃ R S : Fin n → Fin n → Prop, Pair R S ∧
      ¬ Copy R univ m k ∧ ¬ Copy S univ m k := by
  let F : Finset (Fin n) := univ
  obtain ⟨A,af,ca⟩ := exists_subset_card_eq
    (show min h n ≤ F.card by simp [F])
  let C := fun x => x ∈ A
  have cap (D : Finset (Fin n)) (flat : ∀ x ∈ D, ∀ y ∈ D, C x ↔ C y) : D.card ≤ h := by
    by_cases sub : D ⊆ A
    · have := card_le_card sub; omega
    obtain ⟨x,hx,xm⟩ := not_subset.mp sub
    have sb : D ⊆ F \ A := fun y hy =>
      mem_sdiff.mpr ⟨mem_univ _,fun ha => xm ((flat x hx y hy).mpr ha)⟩
    have := card_le_card sb
    have eq := card_sdiff_add_card_eq_card af
    have cf : F.card = n := by simp [F]
    omega
  refine ⟨within C,across C,?_,?_,?_⟩
  · constructor <;> simp only [within,across] <;> grind
  · rintro ⟨v,hv,a,P,b,p,ps,pv,len,va,_,left⟩
    let D := nb (within C) (univ.erase v) v
    have eq : ∀ x ∈ D, C v ↔ C x := fun x hx => (mem_nb.mp hx).2.2
    have cd := cap D (fun x hx y hy => (eq x hx).symm.trans (eq y hy))
    have pd : P ⊆ D := fun x hx =>
      mem_nb.mpr ⟨mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩,
        by rintro rfl; contradiction,va.2.trans (inside p _ hx)⟩
    have j := card_sdiff_add_card_eq_card pd
    change k ≤ (D \ P).card at left
    omega
  · rintro ⟨v,hv,a,P,b,p,ps,pv,len,va,_,left⟩
    let D := nb (across C) (univ.erase v) v
    have cd := cap D (by
      intro x hx y hy
      have g := (mem_nb.mp hx).2
      have j := (mem_nb.mp hy).2
      unfold across at g j
      tauto)
    have e := opposite (v := v) p D (by
      intro x hx
      have xv : x ≠ v := by rintro rfl; contradiction
      simp [D,xv])
    rw [ite_eq_left va] at e
    change k ≤ (D \ P).card at left
    rw [card_sdiff] at left
    omega

end

/-! ## Oriented alternating paths -/

section

variable {V : Type} [DecidableEq V] {R S : V → V → Prop}
  {P Q X Y A B T F G H U W : Finset V} {x y z a b v u w p q r : V} {m k h n d : ℕ}

/- An oriented path, with distinct connectors. D x y z means the
step from x to z through y is allowed. -/
inductive Route (D : V → V → V → Prop) : V → Finset V → Finset V → V → Prop
  | one (x : V) : Route D x {x} ∅ x
  | step {x y z b : V} {A F : Finset V} (e : D x y z) (hx : x ∉ A) (hy : y ∉ F)
      (t : Route D z A F b) : Route D x (insert x A) (insert y F) b

variable {D E : V → V → V → Prop} {L f : V → V}

lemma Route.ends (t : Route D a A F b) : a ∈ A ∧ b ∈ A := by
  induction t with
  | one => simp
  | step _ _ _ _ ih => simp [ih.2]

lemma Route.size (t : Route D a A F b) : A.card = F.card + 1 := by
  induction t with
  | one => simp
  | step _ hx hy _ ih => simp [hx,hy,ih]

lemma Route.weaken (t : Route D a A F b)
    (e : ∀ x ∈ A, ∀ y z, D x y z → E x y z) : Route E a A F b := by
  induction t with
  | one => exact .one _
  | step g hx hy _ ih =>
    exact .step (e _ (mem_insert_self ..) _ _ g) hx hy
      (ih fun _ h => e _ (mem_insert_of_mem h))

lemma Route.join (t : Route D a A F b) (s : Route D x B G z) (e : D b y x)
    (ab : Disjoint A B) (fg : Disjoint F G) (yn : y ∉ F ∪ G) :
    Route D a (A ∪ B) (insert y (F ∪ G)) z := by
  induction t with
  | one =>
    rw [singleton_union, empty_union]
    exact .step e (by simpa using ab) (by simpa using yn) s
  | @step i j l b A F g hi hj _ ih =>
    simp only [disjoint_insert_left] at ab fg
    rw [insert_union, insert_union, insert_comm y]
    exact .step g (by simp [hi,ab.1]) (by simp [hj,fg.1]; grind)
      (ih e ab.2 fg.2 (by grind))

lemma Route.split (t : Route D a X Y b) (hu : u ∈ X) (ne : u ≠ b) :
    ∃ A B F G y z, Route D a A F u ∧ Route D z B G b ∧ D u y z ∧
      X = A ∪ B ∧ Disjoint A B ∧ Y = insert y (F ∪ G) ∧ Disjoint F G ∧ y ∉ F ∪ G := by
  induction t with
  | one => simp_all
  | @step i j l b X Y g hi hj t ih =>
    by_cases h : u = i
    · subst u
      exact ⟨_,_,_,_,_,_,.one _,t,g,by simp,by simp [hi],by simp,by simp,by simp [hj]⟩
    obtain ⟨A,B,F,G,y,z,s,r,e,rfl,ab,rfl,fg,yn⟩ := ih (by grind) ne
    refine ⟨_,_,_,_,_,_,.step g (by grind) (by grind) s,r,e,?_,?_,?_,?_,?_⟩
    · ext; grind
    · rw [disjoint_insert_left]; exact ⟨by grind,ab⟩
    · ext; grind
    · rw [disjoint_insert_left]; exact ⟨by grind,fg⟩
    · grind

def link (R : V → V → Prop) (x y z : V) := R x y ∧ R z y
abbrev Alt (R : V → V → Prop) := @Route V _ (link R)
def Tour (R : V → V → Prop) (X Y : Finset V) :=
  ∃ a b y F, Alt R a X F b ∧ link R b y a ∧ y ∉ F ∧ Y = insert y F

lemma Route.rev (t : Route (link R) a A F b) : Alt R b A F a := by
  induction t with
  | one => exact .one _
  | @step i j l b X Y g hi hj t ih =>
    simpa using Route.join ih (.one i) (y := j) (And.symm g)
      (by simp [hi]) (by simp) (by simp [hj])

lemma Route.close (t : Route (link R) a X F b) (e : R b y) (g : R a y)
    (yn : y ∉ F) : Tour R X (insert y F) := ⟨a,b,y,F,t,⟨e,g⟩,yn,rfl⟩

lemma Tour.size (t : Tour R X Y) : X.card = Y.card := by
  obtain ⟨a,b,y,F,r,_,hy,rfl⟩ := t
  rw [card_insert_of_notMem hy,r.size]

def mark (R : V → V → Prop) (L f : V → V) (x y z : V) :=
  link R x y z ∧ L x = y ∧ f x = z

lemma Route.marked (t : Route (link R) a X F b) (e : link R b y z) :
    ∃ L f, Route (mark R L f) a X F b ∧ mark R L f b y z := by
  induction t with
  | one => exact ⟨fun _ => y,fun _ => z,.one _,e,rfl,rfl⟩
  | @step i j l b X F g hi hj t ih =>
    obtain ⟨L,f,s,h⟩ := ih e
    refine ⟨Function.update L i j, Function.update f i l,
      .step ⟨g,by simp,by simp⟩ hi hj (s.weaken ?_),?_⟩
    · intro u hu p q he
      have ne : u ≠ i := by grind
      simpa [mark,ne] using he
    · have ne : b ≠ i := by have := t.ends; grind
      simpa [mark,ne] using h

lemma Route.alt (t : Route (mark R L f) a X F b) : Alt R a X F b :=
  t.weaken fun _ _ _ _ h => h.1

def Around (R : V → V → Prop) (X Y : Finset V) (L f : V → V) :=
  ∀ u ∈ X, ∃ F, Route (mark R L f) (f u) X F u ∧ link R u (L u) (f u) ∧
    L u ∉ F ∧ Y = insert (L u) F

lemma Tour.orient (t : Tour R X Y) : ∃ L f, Around R X Y L f := by
  obtain ⟨a,b,y,F,r,e,hy,rfl⟩ := t
  obtain ⟨L,f,s,g⟩ := r.marked e
  refine ⟨L,f,?_⟩
  intro u hu
  by_cases ne : u = b
  · subst u
    rw [g.2.1,g.2.2]
    exact ⟨F,s,e,hy,rfl⟩
  obtain ⟨A,B,G,H,p,q,l,k,m,rfl,ab,rfl,gh,pn⟩ := s.split hu ne
  rw [m.2.1,m.2.2,union_comm A B]
  exact ⟨_,k.join l g ab.symm gh.symm (by grind),m.1,by grind,by ext; grind⟩

lemma Around.info (t : Around R X Y L f) (hu : u ∈ X) :
    f u ∈ X ∧ L u ∈ Y ∧ R u (L u) ∧ R (f u) (L u) := by
  obtain ⟨F,s,e,_,rfl⟩ := t u hu
  exact ⟨s.ends.1,mem_insert_self ..,e⟩

lemma Around.cut (t : Around R X Y L f) (hu : u ∈ X) (hw : w ∈ X) (ne : u ≠ w) :
    ∃ A B F G, Route (mark R L f) (f u) A F w ∧ Route (mark R L f) (f w) B G u ∧
      X = A ∪ B ∧ Disjoint A B ∧ Y = insert (L u) (insert (L w) (F ∪ G)) ∧
      Disjoint F G ∧ L w ∉ F ∪ G ∧ L u ∉ insert (L w) (F ∪ G) := by
  obtain ⟨H,s,_,lh,h⟩ := t u hu
  obtain ⟨A,B,F,G,y,z,l,r,e,x,ab,j,fg,yn⟩ := s.split hw ne.symm
  rw [e.2.1,e.2.2]
  exact ⟨A,B,F,G,l,r,x,ab,by rw [h,j],fg,yn,by rwa [← j]⟩

lemma Around.inj (t : Around R X Y L f) (hu : u ∈ X) (hw : w ∈ X) (ne : u ≠ w) :
    f u ≠ f w ∧ L u ≠ L w := by
  obtain ⟨A,B,F,G,l,r,_,ab,_,_,_,h⟩ := t.cut hu hw ne
  exact ⟨fun eq => disjoint_left.mp ab l.ends.1 (eq.symm ▸ r.ends.1),by grind⟩

lemma Around.onto (t : Around R X Y L f) (sz : X.card = Y.card) :
    X.image L = Y ∧ X.image f = X := by
  have eq (g : V → V) (Z : Finset V) (ez : X.card = Z.card)
      (sub : ∀ u ∈ X, g u ∈ Z) (inj : ∀ u ∈ X, ∀ w ∈ X, u ≠ w → g u ≠ g w) :
      X.image g = Z := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr sub) ?_
    rw [card_image_of_injOn (by
      intro i hi j hj h
      exact of_not_not fun n => inj i hi j hj n h), ez]
  exact ⟨eq L Y sz (fun _ h => (t.info h).2.1) (fun _ h _ g n => (t.inj h g n).2),
    eq f X rfl (fun _ h => (t.info h).1) (fun _ h _ g n => (t.inj h g n).1)⟩

end

/-! ## Cycle surgery -/

section

variable {V : Type} [DecidableEq V] {R S : V → V → Prop}
  {P Q X Y A B T F G H U W : Finset V} {x y z a b v u w p q r : V} {m k h n d : ℕ}

variable {L f : V → V}

/- Basic splices on one or two cuts. In particular these allow the
unused vertex of a maximal cycle to *change*, keeping all connectors. -/
lemma Around.insertAfter (t : Around R X F L f) (hu : u ∈ X)
    (hx : x ∉ X) (pF : p ∉ F) (e : R x (L u)) (g : R x p) (j : R (f u) p) :
    Tour R (insert x X) (insert p F) := by
  obtain ⟨H,s,i,n,rfl⟩ := t u hu
  rw [insert_comm p]
  exact (Route.step (y := p) ⟨g,j⟩ hx (by grind) s.alt).close i.1 e (by grind)

lemma Around.insertBefore (t : Around R X F L f) (hu : u ∈ X)
    (hx : x ∉ X) (pF : p ∉ F) (e : R x (L u)) (g : R x p) (j : R u p) :
    Tour R (insert x X) (insert p F) := by
  obtain ⟨H,s,i,n,rfl⟩ := t u hu
  rw [insert_comm p]
  exact (Route.step (y := p) ⟨g,j⟩ hx (by grind) s.alt.rev).close i.2 e (by grind)

lemma Around.two (t : Around R X Y L f) (hu : u ∈ X) (hw : w ∈ X) (ne : u ≠ w)
    (hx : x ∉ X) (wi : R w p) (xi : R x p) (uj : R u q) (xj : R x q)
    (ar : R (f u) r) (br : R (f w) r)
    (fresh : ∀ F G : Finset V, Y = insert (L u) (insert (L w) (F ∪ G)) →
      L w ∉ F ∪ G → L u ∉ insert (L w) (F ∪ G) →
      p ∉ insert q (F ∪ G) ∧ q ∉ F ∪ G ∧ r ∉ insert p (insert q (F ∪ G)) ∧
        H = insert r (insert p (insert q (F ∪ G)))) :
    Tour R (insert x X) H := by
  obtain ⟨A,B,F,G,l,k,s,d,j,g,y,z⟩ := t.cut hu hw ne
  obtain ⟨hp,hq,hr,he⟩ := fresh F G j y z
  have b : Alt R x (insert x B) (insert q G) (f w) :=
    .step ⟨xj,uj⟩ (by grind) (by grind) k.alt.rev
  have a := l.alt.join b (y := p) ⟨wi,xi⟩ (by simp [d]; grind)
    (by simp [g]; grind) (by grind)
  rw [s,he,← union_insert,← union_insert]
  exact a.close br ar (by grind)

lemma Around.miss (t : Around R X Y L f)
    (hu : u ∈ X) (hw : w ∈ X) (hx : x ∉ X) (ex : R x (L u))
    (pY : p ∉ Y) (xp : R x p) (wp : R w p)
    (no : ¬ Tour R (insert x X) (insert p Y)) : ¬ R (f u) (L w) := by
  intro g
  apply no
  by_cases ne : u = w
  · subst w; exact t.insertBefore hu hx pY ex xp wp
  exact t.two hu hw ne hx wp xp (t.info hu).2.2.1 ex g (t.info hw).2.2.2
    (by intro F G; refine fun h j k => ⟨by grind,by grind,by grind,by ext; grind⟩)

lemma Around.swap (t : Around R X Y L f) (hu : u ∈ X) (hw : w ∈ X) (ne : u ≠ w)
    (_e : R w (L u)) (g : R (f u) (L w)) :
    ∃ H, Alt R w X H u ∧ L u ∉ H ∧ Y = insert (L u) H := by
  obtain ⟨A,B,F,G,l,k,s,d,j,fg,y,z⟩ := t.cut hu hw ne
  rw [s]
  exact ⟨_,l.alt.rev.join k.alt (y := L w) ⟨g,(t.info hw).2.2.2⟩ d fg y,z,j⟩

lemma Around.exchange (t : Around R X Y L f) (hu : u ∈ X) (hw : w ∈ X) (ne : u ≠ w)
    (hx : x ∉ X) (xu : R x (L u)) (xw : R x (L w)) (full : ∀ y ∈ Y, R (f u) y) :
    Tour R (insert x (X.erase (f w))) Y := by
  obtain ⟨A,B,F,G,l,k,s,d,j,fg,y,z⟩ := t.cut hu hw ne
  have ll : Alt R x (insert x A) (insert (L w) F) (f u) :=
    .step ⟨xw,(t.info hw).2.2.1⟩ (by grind) (by grind) l.alt.rev
  have na := disjoint_right.mp d k.ends.1
  obtain ⟨a,hb,rest⟩ : ∃ a, B = insert (f w) (B.erase (f w)) ∧
      (B = {f w} ∧ G = ∅ ∧ f w = u ∨
       ∃ b H, Alt R a (B.erase (f w)) H u ∧ R a b ∧ G = insert b H ∧ b ∉ H) := by
    refine ⟨f (f w), (insert_erase k.ends.1).symm,?_⟩
    generalize he : f w = i at k ⊢
    cases k with
    | one => exact .inl ⟨rfl,rfl,rfl⟩
    | @step i b a u C H g hi hq r =>
      right
      rw [erase_insert hi, g.2.2]
      exact ⟨b,H,r.alt,g.1.2,rfl,hq⟩
  have xx : insert x (X.erase (f w)) = insert x A ∪ B.erase (f w) := by
    have := k.ends.1
    ext; grind
  rw [xx,j]
  rcases rest with ⟨rfl,rfl,eq⟩ | ⟨b,H,r,g,hb',hn⟩
  · rw [erase_singleton,union_empty,union_empty]
    exact ll.close (t.info hu).2.2.2 xu (by grind)
  · subst G
    have bb : b ∈ Y := by grind
    have m := ll.join r (y := b) ⟨full _ bb,g⟩
      (by rw [disjoint_insert_left]; exact ⟨by grind,d.mono_right (erase_subset ..)⟩)
      (by simp only [disjoint_insert_right] at fg
          exact disjoint_insert_left.mpr ⟨by grind,fg.2⟩)
      (by simp only [disjoint_insert_right] at fg; grind)
    rw [union_insert,insert_comm (L w)]
    rw [← insert_union]
    exact m.close (t.info hu).2.2.1 xu (by grind)

/-- Turn any vertex of a tour into the centre. -/
lemma Route.flatten (c : Pair R S) (t : Route (link R) a A F b)
    (d : Disjoint A F) : Path R a (A ∪ F) b := by
  induction t with
  | one => rw [union_empty]; exact .one _
  | @step x y z b A F g hx hy _ ih =>
    simp only [disjoint_insert_left,disjoint_insert_right,mem_insert,not_or] at d
    rw [insert_union,union_insert]
    exact .step g.1 (by grind) (.step (c.sym g.2) (by grind) (ih d.2.2))

lemma Tour.center (c : Pair R S) (t : Tour R X Y) (d : Disjoint X Y) (vC : v ∈ X ∪ Y)
    (len : 2 ≤ X.card) :
    ∃ a b P, Path R a P b ∧ v ∉ P ∧ insert v P = X ∪ Y ∧ R v a ∧ R v b := by
  obtain ⟨L,f,o⟩ := t.orient
  have sz := t.size
  rcases mem_union.mp vC with hv|hv
  · obtain ⟨F,s,e,n,rfl⟩ := o v hv
    rw [disjoint_insert_right] at d
    have pp := s.alt.rev.flatten c d.2
    have nn : 2 ≤ (X ∪ F).card := len.trans (card_le_card subset_union_left)
    have vn := pp.different nn
    generalize he : f v = i at pp e vn
    generalize hx : X ∪ F = U at pp
    cases pp with
    | one => contradiction
    | @step v a i P g h r =>
      exact ⟨_,_,_,(r.snoc e.2 (by grind)),by grind,by ext; grind,g,e.1⟩
  · rw [← (o.onto sz).1] at hv
    obtain ⟨u,h,rfl⟩ := mem_image.mp hv
    obtain ⟨F,s,e,n,rfl⟩ := o u h
    rw [disjoint_insert_right] at d
    exact ⟨_,_,_,s.alt.flatten c d.2,by grind,by ext; grind,c.sym e.2,c.sym e.1⟩

end

/-! ## Tight pairs: zero or one contact -/

section

variable {V : Type} [DecidableEq V] {R S : V → V → Prop}
  {P Q X Y A B T F G H U W : Finset V} {x y z a b v u w p q r : V} {m k h n d : ℕ}

/- We use the covering lemma with two retained vertices. At 2d-1
connectors, it suffices to anchor on two *different* neighbourhoods
meeting in two points. Three distinct neighbourhoods automatically
yield such a pair, by counting their union. -/
def Anchor (R : V → V → Prop) (X Y : Finset V) (d : ℕ) (v w : V) :=
  v ∈ X ∧ w ∈ X ∧ v ≠ w ∧
  (Y.card + 2 ≤ 2*d ∨
    (Y.card + 1 = 2*d ∧ X.card < d ∧ nb R Y v ≠ nb R Y w ∧
      2 ≤ (nb R Y v ∩ nb R Y w).card) ∨
    (Y.card = 2*d ∧ d < (nb R Y v).card ∧ d < (nb R Y w).card ∧
      ∀ a ∈ X, 2 ≤ (nb R Y v ∩ nb R Y a).card))

structure Ready (R : V → V → Prop) (X Y : Finset V) (d : ℕ) : Prop where
  size : X.card ≤ d
  deg : ∀ a ∈ X, d ≤ (nb R Y a).card
  anchor : ∃ v w, Anchor R X Y d v w

lemma Ready.bound (g : Ready R X Y d) : Y.card ≤ 2*d ∧
    (Y.card + 1 = 2*d → X.card < d) := by
  obtain ⟨_,_,_,_,_,a|a|a⟩ := g.anchor <;> omega

lemma Ready.high (g : Ready R X Y d) (eq : Y.card = 2*d) :
    ∃ v ∈ X, ∃ w ∈ X, v ≠ w ∧ d < (nb R Y v).card ∧ d < (nb R Y w).card ∧
      ∀ a ∈ X, 2 ≤ (nb R Y v ∩ nb R Y a).card := by
  obtain ⟨v,w,h,j,n,a|a|a⟩ := g.anchor
  · omega
  · omega
  · exact ⟨v,h,w,j,n,a.2⟩

lemma cap (ha : A ⊆ Y) (hb : B ⊆ Y) :
    A.card + B.card ≤ Y.card + (A ∩ B).card := by
  have := card_le_card (union_subset ha hb)
  have := card_union_add_card_inter A B
  omega

lemma meet (R : V → V → Prop) (Y : Finset V) (a b : V) :
    (nb R Y a).card + (nb R Y b).card ≤ Y.card + (nb R Y a ∩ nb R Y b).card :=
  cap nb_sub nb_sub

lemma Ready.shared (g : Ready R (insert x X) Y d) (_hx : x ∉ X)
    (ne : X.Nonempty) (sub : F ⊆ Y) (ct : (nb R F x).card = 1) :
    ∃ w ∈ X, ∃ p ∈ Y, p ∉ F ∧ R x p ∧ R w p := by
  by_contra! no
  have lim (w) (h : w ∈ X) : (nb R Y x ∩ nb R Y w).card ≤ 1 := by
    rw [← ct]
    exact card_le_card (by intro p hp; simp at hp ⊢; grind)
  have dx := g.deg x (mem_insert_self ..)
  obtain ⟨a,ha⟩ := ne
  have bound := meet R Y x a
  have da := g.deg a (mem_insert_of_mem ha)
  have la := lim a ha
  obtain ⟨v,w,h,j,n,a1|a2|a3⟩ := g.anchor
  · omega
  · have eq (b) (hb : b ∈ X) : nb R Y b = Y \ (nb R Y x \ F) := by
      have l := lim b hb
      have db := g.deg b (mem_insert_of_mem hb)
      have := meet R Y x b
      refine eq_of_subset_of_card_le (by intro p hp; simp at hp ⊢; grind) ?_
      have c : F ∩ nb R Y x = nb R F x := by ext; simp; grind
      have d' := card_sdiff_add_card_eq_card
        (show nb R Y x \ F ⊆ Y from sdiff_subset.trans nb_sub)
      rw [card_sdiff (s := F) (t := nb R Y x),c] at d'
      omega
    by_cases hv : v = x
    · subst v
      have := lim w (by grind)
      omega
    by_cases hw : w = x
    · subst w
      have := lim v (by grind)
      rw [inter_comm] at this
      omega
    exact a2.2.2.1 ((eq v (by grind)).trans (eq w (by grind)).symm)
  · by_cases hv : v = x
    · subst v
      have := a3.2.2.2 w j
      have := lim w (by grind)
      omega
    have := a3.2.2.2 x (mem_insert_self ..)
    rw [inter_comm] at this
    have := lim v (by grind)
    omega

/-- The vertex x is missing from the cycle on X with connector set F. -/
structure Tight (R : V → V → Prop) (X Y F : Finset V) (x : V) (d : ℕ) : Prop where
  fresh : x ∉ X
  ready : Ready R (insert x X) Y d
  large : 2 ≤ X.card
  sub : F ⊆ Y
  cycle : Tour R X F
  fail : ∀ G ⊆ Y, ¬ Tour R (insert x X) G
  best : ∀ u ∈ insert x X, ∀ G ⊆ Y, Tour R ((insert x X).erase u) G →
    (nb R G u).card ≤ (nb R F x).card

lemma Tight.out (t : Tight R X Y F x d) (a : V) :
    (nb R (Y \ F) a).card + (nb R F a).card = (nb R Y a).card := by
  have e : nb R (Y \ F) a = nb R Y a \ nb R F a := by ext; simp; grind
  rw [e]
  exact card_sdiff_add_card_eq_card (by
    intro b hb
    exact mem_nb.mpr ⟨t.sub (mem_nb.mp hb).1,(mem_nb.mp hb).2⟩)

lemma Tight.full (t : Tight R X Y F x d) (_ha : a ∈ X)
    (avoid : Disjoint (nb R (Y \ F) x) (nb R (Y \ F) a)) :
    (nb R Y x).card + (nb R Y a).card + F.card ≤
      Y.card + (nb R F x).card + (nb R F a).card := by
  have z := card_le_card (union_subset
    (show nb R (Y \ F) x ⊆ Y \ F from nb_sub)
    (show nb R (Y \ F) a ⊆ Y \ F from nb_sub))
  rw [card_union_of_disjoint avoid] at z
  have := card_sdiff_add_card_eq_card t.sub
  have := t.out x
  have := t.out a
  omega

lemma Tight.dx (t : Tight R X Y F x d) : d ≤ (nb R Y x).card :=
  t.ready.deg x (mem_insert_self ..)

lemma Tight.deg (t : Tight R X Y F x d) (ha : a ∈ X) : d ≤ (nb R Y a).card :=
  t.ready.deg a (mem_insert_of_mem ha)

lemma Tight.small (t : Tight R X Y F x d) : F.card < d := by
  have := t.ready.size
  rw [card_insert_of_notMem t.fresh] at this
  rw [← t.cycle.size]
  omega

lemma nb_full (c : F.card ≤ (nb R F a).card) : ∀ y ∈ F, R a y := by
  have he : nb R F a = F := eq_of_subset_of_card_le nb_sub c
  exact fun y hy => (mem_nb.mp (he.symm ▸ hy : y ∈ nb R F a)).2

variable {L f : V → V}

lemma Tight.avoid (t : Tight R X Y F x d) (o : Around R X F L f)
    (hu : u ∈ X) (e : R x (L u)) :
    Disjoint (nb R (Y \ F) x) (nb R (Y \ F) (f u)) := by
  apply disjoint_left.mpr
  intro p h g
  simp at h g
  exact t.fail _ (insert_subset h.1.1 t.sub) (o.insertAfter hu t.fresh h.1.2 e h.2 g.2)
lemma orientOf {L f : V → V} (s : Route (mark R L f) a X F b)
    (g : mark R L f b y a) (hy : y ∉ F) (eq : Y = insert y F) : Around R X Y L f := by
  subst Y
  have e := g.1
  intro u hu
  by_cases ne : u = b
  · subst u
    rw [g.2.1,g.2.2]
    exact ⟨F,s,e,hy,rfl⟩
  obtain ⟨A,B,G,H,p,q,l,k,m,rfl,ab,rfl,gh,pn⟩ := s.split hu ne
  rw [m.2.1,m.2.2,union_comm A B]
  exact ⟨_,k.join l g ab.symm gh.symm (by grind),m.1,by grind,by ext; grind⟩

lemma Tight.zero (t : Tight R X Y F x d) (ct : (nb R F x).card = 0) : False := by
  obtain ⟨L,f,o⟩ := t.cycle.orient
  have none (p : V) (hp : R x p) : p ∉ F := by
    intro h
    have := card_pos.mpr (show (nb R F x).Nonempty from ⟨p,mem_nb.mpr ⟨h,hp⟩⟩)
    omega
  have avoid (u) (hu : u ∈ X) (p) (hp : p ∈ Y) (xp : R x p) (up : R u p) :
      Disjoint (nb R Y x) (nb R Y (f u)) := by
    apply disjoint_left.mpr
    intro q h g
    simp at h g
    obtain ⟨G,s,e,n,rfl⟩ := o u hu
    have np := none p xp
    have nq := none q h.2
    have sub : G ⊆ Y := (subset_insert ..).trans t.sub
    by_cases ne : p = q
    · subst q
      have cy := s.alt.close up g.2 (by grind)
      have best := t.best x (mem_insert_self ..) _ (insert_subset hp sub)
      rw [erase_insert t.fresh] at best
      have le := best cy
      have := card_pos.mpr (show (nb R (insert p G) x).Nonempty from
        ⟨p,mem_nb.mpr ⟨mem_insert_self ..,xp⟩⟩)
      omega
    have st : Alt R x (insert x X) (insert q G) u :=
      .step ⟨h.2,g.2⟩ t.fresh (by grind) s.alt
    exact t.fail _ (insert_subset hp (insert_subset h.1 sub))
      (st.close up xp (by grind))
  have pack (u) (hu : u ∈ X) (p) (hp : p ∈ Y) (xp : R x p) (up : R u p) :
      Y.card = 2*d ∧ (nb R Y x).card = d ∧ nb R Y (f u) = Y \ nb R Y x := by
    have a := avoid u hu p hp xp up
    have c := meet R Y x (f u)
    rw [disjoint_iff_inter_eq_empty.mp a,card_empty] at c
    have := t.dx
    have := t.deg (o.info hu).1
    have := t.ready.bound
    refine ⟨by omega,by omega,eq_of_subset_of_card_le ?_ ?_⟩
    · exact fun _ h => mem_sdiff.mpr ⟨nb_sub h,disjoint_right.mp a h⟩
    · have := card_sdiff_add_card_eq_card (show nb R Y x ⊆ Y from nb_sub)
      omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < X.card from by have := t.large; omega)
  have ex : ∃ u ∈ X, ∃ p ∈ Y, R x p ∧ R u p := by
    by_cases e : Y.card = 2*d
    · obtain ⟨v,hv,w,hw,n,h,j,_⟩ := t.ready.high e
      have pair : ∃ u ∈ X, d < (nb R Y u).card := by
        by_cases z : v = x
        · exact ⟨w,by grind,j⟩
        · exact ⟨v,by grind,h⟩
      obtain ⟨u,hu,du⟩ := pair
      have := meet R Y x u
      have := t.dx
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (nb R Y x ∩ nb R Y u).card by omega)
      simp at hp
      exact ⟨u,hu,p,hp.1.1,hp.1.2,hp.2.2⟩
    have := meet R Y x i
    have := t.dx
    have := t.deg hi
    have := t.ready.bound
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (nb R Y x ∩ nb R Y i).card by omega)
    simp at hp
    exact ⟨i,hi,p,hp.1.1,hp.1.2,hp.2.2⟩
  obtain ⟨u,hu,p,hp,xp,up⟩ := ex
  obtain ⟨eq,dx,_⟩ := pack u hu p hp xp up
  obtain ⟨v,hv,w,hw,n,dv,dw,hi'⟩ := t.ready.high eq
  have vx : v ∈ X := by grind
  have wx : w ∈ X := by grind
  have := meet R Y x w
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (nb R Y x ∩ nb R Y w).card by omega)
  have hh := hi' x (mem_insert_self ..)
  obtain ⟨r,hr,rq⟩ := exists_mem_ne hh q
  simp at hq hr
  have s := t.small
  have := card_sdiff_add_card_eq_card (show nb R Y x ⊆ Y from nb_sub)
  obtain ⟨a,ha,af⟩ := exists_mem_notMem_of_card_lt_card
    (show F.card < (Y \ nb R Y x).card by omega)
  have av : a ∈ nb R Y (f v) := by rw [(pack v vx r hr.1.1 hr.2.2 hr.1.2).2.2]; exact ha
  have aw : a ∈ nb R Y (f w) := by rw [(pack w wx q hq.1.1 hq.1.2 hq.2.2).2.2]; exact ha
  have rn := none r hr.2.2
  have qn := none q hq.1.2
  simp at ha av aw
  apply t.fail (insert a (insert q (insert r ((F.erase (L v)).erase (L w)))))
    (insert_subset av.1 (insert_subset hq.1.1 (insert_subset hr.1.1
      ((erase_subset ..).trans ((erase_subset ..).trans t.sub)))))
  exact o.two vx wx n t.fresh hq.2.2 hq.1.2 hr.1.2 hr.2.2 av.2 aw.2
    (by
      intro A B h j k
      have aq : a ≠ q := by intro e; subst q; exact ha.2 ha.1 hq.1.2
      have ar : a ≠ r := by intro e; subst r; exact ha.2 ha.1 hr.2.2
      have ab : A ∪ B ⊆ F := by rw [h]; exact (subset_insert ..).trans (subset_insert ..)
      exact ⟨by simp [Ne.symm rq,show q ∉ A ∪ B from fun g => qn (ab g)],
        fun g => rn (ab g),by simp [aq,ar,show a ∉ A ∪ B from fun g => af (ab g)],
        by rw [h,erase_insert k,erase_insert j]⟩)

lemma Tight.one_miss (t : Tight R X Y F x d)
    (o : Around R X F L f) (hu : u ∈ X) (e : R x (L u)) (hw : w ∈ X)
    (hp : p ∈ Y) (pn : p ∉ F) (xp : R x p) (wp : R w p) :
    ¬ R (f u) (L w) :=
  o.miss hu hw t.fresh e pn xp wp (t.fail _ (insert_subset hp t.sub))

/-- The excluded connectors force the omitted vertex to have degree exactly
d: in particular it cannot be one of the two high-degree anchors. -/
lemma Tight.one (t : Tight R X Y F x d) (ct : (nb R F x).card = 1) : False := by
  obtain ⟨L,f,o⟩ := t.cycle.orient
  obtain ⟨y,h⟩ := card_pos.mp (show 0 < (nb R F x).card by omega)
  obtain ⟨hy,e⟩ := mem_nb.mp h
  rw [← (o.onto t.cycle.size).1] at hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  obtain ⟨j,hj,p,hp,pn,xp,jp⟩ := t.ready.shared t.fresh
    (card_pos.mp (by have := t.large; omega)) t.sub ct
  have miss := t.one_miss o hu e hj hp pn xp jp
  have cut : nb R F (f u) ⊆ F.erase (L j) := by intro b hb; simp at hb ⊢; grind
  have cutn := card_le_card cut
  have := card_erase_add_one (o.info hj).2.1
  have up := t.full (o.info hu).1 (t.avoid o hu e)
  have := t.dx
  have := t.deg (o.info hu).1
  have := t.ready.bound
  have eq : Y.card = 2*d := by omega
  have dx : (nb R Y x).card = d := by omega
  have flat := eq_of_subset_of_card_le cut (by omega)
  obtain ⟨v,hv,w,hw,n,dv,dw,_⟩ := t.ready.high eq
  obtain ⟨i,hi,ij,di⟩ : ∃ i ∈ X, i ≠ j ∧ d < (nb R Y i).card := by
    by_cases h : v = j
    · exact ⟨w,by grind,by grind,dw⟩
    · exact ⟨v,by grind,h,dv⟩
  have good : R (f u) (L i) := by
    have hit := mem_erase.mpr ⟨(o.inj hi hj ij).2,(o.info hi).2.1⟩
    rw [← flat] at hit
    exact (mem_nb.mp hit).2
  have avoid : Disjoint (nb R (Y \ F) x) (nb R (Y \ F) i) := by
    apply disjoint_left.mpr
    intro a ha ga
    simp at ha ga
    exact t.one_miss o hu e hi ha.1.1 ha.1.2 ha.2 ga.2 good
  have := t.full hi avoid
  have all := nb_full (R := R) (F := F) (a := i) (by omega)
  have ui : u ≠ i := by
    intro hej
    subst i
    -- If i=u, the preceding end itself is already full.
    obtain ⟨H,s,g',hn,he⟩ := o u hu
    have sw := s.alt.rev
    obtain ⟨L',f',r,m⟩ := sw.marked (show link R (f u) (L u) u from ⟨g'.2,g'.1⟩)
    have ori : Around R X F L' f' := by
      exact orientOf r m hn he
    have g'' := t.one_miss ori (o.info hu).1 (by rwa [m.2.1]) hj hp pn xp jp
    rw [m.2.2] at g''
    exact g'' (all _ (ori.info hj).2.1)
  have iu := all _ (o.info hu).2.1
  obtain ⟨H,s,hn,he⟩ := o.swap hu hi ui iu good
  obtain ⟨L',f',r,m⟩ := s.marked (show link R u (L u) i from ⟨(o.info hu).2.2.1,iu⟩)
  have ori : Around R X F L' f' := orientOf r m hn he
  have g'' := t.one_miss ori hu (by rwa [m.2.1]) hj hp pn xp jp
  rw [m.2.2] at g''
  exact g'' (all _ (ori.info hj).2.1)

end

/-! ## Counting two or more contacts and completing the induction -/

section

variable {V : Type} [DecidableEq V] {R S : V → V → Prop}
  {P Q X Y A B T F G H U W : Finset V} {x y z a b v u w p q r : V} {m k h n d : ℕ}

/-- Reserve a minimum contribution from vertices outside the chosen subset. -/
lemma threePack (N : V → Finset V) (S D : Finset V) (C : Finset V)
    (sub : ∀ a ∈ S, N a ⊆ D) (ss : (↑S : Set V).PairwiseDisjoint N)
    (cs : C ⊆ S) (lo : ∀ a ∈ S, m ≤ (N a).card) :
    (∑ a ∈ C, (N a).card) + (S.card - C.card) * m ≤ D.card := by
  have z : S.biUnion N ⊆ D := by
    intro b hb
    obtain ⟨a,ha,e⟩ := mem_biUnion.mp hb
    exact sub _ ha e
  have le := card_le_card z
  rw [card_biUnion ss,← sum_sdiff cs] at le
  have g : (S.card - C.card)*m ≤ ∑ a ∈ S \ C, (N a).card := by
    calc
      _ = ∑ _ ∈ S \ C, m := by rw [sum_const,card_sdiff_of_subset cs]; simp
      _ ≤ _ := sum_le_sum fun i hi => lo _ (mem_sdiff.mp hi).1
  omega

lemma Tight.twoBound (t : Tight R X Y F x d) (U : Finset V)
    (sub : U ⊆ X) (sz : U.card = (nb R F x).card)
    (dis : (↑(insert x U) : Set V).PairwiseDisjoint (nb R (Y \ F)))
    (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b) :
    (nb R Y x).card + (nb R Y a).card + (nb R Y b).card + F.card ≤ Y.card + (nb R F a).card + (nb R F b).card + 2 := by
  have xa : x ≠ a := by have := t.fresh; have := sub ha; grind
  have xb : x ≠ b := by have := t.fresh; have := sub hb; grind
  have xn : x ∉ U := fun h => t.fresh (sub h)
  have size := t.small
  have lo (i) (hi : i ∈ insert x U) : d - F.card ≤ (nb R (Y \ F) i).card := by
    have := t.ready.deg i (insert_subset_insert x sub hi)
    have := t.out i
    have := card_le_card (show nb R F i ⊆ F from nb_sub)
    omega
  have g := threePack _ _ (Y \ F) {x,a,b} (fun _ _ => nb_sub) dis (by simp [insert_subset_iff,ha,hb]) lo
  rw [card_insert_of_notMem xn,sz] at g
  simp only [sum_insert (show x ∉ ({a,b} : Finset V) by simp [xa,xb]),
    sum_insert (show a ∉ ({b} : Finset V) by simp [ne]),sum_singleton,
    card_insert_of_notMem (show x ∉ ({a,b} : Finset V) by simp [xa,xb]),
    card_insert_of_notMem (show a ∉ ({b} : Finset V) by simp [ne]),card_singleton] at g
  have := t.out a
  have := t.out b
  have := t.out x
  have := card_sdiff_add_card_eq_card t.sub
  have two : 2 ≤ U.card := by
    have le := card_le_card (show ({a,b} : Finset V) ⊆ U by simp [insert_subset_iff,ha,hb])
    simpa [ne] using le
  have gg := Nat.mul_le_mul_left ((nb R F x).card + 1 - (1+1+1)) (show 1 ≤ d-F.card by omega)
  omega

/-- Each pair of successors has at most one unit of combined degree excess
and missing incidences. Use a full successor to exchange the omitted vertex. -/
lemma Tight.many (t : Tight R X Y F x d) (ct : 2 ≤ (nb R F x).card) : False := by
  obtain ⟨L,f,o⟩ := t.cycle.orient
  let T := X.filter fun u => R x (L u)
  have ts : T ⊆ X := filter_subset ..
  have map : T.image L = nb R F x := by
    ext y
    rw [mem_nb,← (o.onto t.cycle.size).1]
    simp [T]; grind
  have szT : T.card = (nb R F x).card := by
    rw [← map,card_image_of_injOn]
    exact fun _ h _ j g => of_not_not fun n => (o.inj (ts h) (ts j) n).2 g
  let U := T.image f
  have sub : U ⊆ X := image_subset_iff.mpr fun _ h => (o.info (ts h)).1
  have sz : U.card = (nb R F x).card := by
    rw [← szT]
    exact card_image_of_injOn fun _ h _ j g => of_not_not fun n => (o.inj (ts h) (ts j) n).1 g
  have av (i) (hi : i ∈ U) :
      Disjoint (nb R (Y \ F) x) (nb R (Y \ F) i) := by
    obtain ⟨u,h,rfl⟩ := mem_image.mp hi
    exact t.avoid o (ts h) (mem_filter.mp h).2
  have dis : (↑(insert x U) : Set V).PairwiseDisjoint (nb R (Y \ F)) := by
    intro i hi j hj ne
    change Disjoint _ _
    rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
    · contradiction
    · exact av _ b
    · exact (av _ a).symm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp a
    obtain ⟨w,hw,rfl⟩ := mem_image.mp b
    have nu : u ≠ w := fun h => ne (congrArg f h)
    apply disjoint_left.mpr
    intro p hp gp
    simp at hp gp
    have := o.two (H := insert p F) (ts hu) (ts hw) nu t.fresh
      (o.info (ts hw)).2.2.1 (mem_filter.mp hw).2
      (o.info (ts hu)).2.2.1 (mem_filter.mp hu).2 hp.2 gp.2
      (by intro A B h j k; exact ⟨by grind,by grind,by grind,by ext; grind⟩)
    exact t.fail _ (insert_subset hp.1.1 t.sub) this
  have lim {a b} (ha : a ∈ U) (hb : b ∈ U) (n : a ≠ b) := t.twoBound U sub sz dis ha hb n
  have bnd := t.ready.bound
  have sm := t.small
  have dx := t.dx
  have szX := t.cycle.size
  have ix := card_insert_of_notMem t.fresh
  have du (a) (ha : a ∈ U) := t.deg (sub ha)
  have c (a : V) := card_le_card (show nb R F a ⊆ F from nb_sub)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨b,hb,ba⟩ := exists_mem_ne (show 1 < U.card by omega) a
  have ab := lim hb ha ba
  have := du a ha
  have := du b hb
  have := c a
  have := c b
  have eq : Y.card = 2*d := by omega
  obtain ⟨v,hv,w,hw,n,dv,dw,_⟩ := t.ready.high eq
  have notall : U.card ≠ F.card := by
    intro he
    have un := eq_of_subset_of_card_le sub (by omega)
    rw [← un] at hv hw
    rcases mem_insert.mp hv with h|h <;> rcases mem_insert.mp hw with j|j
    · exact n (h.trans j.symm)
    · obtain ⟨r,hr,rw'⟩ := exists_mem_ne (show 1 < U.card by omega) w
      have := lim hr j rw'
      have := du r hr
      have := c r
      have := c w
      subst v; omega
    · obtain ⟨r,hr,rv⟩ := exists_mem_ne (show 1 < U.card by omega) v
      have := lim hr h rv
      have := du r hr
      have := c r
      have := c v
      subst w; omega
    · have := lim h j n
      have := c v
      have := c w
      omega
  have lt := card_le_card sub
  obtain ⟨i,hi,full⟩ : ∃ i ∈ U, F.card ≤ (nb R F i).card := by
    by_cases h : F.card ≤ (nb R F a).card
    · exact ⟨a,ha,h⟩
    exact ⟨b,hb,by omega⟩
  have miss (j) (hj : j ∈ U) (ne : j ≠ i) : (nb R F j).card ≤ U.card := by
    rw [sz]
    apply t.best j (mem_insert_of_mem (sub hj)) F t.sub
    rw [erase_insert_of_ne (show x ≠ j by have := sub hj; have := t.fresh; grind)]
    obtain ⟨u,hu,h⟩ := mem_image.mp hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    rw [← h] at full
    exact o.exchange (ts hu) (ts hl) (by grind) t.fresh
      (mem_filter.mp hu).2 (mem_filter.mp hl).2 (nb_full full)
  obtain ⟨j,hj,ji⟩ := exists_mem_ne (show 1 < U.card by omega) i
  have ij := lim hj hi ji
  have := du j hj
  have := du i hi
  have := c i
  have := miss j hj ji
  have weak (l) (hl : l ∈ U) : (nb R Y l).card ≤ d := by
    by_cases h : l = i
    · subst l; omega
    have := miss l hl h
    have := lim hl hi h
    omega
  have small : U.card ≤ 2 := by
    by_contra! h
    obtain ⟨l,hl,ln⟩ := exists_mem_notMem_of_card_lt_card
      (show ({i,j} : Finset V).card < U.card by
        have := card_insert_le i ({j} : Finset V); simp at this; omega)
    simp at ln
    have := miss l hl ln.1
    have := lim hl hj ln.2
    have := du l hl
    omega
  have outside : ({v,w} : Finset V) ⊆ X \ U := by
    have vv : v ∉ U := fun h => (not_lt_of_ge (weak _ h)) dv
    have ww : w ∉ U := fun h => (not_lt_of_ge (weak _ h)) dw
    have vx : v ≠ x := by rintro rfl; omega
    have wx : w ≠ x := by rintro rfl; omega
    simp [insert_subset_iff,vv,ww,show v ∈ X by grind, show w ∈ X by grind]
  have z := card_le_card outside
  rw [card_sdiff_of_subset sub] at z
  simp [n] at z
  omega

def Covers (R : V → V → Prop) (X Y : Finset V) := ∃ F ⊆ Y, Tour R X F

lemma extend (g : Ready R X Y d) (big : 3 ≤ X.card)
    (prev : ∃ a ∈ X, Covers R (X.erase a) Y) : Covers R X Y := by
  by_contra no
  let T := (X ×ˢ Y.powerset).filter fun z => Tour R (X.erase z.1) z.2
  obtain ⟨a,ha,G,hG,c⟩ := prev
  have ne : T.Nonempty := ⟨(a,G),mem_filter.mpr
    ⟨mem_product.mpr ⟨ha,mem_powerset.mpr hG⟩,c⟩⟩
  obtain ⟨⟨x,F⟩,h,best⟩ := T.exists_max_image (fun z => (nb R z.2 z.1).card) ne
  simp [T] at h
  have t : Tight R (X.erase x) Y F x d := by
    refine ⟨notMem_erase _ _,by rwa [insert_erase h.1.1],
      by rw [card_erase_of_mem h.1.1]; omega,h.1.2,h.2,?_,?_⟩
    · rw [insert_erase h.1.1]
      exact fun _ sub cy => no ⟨_,sub,cy⟩
    · rw [insert_erase h.1.1]
      exact fun i hi A sub cy => best (i,A) (by simp [T,hi,sub,cy])
  rcases Nat.lt_trichotomy (nb R F x).card 1 with l|l|l
  · exact t.zero (by omega)
  · exact t.one l
  · exact t.many l

lemma Ready.cover (g : Ready R X Y d) : Covers R X Y := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    obtain ⟨v,w,hv,hw,n,e⟩ := g.anchor
    have sub : ({v,w} : Finset V) ⊆ X := by simp [insert_subset_iff,hv,hw]
    have sz : ({v,w} : Finset V).card = 2 := by simp [n]
    by_cases small : X.card ≤ 2
    · have c : 2 ≤ (nb R Y v ∩ nb R Y w).card := by
        rcases e with h|h|h
        · have := meet R Y v w
          have := g.deg v hv
          have := g.deg w hw
          omega
        · exact h.2.2.2
        · exact h.2.2.2 w hw
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (nb R Y v ∩ nb R Y w).card by omega)
      obtain ⟨b,hb,ba⟩ := exists_mem_ne c a
      simp at ha hb
      rw [← eq_of_subset_of_card_le sub (by omega)]
      have p : Alt R v {v,w} {a} w := .step ⟨ha.1.2,ha.2.2⟩ (by simp [n]) (by simp) (.one _)
      exact ⟨_,by simp [insert_subset_iff,ha.1.1,hb.1.1],p.close hb.2.2 hb.1.2 (by simp [ba])⟩
    obtain ⟨a,ha,h⟩ := exists_mem_notMem_of_card_lt_card
      (show ({v,w} : Finset V).card < X.card by omega)
    simp at h
    apply extend g (by omega)
    refine ⟨a,ha,ih _ (erase_ssubset ha) ⟨(card_le_card (erase_subset ..)).trans g.size,
      fun i hi => g.deg i (mem_erase.mp hi).2, v,w,by simp [hv,Ne.symm h.1],
      by simp [hw,Ne.symm h.2],n,?_⟩⟩
    rcases e with j|j|j
    · exact .inl j
    · exact .inr (.inl ⟨j.1,(card_le_card (erase_subset ..)).trans_lt j.2.1,j.2.2⟩)
    · exact .inr (.inr ⟨j.1,j.2.1,j.2.2.1,fun i hi => j.2.2.2 i (mem_erase.mp hi).2⟩)

lemma jackson (lo : 2 ≤ X.card) (hi : X.card ≤ d)
    (deg : ∀ a ∈ X, d ≤ (nb R Y a).card) (y : Y.card + 2 ≤ 2*d) : Covers R X Y := by
  obtain ⟨i,hi'⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨j,hj,n⟩ := exists_mem_ne lo i
  exact Ready.cover (d := d) ⟨hi,deg,j,i,hj,hi',n,.inl y⟩

end

/-! ## Ordinary paths and the Erdős–Gallai bound -/

section

variable {V : Type} [DecidableEq V] {R S : V → V → Prop}
  {P Q X Y A B T F G H U W : Finset V} {x y z a b v u w p q r : V} {m k h n d : ℕ}

lemma Path.rev (c : Pair R S) (p : Path R a P b) : Path R b P a := by
  induction p with
  | one => exact .one _
  | step g h _ ih => exact ih.snoc (c.sym g) h

lemma Path.join (p : Path R a P b) (q : Path R x Q y) (e : R b x) (d : Disjoint P Q) :
    Path R a (P ∪ Q) y := by
  induction p with
  | one => rw [singleton_union]; exact .step e (by simpa using d) q
  | step g h _ ih =>
    rw [disjoint_insert_left] at d
    rw [insert_union]
    exact .step g (by simp [h,d.1]) (ih e d.2)

lemma Path.trim (p : Path R a P b) (lo : 1 ≤ n) (hi : n ≤ P.card) :
    ∃ x Q, Path R x Q b ∧ Q ⊆ P ∧ Q.card = n := by
  induction p with
  | one b => exact ⟨_,_,.one _,Subset.rfl,by simp at hi ⊢; omega⟩
  | @step a y b P e h p ih =>
    by_cases c : (insert a P).card = n
    · exact ⟨_,_,.step e h p,Subset.rfl,c⟩
    rw [card_insert_of_notMem h] at c hi
    obtain ⟨x,Q,q,s,t⟩ := ih (by omega)
    exact ⟨_,_,q,s.trans (subset_insert ..),t⟩

def Cut (R : V → V → Prop) (a : V) (P : Finset V) (b u v : V) :=
  ∃ A B, Path R a A u ∧ Path R v B b ∧ Disjoint A B ∧ P = A ∪ B

lemma Cut.pre (h : Cut R a P b u v) (e : R x a) (n : x ∉ P) :
    Cut R x (insert x P) b u v := by
  obtain ⟨A,B,l,r,d,rfl⟩ := h
  exact ⟨_,_,.step e (by grind) l,r,disjoint_insert_left.mpr ⟨by grind,d⟩,by ext; grind⟩

lemma Path.before (p : Path R a P b) (hu : u ∈ P) (ne : u ≠ a) :
    ∃ w, Cut R a P b w u := by
  induction p with
  | one => simp_all
  | @step x y b P e n p ih =>
    by_cases h : u = y
    · subst u
      exact ⟨_,_,_,.one _,p,by simp [n],by simp⟩
    obtain ⟨w,g⟩ := ih (by grind) h
    exact ⟨w,g.pre e n⟩

lemma Path.turn (_c : Pair R S) (p : Path R a P b) (e : R b a) (hu : u ∈ P) :
    ∃ w, Path R u P w := by
  by_cases ne : u = a
  · subst u; exact ⟨_,p⟩
  obtain ⟨w,A,B,l,r,d,rfl⟩ := p.before hu ne
  exact ⟨_,by rw [union_comm]; exact r.join l e d.symm⟩

lemma nb_cons (x : V) (n : a ∉ P) :
    (nb R (insert a P) x).card = (nb R P x).card + if R x a then 1 else 0 := by
  by_cases g : R x a
  · rw [show nb R (insert a P) x = insert a (nb R P x) by ext; simp; grind,
        card_insert_of_notMem (by simp [n]),ite_eq_left g]
  · rw [show nb R (insert a P) x = nb R P x by ext; simp; grind,ite_eq_right g,add_zero]

/-- Count forbidden consecutive pairs along a path. -/
lemma Path.count (p : Path R a P b) (ban : ∀ u v, Cut R a P b u v → R x u → ¬ S y v) :
    (nb R P x).card + (nb S P y).card + 1 ≤
      P.card + (if R x b then 1 else 0) + (if S y a then 1 else 0) := by
  induction p with
  | one => simp [nb,filter_singleton]; split_ifs <;> simp
  | @step a w b P e n p ih =>
    specialize ih fun _ _ h => ban _ _ (h.pre e n)
    have h := ban a w ⟨_,_,.one _,p,by simp [n],by simp⟩
    rw [nb_cons _ n,nb_cons _ n,card_insert_of_notMem n]
    split_ifs at * <;> first | omega | grind

def Longest (R : V → V → Prop) (B P : Finset V) :=
  P ⊆ B ∧ ∀ x Q y, Path R x Q y → Q ⊆ B → Q.card ≤ P.card

lemma longest (R : V → V → Prop) (ne : B.Nonempty) :
    ∃ a P b, Path R a P b ∧ Longest R B P := by
  obtain ⟨z,hz⟩ := ne
  let T := B.powerset.filter fun P => ∃ a b, Path R a P b
  obtain ⟨P,hP,best⟩ := T.exists_max_image card
    ⟨{z},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hz),_,_,.one _⟩⟩
  obtain ⟨s,a,b,p⟩ := mem_filter.mp hP
  exact ⟨_,_,_,p,mem_powerset.mp s,fun _ _ _ q h =>
    best _ (mem_filter.mpr ⟨mem_powerset.mpr h,_,_,q⟩)⟩

lemma Longest.endSub (l : Longest R B P) (p : Path R a P b) :
    nb R B b = nb R P b := by
  ext x
  simp only [mem_nb]
  have ps := l.1
  constructor
  · rintro ⟨h,e⟩
    refine ⟨?_,e⟩
    by_contra n
    have := l.2 _ _ _ (p.snoc e n) (insert_subset h ps)
    rw [card_insert_of_notMem n] at this
    omega
  · exact fun h => ⟨ps h.1,h.2⟩

lemma Longest.close (c : Pair R S) (l : Longest R B P) (p : Path R a P b)
    (hi : P.card ≤ (nb R B a).card + (nb R B b).card) :
    ∀ x ∈ P, nb R B x = nb R P x := by
  rw [l.endSub (p.rev c),l.endSub p] at hi
  by_cases j : ∃ u v, Cut R a P b u v ∧ R b u ∧ R a v
  · obtain ⟨u,v,⟨A,C,t,s,d,eq⟩,bu,av⟩ := j
    have q : Path R a P v := by rw [eq]; exact t.join (s.rev c) (c.sym bu) d
    intro x hx
    obtain ⟨w,r⟩ := q.turn c (c.sym av) hx
    exact l.endSub (r.rev c)
  push Not at j
  have := p.count (x := b) (y := a) j
  simp [c.irr] at this
  omega

lemma Longest.insertBound (c : Pair R S) (l : Longest R B P) (p : Path R a P b)
    (hz : z ∈ B) (nz : z ∉ P) : 2*(nb R P z).card + 1 ≤ P.card := by
  have ban (u v) (g : Cut R a P b u v) (zu : R z u) (zv : R z v) : False := by
    obtain ⟨A,C,t,s,d,e⟩ := g
    have q := t.join (Path.step zv (by grind) s) (c.sym zu)
      (disjoint_insert_right.mpr ⟨by grind,d⟩)
    rw [union_insert,← e] at q
    have := l.2 _ _ _ q (insert_subset hz l.1)
    rw [card_insert_of_notMem nz] at this
    omega
  have no (u w) (g : Path R u P w) : ¬ R z w := by
    intro zw
    have h := mem_nb.mpr ⟨hz,c.sym zw⟩
    rw [l.endSub g] at h
    exact nz (mem_nb.mp h).1
  have := p.count (x := z) (y := z) ban
  rw [ite_eq_right (no _ _ p),ite_eq_right (no _ _ (p.rev c))] at this
  omega

lemma inc_split (d : Disjoint A B) (R : V → V → Prop) (T : Finset V) :
    inc R (A ∪ B) T = inc R A T + inc R B T := sum_union d

lemma inc_partition (c : Pair R S) (d : Disjoint A B) :
    inc R (A ∪ B) (A ∪ B) = inc R A A + 2*inc R A B + inc R B B := by
  rw [inc_split d,inc_flip c A (A ∪ B),inc_flip c B (A ∪ B),inc_split d,inc_split d,
      inc_flip c B A]
  omega

lemma nb_lt (c : Pair R S) (ha : a ∈ A) : (nb R A a).card < A.card := by
  have := card_le_card (show nb R (A.erase a) a ⊆ A.erase a from nb_sub)
  rw [nb_drop c] at this
  have := card_erase_add_one ha
  omega

/-- Erdős–Gallai path bound in summed-degree form. -/
lemma erdosGallai (c : Pair R S) (bound : ∀ a P b, Path R a P b → P ⊆ B → P.card ≤ n+1) :
    inc R B B ≤ B.card * n := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases ne : B.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp [inc]
    obtain ⟨a,P,b,p,l⟩ := longest R ne
    have del (A : Finset V) (sub : A ⊆ B) (pos : A.Nonempty)
        (small : inc R A A + 2*inc R A (B \ A) ≤ A.card*n) :
        inc R B B ≤ B.card*n := by
      have u : A ∪ (B \ A) = B := union_sdiff_of_subset sub
      have ds : Disjoint A (B \ A) := disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h
      have less := card_sdiff_add_card_eq_card sub
      have := card_pos.mpr pos
      have part := inc_partition c ds
      rw [u] at part
      have h := ih (B \ A) (ssubset_iff_of_subset sdiff_subset |>.mpr
        (by obtain ⟨x,hx⟩ := pos; exact ⟨x,sub hx,by simp [hx]⟩))
        (fun _ _ _ g s => bound _ _ _ g (s.trans sdiff_subset))
      have z := congrArg (· * n) less
      rw [add_mul] at z
      omega
    have low (x) (hx : x ∈ B) (d : 2*(nb R B x).card ≤ n) : inc R B B ≤ B.card*n := by
      apply del {x} (by simp [hx]) (by simp)
      rw [show inc R {x} {x} = 0 by simp [inc,nb,c.irr],
          show inc R {x} (B \ {x}) = (nb R B x).card by
            simp [inc,sdiff_singleton_eq_erase,nb_drop c], card_singleton]
      omega
    have bp := bound _ _ _ p l.1
    by_cases da : 2*(nb R B a).card ≤ n
    · exact low _ (l.1 p.ends.1) da
    by_cases db : 2*(nb R B b).card ≤ n
    · exact low _ (l.1 p.ends.2) db
    have flat := l.close c p (by omega)
    apply del P l.1 ⟨_,p.ends.1⟩
    have z : inc R P (B \ P) = 0 := by
      apply sum_eq_zero
      intro i hi
      apply card_eq_zero.mpr
      ext j
      have e := flat i hi
      simp
      intro hj hn r
      have h := mem_nb.mpr ⟨hj,r⟩
      rw [e] at h
      exact hn (mem_nb.mp h).1
    rw [z,mul_zero,add_zero]
    calc
      _ ≤ ∑ _ ∈ P, n := sum_le_sum fun i hi => by have := nb_lt c hi; omega
      _ = _ := by simp

end

/-! ## The balanced case -/

section

variable {V : Type} [DecidableEq V] {R S : V → V → Prop}
  {P Q X Y A B T F G H U W : Finset V} {x y z a b v u w p q r : V} {m k h n d : ℕ}

structure Side (R S : V → V → Prop) (F A B : Finset V) (v : V) (m k h : ℕ) : Prop where
  col : Pair R S
  min : 4 ≤ m
  sum : k+m=h+1
  big : 2*m ≤ h
  mem : v ∈ F
  av : v ∉ A
  bv : v ∉ B
  dis : Disjoint A B
  eq : insert v (A ∪ B) = F
  ra : ∀ a ∈ A, R v a
  rb : ∀ b ∈ B, S v b
  ca : A.card = h
  cb : B.card = h
  dr : ∀ z ∈ F, (nb R F z).card = h

namespace Side

variable (s : Side R S F A B v m k h)
include s

lemma af : A ⊆ F := by rw [← s.eq]; exact subset_union_left.trans (subset_insert ..)
lemma bf : B ⊆ F := by rw [← s.eq]; exact subset_union_right.trans (subset_insert ..)

lemma cross (hz : z ∈ B) : (nb R A z).card + (nb R B z).card = h := by
  have zv : z ≠ v := by rintro rfl; exact s.bv hz
  rw [nb_add s.dis s.eq (fun e => (s.col.comp zv).mp e (s.col.sym' (s.rb _ hz))),
    s.dr _ (s.bf hz)]

lemma pos (hz : z ∈ B) : (nb R A z).Nonempty := by
  have := s.cross hz
  have := nb_lt s.col hz
  have := s.cb
  exact card_pos.mp (by omega)

lemma full (hz : z ∈ B) (single : (nb R A z).card ≤ 1) (hw : w ∈ B) (n : w ≠ z) : R z w := by
  have := s.cross hz
  have := s.cb
  have := card_erase_add_one hz
  have e : nb R B z = B.erase z := by
    refine eq_of_subset_of_card_le ?_ (by omega)
    rw [← nb_drop s.col z B]
    exact nb_sub
  exact (mem_nb.mp (by rw [e]; exact mem_erase.mpr ⟨n,hw⟩ : w ∈ nb R B z)).2

lemma long (p : Path R a P b) (ps : P ⊆ B) (len : P.card + 3 = 2*m) :
    Copy R F m k := by
  have hm := s.min
  have ca := s.ca
  have cb := s.cb
  have hh := s.big
  have hk := s.sum
  by_contra no
  obtain ⟨y,hy⟩ := s.pos (ps p.ends.1)
  have imp (z) (q : Path R a P z) (x) (hx : x ∈ nb R A z) : y = x := by
    by_contra n
    exact no (attach s.col s.mem s.af s.bf s.dis s.bv s.ra q ps len hy hx n (by omega))
  have sub (z) (q : Path R a P z) : nb R A z ⊆ {y} := by
    intro x h
    exact mem_singleton.mpr (imp _ q _ h).symm
  have fullb {w} := s.full (w := w) (ps p.ends.2) ((card_le_card (sub _ p)).trans (by simp))
  have reachable (z) (hz : z ∈ P) (n : z ≠ a) : Path R a P z := by
    obtain ⟨u,Q,T,l,r,d,h⟩ := p.before hz n
    have ub : u ≠ b := fun he => disjoint_left.mp d l.ends.2 (he.symm ▸ r.ends.2)
    rw [h]
    exact l.join (r.rev s.col) (s.col.sym (fullb (ps (by rw [h]; simp [l.ends.2])) ub)) d
  have allP (z) (hz : z ∈ P) : R y z := by
    by_cases n : z = a
    · subst z; exact s.col.sym (mem_nb.mp hy).2
    obtain ⟨x,hx⟩ := s.pos (ps hz)
    rw [imp _ (reachable z hz n) _ hx]
    exact s.col.sym (mem_nb.mp hx).2
  have allB (z) (hz : z ∈ B) : R y z := by
    by_cases n : z ∈ P
    · exact allP _ n
    obtain ⟨l,Q,q,qsub,cq⟩ := p.trim (n := P.card-1) (by omega) (by omega)
    have nz : z ≠ b := by rintro rfl; exact n p.ends.2
    obtain ⟨x,hx⟩ := s.pos hz
    obtain ⟨r,hr⟩ := s.pos (ps (qsub q.ends.1))
    have ry : r = y := by
      by_cases la : l = a
      · subst l
        obtain ⟨j,hj⟩ := s.pos (ps p.ends.2)
        have yj := imp _ p _ hj
        by_contra ne
        exact no (attach s.col s.mem s.af s.bf s.dis s.bv s.ra p ps len hr hj
          (by grind) (by omega))
      · exact (imp _ (reachable _ (qsub q.ends.1) la) _ hr).symm
    rw [ry] at hr
    by_cases e : y = x
    · rw [e]; exact s.col.sym (mem_nb.mp hx).2
    have zq : z ∉ Q := fun h => n (qsub h)
    exact (no (attach s.col s.mem s.af s.bf s.dis s.bv s.ra (q.snoc (fullb hz nz) zq)
      (insert_subset hz (qsub.trans ps)) (by rw [card_insert_of_notMem zq]; omega)
      hr hx e (by omega))).elim
  have lim := card_le_card (show insert v B ⊆ nb R F y by
    refine insert_subset (mem_nb.mpr ⟨s.mem,s.col.sym (s.ra _ (mem_nb.mp hy).1)⟩) ?_
    exact fun z g => mem_nb.mpr ⟨s.bf g,allB z g⟩)
  rw [card_insert_of_notMem s.bv,s.dr _ (s.af (mem_nb.mp hy).1)] at lim
  omega

lemma finish (p : Path R a P b) (ps : P ⊆ B) (q : Path R y Q z) (qs : Q ⊆ F)
    (pq : Disjoint P Q) (vq : v ∉ Q) (e : R b y) (za : z ∈ A)
    (len : P.card + Q.card + 2 = 2*m) (count : m ≤ P.card)
    (ax : x ∈ nb R A a) (n : x ∉ Q) : Copy R F m k := by
  obtain ⟨xa,g⟩ := mem_nb.mp ax
  have xp : x ∉ P := fun h => disjoint_left.mp s.dis xa (ps h)
  have vp : v ∉ P := fun h => s.bv (ps h)
  have xv : v ≠ x := by rintro rfl; exact s.av xa
  have h := s.ca
  have j := s.sum
  refine copy_of s.col s.mem (.step (s.col.sym g) (by simp [xp,n]) (p.join q e pq))
    (insert_subset (s.af xa) (union_subset (ps.trans s.bf) qs))
    (by simp [xv,vp,vq]) ?_ (s.ra _ xa) (s.ra _ za) s.af s.ra ?_
  · rw [card_insert_of_notMem (by simp [xp,n]),card_union_of_disjoint pq]; omega
  · have sub : insert x (P ∪ Q) ∩ A ⊆ insert x Q := by
      intro i hi
      have g : i ∉ P := fun hj => disjoint_left.mp s.dis (mem_inter.mp hi).2 (ps hj)
      grind
    have := (card_le_card sub).trans (card_insert_le x Q)
    omega

lemma endA (p : Path R a P b) (l : Longest R B P) (q : Path R y Q z) (qs : Q ⊆ F)
    (pq : Disjoint P Q) (vq : v ∉ Q) (e : R b y) (za : z ∈ A)
    (len : P.card + Q.card + 2 = 2*m) (count : m ≤ P.card) : Copy R F m k := by
  have c := s.cross (l.1 p.ends.1)
  rw [l.endSub (p.rev s.col)] at c
  have := nb_lt s.col p.ends.1
  have := s.big
  obtain ⟨x,hx,n⟩ := exists_mem_notMem_of_card_lt_card
    (show Q.card < (nb R A a).card by omega)
  exact s.finish p l.1 q qs pq vq e za len count hx n

lemma short (p : Path R a P b) (l : Longest R B P) (count : m+1 ≤ P.card)
    (short : P.card + 4 ≤ 2*m) : Copy R F m k := by
  have hm := s.min
  have big := s.big
  obtain ⟨i,C,ac,ci,pc,pe⟩ : ∃ i C, R a i ∧ a ∉ C ∧ Path R i C b ∧ P = insert a C := by
    cases p with
    | one => simp at count; omega
    | step e n q => exact ⟨_,_,e,n,q,rfl⟩
  have cs : C ⊆ P := by rw [pe]; exact subset_insert ..
  obtain ⟨r,hr⟩ := s.pos (l.1 (cs pc.ends.1))
  let D := F \ insert r (insert v P)
  let t := 2*m - P.card - 2
  have low : 1 ≤ t := by unfold t; omega
  have tl : P.card + t + 2 = 2*m := by unfold t; omega
  have deg : ∀ z ∈ F, t ≤ (nb R D z).card := by
    intro z hz
    have u : nb R F z ⊆ nb R D z ∪ insert r (insert v P) := by
      intro w hw; simp [D] at hw ⊢; grind
    have := (card_le_card u).trans (card_union_le ..)
    have := card_insert_le r (insert v P)
    have := card_insert_le v P
    have := s.dr _ hz
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (low.trans (deg b (s.bf (l.1 p.ends.2))))
  obtain ⟨z,Q,q,qd,cq⟩ := Path.grow (mem_nb.mp hy).1 low
    (fun z hz => deg z (mem_sdiff.mp hz).1)
  have e := (mem_nb.mp hy).2
  have qs : Q ⊆ F := qd.trans sdiff_subset
  have pq : Disjoint P Q := disjoint_left.mpr fun w hw j =>
    (mem_sdiff.mp (qd j)).2 (by simp [hw])
  have vq : v ∉ Q := fun j => (mem_sdiff.mp (qd j)).2 (by simp)
  have rq : r ∉ Q := fun j => (mem_sdiff.mp (qd j)).2 (by simp)
  by_cases za : z ∈ A
  · exact s.endA p l q qs pq vq e za (by omega) (by omega)
  have zb : z ∈ B := by
    have zf := qs q.ends.2
    rw [← s.eq] at zf
    have := q.ends.2
    grind
  by_cases incl : nb R A z ⊆ insert r Q
  · have zp : z ∉ P := disjoint_right.mp pq q.ends.2
    have zz := l.insertBound s.col p zb zp
    have sub : nb R B z ⊆ nb R P z ∪ ((B \ P).erase z) := by
      intro w hw
      have nz : w ≠ z := by rintro rfl; exact s.col.irr _ (mem_nb.mp hw).2
      simp at hw ⊢; grind
    have := (card_le_card sub).trans (card_union_le ..)
    have := card_erase_add_one (mem_sdiff.mpr ⟨zb,zp⟩)
    have := card_sdiff_add_card_eq_card l.1
    have := s.cb
    have := s.cross zb
    have many : P.card + 1 ≤ 2*(nb R A z).card := by omega
    by_cases ok : ∃ u w, Cut R y Q z u w ∧ R z u ∧ w ∈ A
    · obtain ⟨u,w,⟨U,W,j,g,d,h⟩,zu,wa⟩ := ok
      have q' : Path R y Q w := by rw [h]; exact j.join (g.rev s.col) (s.col.sym zu) d
      exact s.endA p l q' qs pq vq e wa (by omega) (by omega)
    push Not at ok
    let J := fun (_ w : V) => w ∈ A
    have ban := q.count (S := J) (x := z) (y := z) ok
    have lim (M : Finset V) (sub' : nb R A z ⊆ insert r M) :
        (nb R A z).card ≤ M.card + 1 := (card_le_card sub').trans (card_insert_le ..)
    have one := lim (nb J Q z) (by
      intro w hw; have := incl hw; simp [J] at hw ⊢; grind)
    have two := lim (nb R Q z) (by
      intro w hw; have := incl hw; simp at hw ⊢; grind)
    simp [s.col.irr] at ban
    split_ifs at ban <;> omega
  obtain ⟨w,hw,wn⟩ := not_subset.mp incl
  simp at wn
  have wa := (mem_nb.mp hw).1
  have wp : w ∉ C := fun h => disjoint_left.mp s.dis wa (l.1 (cs h))
  have cle := card_insert_of_notMem ci
  rw [← pe] at cle
  exact s.finish pc (cs.trans l.1) (q.snoc (mem_nb.mp hw).2 wn.2)
    (insert_subset (s.af wa) qs)
    (disjoint_insert_right.mpr ⟨wp,pq.mono_left cs⟩)
    (by have := s.av; grind) e wa (by rw [card_insert_of_notMem wn.2]; omega)
    (by omega) hr (by grind)

lemma dense (hi : h*h ≤ 2*inc R B B) : Copy R F m k := by
  have ca := s.cb
  have big := s.big
  have hm := s.min
  obtain ⟨a,P,b,p,l⟩ := longest R (card_pos.mp (show 0 < B.card by omega))
  have count : m+1 ≤ P.card := by
    by_contra! h
    have g := erdosGallai (B := B) (n := m-1) s.col (fun i Q j r u =>
      (l.2 _ _ _ r u).trans (by omega))
    rw [ca] at g
    have j : m-1+1=m := by omega
    nlinarith
  by_cases long : 2*m-3 ≤ P.card
  · obtain ⟨x,Q,q,sub,sz⟩ := p.trim (n := 2*m-3) (by omega) long
    exact s.long q (sub.trans l.1) (by omega)
  exact s.short p l count (by omega)
end Side

end

/-! ## The initial cut in an unbalanced colouring -/

section

variable {V : Type} [DecidableEq V] {R S : V → V → Prop}
  {P Q X Y A B T F G H U W : Finset V} {x y z a b v u w p q r : V} {m k h n d : ℕ}

lemma fullPath (ne : X.Nonempty) (sz : X.card ≤ Y.card+1)
    (all : ∀ a ∈ X, ∀ b ∈ Y, R a b) :
    ∃ a b F, Alt R a X F b ∧ F ⊆ Y := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    obtain ⟨x,hx⟩ := ne
    by_cases sm : X.card ≤ 1
    · have h := eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by simpa using sm)
      rw [← h]
      exact ⟨_,_,_,.one _,empty_subset _⟩
    have := card_erase_add_one hx
    obtain ⟨a,b,F,t,s⟩ := ih (X.erase x) (erase_ssubset hx)
      (card_pos.mp (by omega)) (by omega) (fun i hi => all i (mem_erase.mp hi).2)
    have := t.size
    obtain ⟨y,hy,n⟩ := exists_mem_notMem_of_card_lt_card (show F.card < Y.card by omega)
    have h : Alt R x (insert x (X.erase x)) (insert y F) b :=
      .step ⟨all x hx y hy,all _ (mem_erase.mp t.ends.1).2 y hy⟩ (notMem_erase _ _) n t
    rw [insert_erase hx] at h
    exact ⟨_,_,_,h,insert_subset hy s⟩

lemma arm (ne : X.Nonempty) (sz : X.card < Y.card)
    (all : ∀ a ∈ X, ∀ b ∈ Y, R a b) (pY : p ∈ Y) :
    ∃ a b F q, Alt R a X F b ∧ insert q (insert p F) ⊆ Y ∧ q ∉ insert p F ∧ p ∉ F := by
  have := card_erase_add_one pY
  obtain ⟨a,b,F,t,s⟩ := fullPath ne (Y := Y.erase p) (by omega)
    (fun i h j g => all i h j (mem_erase.mp g).2)
  have := t.size
  obtain ⟨q,hq,n⟩ := exists_mem_notMem_of_card_lt_card (show F.card < (Y.erase p).card by omega)
  exact ⟨_,_,_,q,t,insert_subset (mem_erase.mp hq).2 (insert_subset pY (s.trans (erase_subset ..))),
    by simp [n,(mem_erase.mp hq).1],fun h => notMem_erase _ _ (s h)⟩

lemma bridge (ux : U.Nonempty) (wx : W.Nonempty) (un : U.card < A.card)
    (wn : W.card < B.card) (ua : ∀ i ∈ U, ∀ j ∈ A, R i j)
    (wb : ∀ i ∈ W, ∀ j ∈ B, R i j) (va : ∀ j ∈ A, R v j)
    (vb : ∀ j ∈ B, R v j) (pa : p ∈ A) (qb : q ∈ B) (xp : R x p) (xq : R x q)
    (d : Disjoint U W) (dd : Disjoint A B) (xn : x ∉ U ∪ W) (vn : v ∉ insert x (U ∪ W)) :
    Covers R (insert v (insert x (U ∪ W))) (A ∪ B) := by
  obtain ⟨a,b,F,y,l,f,yn,pn⟩ := arm ux un ua pa
  obtain ⟨i,j,G,z,k,g,zn,qn⟩ := arm wx wn wb qb
  simp only [insert_subset_iff] at f g
  have dj := disjoint_left.mp dd
  have s : Alt R x (insert x W) (insert q G) j :=
    .step ⟨xq,wb _ k.ends.1 _ qb⟩ (by grind) qn k
  have t := l.join s (y := p) ⟨ua _ l.ends.2 _ pa,xp⟩
    (disjoint_insert_right.mpr ⟨by grind,d⟩)
    (dd.mono f.2.2 (insert_subset qb g.2.2))
    (by have := disjoint_left.mp dd pa; grind)
  rw [union_insert] at t
  have r : Alt R v (insert v (insert x (U ∪ W))) (insert y (insert p (F ∪ insert q G))) j :=
    .step ⟨va _ f.1,ua _ l.ends.1 _ f.1⟩ vn
      (by have := disjoint_left.mp dd f.1; grind) t
  have nz : z ∉ insert y (insert p (F ∪ insert q G)) := by
    have := disjoint_right.mp dd g.1
    grind
  exact ⟨_,by simp only [insert_subset_iff,union_subset_iff]; grind,
    r.close (wb _ k.ends.2 _ g.1) (vb _ g.1) nz⟩

lemma retain (h : A ⊆ X) (lo : A.card ≤ m) (hi : m ≤ X.card) :
    ∃ U ⊆ X, A ⊆ U ∧ U.card = m := by
  have := card_sdiff_add_card_eq_card h
  obtain ⟨W,g,e⟩ := exists_subset_card_eq (show m-A.card ≤ (X \ A).card by omega)
  refine ⟨A ∪ W,union_subset h (g.trans sdiff_subset),subset_union_left,?_⟩
  have ds : Disjoint A W := disjoint_left.mpr fun _ h g' => (mem_sdiff.mp (g g')).2 h
  rw [card_union_of_disjoint ds]
  omega

lemma anchored (lo : 2 ≤ m) (_hi : m ≤ d) (sz : m ≤ X.card)
    (deg : ∀ a ∈ X, d ≤ (nb R Y a).card)
    (eq : Y.card+1 = 2*d) (lt : m < d)
    (vx : v ∈ X) (wx : w ∈ X) (n : nb R Y v ≠ nb R Y w)
    (c : 2 ≤ (nb R Y v ∩ nb R Y w).card) :
    ∃ U ⊆ X, U.card = m ∧ v ∈ U ∧ Covers R U Y := by
  have ne : v ≠ w := fun e => n (congrArg (nb R Y) e)
  obtain ⟨U,u,p,l⟩ := retain (A := {v,w}) (by simp [insert_subset_iff,vx,wx]) (by simpa [ne] using lo) sz
  simp [insert_subset_iff] at p
  exact ⟨U,u,l,p.1,Ready.cover (d := d)
    ⟨by omega,fun i h => deg _ (u h),v,w,p.1,p.2,ne,.inr (.inl ⟨eq,by omega,n,c⟩)⟩⟩

lemma completeTour (lo : 2 ≤ m) (hi : m ≤ Y.card) (sz : m = X.card)
    (all : ∀ i ∈ X, ∀ j ∈ Y, R i j) : Covers R X Y := by
  apply jackson (d := Y.card) (by omega) (by omega) _ (by omega)
  intro i h
  rw [show nb R Y i = Y by ext j; simp; exact fun h' => all i h _ h']

lemma Covers.mono (h : Covers R X A) (s : A ⊆ Y) : Covers R X Y := by
  obtain ⟨G,sub,t⟩ := h
  exact ⟨G,sub.trans s,t⟩

/-- Only two possible blue neighbourhoods if the anchored lemma cannot apply. -/
lemma twoTypes (lo : 4 ≤ m) (lt : m < d) (sz : m ≤ X.card)
    (eq : Y.card+1 = 2*d) (deg : ∀ a ∈ X, d ≤ (nb R Y a).card)
    (no : ∀ U ⊆ X, U.card = m → ¬ Covers R U Y) :
    ∃ A B, A ⊆ Y ∧ B ⊆ Y ∧ A.card = d ∧ B.card = d ∧ (A ∩ B).card = 1 ∧
      ∀ a ∈ X, nb R Y a = A ∨ nb R Y a = B := by
  have small (a) (ha : a ∈ X) (b) (hb : b ∈ X) (ne : nb R Y a ≠ nb R Y b) :
      (nb R Y a ∩ nb R Y b).card = 1 := by
    by_cases j : 2 ≤ (nb R Y a ∩ nb R Y b).card
    · obtain ⟨U,u,g,_,h⟩ := anchored (by omega) (by omega) sz deg eq lt ha hb ne j
      exact (no U u g h).elim
    have := meet R Y a b
    have := deg a ha
    have := deg b hb
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < X.card by omega)
  by_cases same : ∀ b ∈ X, nb R Y a = nb R Y b
  · obtain ⟨U,u,g⟩ := exists_subset_card_eq sz
    exact (no U u g ((completeTour (by omega) ((show m ≤ d by omega).trans (deg a ha))
      g.symm (R := R) (by
        intro i hi j hj
        rw [same _ (u hi)] at hj
        exact (mem_nb.mp hj).2)).mono nb_sub)).elim
  push Not at same
  obtain ⟨b,hb,n⟩ := same
  have c := small a ha b hb n
  have := meet R Y a b
  have := deg a ha
  have := deg b hb
  refine ⟨_,_,nb_sub (R := R) (x := a) (A := Y),nb_sub (R := R) (x := b),
    by omega,by omega,c,?_⟩
  intro i hi
  by_contra! h
  have := small i hi a ha h.1
  have := small i hi b hb h.2
  have := deg i hi
  have sub : nb R Y i ∩ (nb R Y a ∪ nb R Y b) ⊆
      (nb R Y i ∩ nb R Y a) ∪ (nb R Y i ∩ nb R Y b) := by intro j hj; grind
  have := (card_le_card sub).trans (card_union_le ..)
  have := cap (show nb R Y i ⊆ Y from nb_sub)
    (union_subset (show nb R Y a ⊆ Y from nb_sub) (show nb R Y b ⊆ Y from nb_sub))
  have := card_union_add_card_inter (nb R Y a) (nb R Y b)
  omega

/-- If no red cycle through v is found on this cut,
there is a blue alternating cycle. -/
lemma crossCycle (c : Pair R S) (lo : 4 ≤ m) (lt : m < d)
    (ca : A.card+1 = 2*d) (cb : 2*m ≤ B.card+1) (ab : Disjoint A B)
    (vn : v ∉ B) (va : ∀ i ∈ A, R v i)
    (no : ∀ U ⊆ B, U.card+1 = m → ¬ Covers R (insert v U) A) :
    ∃ U ⊆ B, U.card = m ∧ Covers S U A := by
  let H := B.filter fun b => d ≤ (nb R A b).card
  let T := B \ H
  have hb : H ⊆ B := filter_subset ..
  have tb : T ⊆ B := sdiff_subset
  have red (i) (hi : i ∈ H) : d ≤ (nb R A i).card := (mem_filter.mp hi).2
  have blue (i) (hi : i ∈ T) : d ≤ (nb S A i).card := by
    have := degree_sum c (disjoint_right.mp ab (tb hi))
    have := mem_sdiff.mp hi
    have low : ¬ d ≤ (nb R A i).card := fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨tb hi,h⟩)
    omega
  have small : H.card+1 < m := by
    by_contra! h
    obtain ⟨U,u,g⟩ := exists_subset_card_eq (show m-1 ≤ H.card by omega)
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < U.card by omega)
    have nv : v ∉ U := fun h => vn (hb (u h))
    have e : nb R A v = A := by ext; simp; grind
    apply no U (u.trans hb) (by omega)
    by_cases ne : nb R A v = nb R A w
    · by_cases eq : ∀ a ∈ U, nb R A a = A
      · apply completeTour (m := m) (by omega) (by omega)
          (by rw [card_insert_of_notMem nv]; omega)
        intro i hi j hj
        rcases mem_insert.mp hi with rfl|h'
        · exact va j hj
        exact (mem_nb.mp (by rw [eq _ h']; exact hj : j ∈ nb R A i)).2
      push Not at eq
      obtain ⟨i,hi,nn⟩ := eq
      refine Ready.cover (d := d) ⟨by rw [card_insert_of_notMem nv]; omega,?_,
        v,i,mem_insert_self ..,mem_insert_of_mem hi,by grind,.inr (.inl
          ⟨ca,by rw [card_insert_of_notMem nv]; omega,by grind,?_⟩)⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|h'
        · rw [e]; omega
        exact red _ (u h')
      rw [e,inter_eq_right.mpr nb_sub]
      exact (show 2 ≤ d by omega).trans (red _ (u hi))
    refine Ready.cover (d := d) ⟨by rw [card_insert_of_notMem nv]; omega,?_,
      v,w,mem_insert_self ..,mem_insert_of_mem hw,by grind,.inr (.inl
        ⟨ca,by rw [card_insert_of_notMem nv]; omega,ne,?_⟩)⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h'
      · rw [e]; omega
      exact red _ (u h')
    rw [e,inter_eq_right.mpr nb_sub]
    exact (show 2 ≤ d by omega).trans (red _ (u hw))
  have sz : T.card + H.card = B.card := card_sdiff_add_card_eq_card hb
  by_contra! fail
  obtain ⟨C,D,cs,ds,cc,cd,inter,types⟩ :=
    twoTypes lo lt (show m ≤ T.card by omega) ca blue
      (fun U sub => fail U (sub.trans tb))
  let L := A \ C
  let M := A \ D
  have ls : L ⊆ A := sdiff_subset
  have ms : M ⊆ A := sdiff_subset
  have cl : L.card + d = 2*d-1 := by
    have : L.card + C.card = A.card := card_sdiff_add_card_eq_card cs
    omega
  have cm : M.card + d = 2*d-1 := by
    have : M.card + D.card = A.card := card_sdiff_add_card_eq_card ds
    omega
  have un := eq_of_subset_of_card_le (union_subset cs ds) (by
    have := card_union_add_card_inter C D; omega)
  have lm : Disjoint L M := by
    apply disjoint_left.mpr
    intro z h g
    simp [L,M] at h g
    have hh := h.1
    rw [← un] at hh
    grind
  let group (Z : Finset V) := B.filter fun b => ∀ a ∈ Z, R b a
  have gb (Z) : group Z ⊆ B := filter_subset ..
  have all (Z) (b) (j : b ∈ group Z) := (mem_filter.mp j).2
  have few (Z) (sub : Z ⊆ A) (big : m ≤ Z.card) : (group Z).card+1 < m := by
    by_contra! h
    obtain ⟨U,u,g⟩ := exists_subset_card_eq (show m-1 ≤ (group Z).card by omega)
    have nv : v ∉ U := fun h => vn (gb Z (u h))
    apply no U (u.trans (gb Z)) (by omega)
    apply Covers.mono _ sub
    apply completeTour (m := m) (by omega) big (by rw [card_insert_of_notMem nv]; omega)
    intro i hi j hj
    rcases mem_insert.mp hi with rfl|h'
    · exact va _ (sub hj)
    exact all Z i (u h') j hj
  have lf := few L ls (by omega)
  have mf := few M ms (by omega)
  have tg : T ⊆ group L ∪ group M := by
    intro b h
    have hh (Z) (e : nb S A b = Z) : b ∈ group (A \ Z) := by
      refine mem_filter.mpr ⟨tb h,fun a ha => ?_⟩
      obtain ⟨g,n⟩ := mem_sdiff.mp ha
      apply (c.comp (show b ≠ a by rintro rfl; exact disjoint_left.mp ab g (tb h))).mpr
      exact fun j => n (e ▸ mem_nb.mpr ⟨g,j⟩)
    exact mem_union.mpr ((types b h).imp (hh C) (hh D))
  have le := (card_le_card tg).trans (card_union_le ..)
  obtain ⟨x,hx,xn⟩ := exists_mem_notMem_of_card_lt_card
    (show (group L ∪ group M).card < B.card by have := card_union_le (group L) (group M); omega)
  have xh : x ∈ H := by
    by_contra h
    exact xn (tg (mem_sdiff.mpr ⟨hx,h⟩))
  have hits (Z K : Finset V) (zs : Z ⊆ A) (ks : K ⊆ A) (ck : K.card + d = 2*d-1)
      (zk : Disjoint Z K) (n : x ∉ group K) (e : Z.card+d = 2*d-1) :
      ∃ p ∈ Z, R x p := by
    by_contra! h
    have sub : nb R A x ⊆ A \ Z := by
      intro j hj; simp at hj ⊢; grind
    have := card_sdiff_add_card_eq_card zs
    have := red _ xh
    have eq := eq_of_subset_of_card_le sub (by omega)
    apply n
    refine mem_filter.mpr ⟨hx,fun j hj => ?_⟩
    -- K is the other side of the partition, hence a subset of A.
    exact (mem_nb.mp (by rw [eq]; exact mem_sdiff.mpr ⟨ks hj,disjoint_right.mp zk hj⟩ :
      j ∈ nb R A x)).2
  obtain ⟨p,hp,xp⟩ := hits L M ls ms cm lm (by grind) cl
  obtain ⟨q,hq,xq⟩ := hits M L ms ls cl lm.symm (by grind) cm
  have gd : Disjoint (T ∩ group L) (T ∩ group M) := by
    apply disjoint_left.mpr
    intro b h j
    have r := all _ _ (mem_inter.mp h).2
    have s := all _ _ (mem_inter.mp j).2
    have bt := (mem_inter.mp h).1
    have sub : L ∪ M ⊆ nb R A b := by
      intro i hi
      rcases mem_union.mp hi with g|g
      · exact mem_nb.mpr ⟨ls g,r _ g⟩
      · exact mem_nb.mpr ⟨ms g,s _ g⟩
    have k := card_le_card sub
    rw [card_union_of_disjoint lm] at k
    have := degree_sum c (disjoint_right.mp ab (tb bt))
    have := blue b bt
    omega
  have eq : T = (T ∩ group L) ∪ (T ∩ group M) := by
    ext i
    simp only [mem_union,mem_inter]
    have h : i ∈ T → i ∈ group L ∨ i ∈ group M := fun hi => mem_union.mp (tg hi)
    tauto
  have sz' := congrArg card eq
  rw [card_union_of_disjoint gd] at sz'
  have := card_le_card (show T ∩ group L ⊆ group L from inter_subset_right)
  have := card_le_card (show T ∩ group M ⊆ group M from inter_subset_right)
  let a := min (m-3) (T ∩ group L).card
  have asz : 1 ≤ a ∧ a ≤ m-3 ∧ a ≤ (T ∩ group L).card ∧
      m-2-a ≤ (T ∩ group M).card := by unfold a; omega
  obtain ⟨U,u,cu⟩ := exists_subset_card_eq asz.2.2.1
  obtain ⟨W,w,cw⟩ := exists_subset_card_eq asz.2.2.2
  have uw := gd.mono u w
  have g : U ∪ W ⊆ group L ∪ group M :=
    union_subset_union (u.trans inter_subset_right) (w.trans inter_subset_right)
  have ub : U ∪ W ⊆ B := g.trans (union_subset (gb _) (gb _))
  have xuw : x ∉ U ∪ W := fun j => xn (g j)
  have ub' := insert_subset hx ub
  apply no _ ub' (by rw [card_insert_of_notMem xuw,card_union_of_disjoint uw]; omega)
  exact (bridge (card_pos.mp (show 0 < U.card by omega)) (card_pos.mp (show 0 < W.card by omega))
    (by omega) (by omega) (fun _ j => all L _ (mem_inter.mp (u j)).2)
    (fun _ j => all M _ (mem_inter.mp (w j)).2)
    (fun _ j => va _ (ls j)) (fun _ j => va _ (ms j))
    hp hq xp xq uw lm xuw (fun h => vn (ub' h))).mono (union_subset ls ms)

end

/-! ## Using the blue cycle -/

section

variable {V : Type} [DecidableEq V] {R S : V → V → Prop}
  {P Q X Y A B T F G H U W : Finset V} {x y z a b v u w p q r : V} {m k h n d : ℕ}

lemma copyTour (c : Pair R S) (t : Tour R X Y) (dis : Disjoint X Y) (xF : X ⊆ F)
    (yF : Y ⊆ F) (sz : X.card = m) (lo : 2 ≤ m)
    (vC : v ∈ X ∪ Y) (left : k ≤ (nb R (F \ (X ∪ Y)) v).card) : Copy R F m k := by
  obtain ⟨a,b,P,p,n,e,g,h⟩ := t.center c dis vC (by omega)
  have f := union_subset xF yF
  have ps : P ⊆ X ∪ Y := by rw [← e]; exact subset_insert ..
  refine ⟨v,f vC,a,P,b,p,ps.trans f,n,?_,g,h,left.trans (card_le_card ?_)⟩
  · rw [← card_insert_of_notMem n,e,card_union_of_disjoint dis,← t.size,sz]; omega
  · intro j hj
    rw [← e] at hj
    simp at hj ⊢
    grind

lemma redPath (sz : W.card = 2*m) (hm : 4 ≤ m) (ms : m ≤ d) (cd : Y.card = 2*d)
    (deg : ∀ i ∈ W, d ≤ (nb R Y i).card) :
    ∃ U ⊆ W, ∃ G ⊆ Y, ∃ a b, Alt R a U G b ∧ U.card = m := by
  let T := W.powerset.filter fun U => U.card ≤ m ∧ ∃ G ⊆ Y, ∃ a b, Alt R a U G b
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨U,h,best⟩ := exists_max_image T card
    ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (by simp [hi]),by simp; omega,_,empty_subset _,_,_,.one _⟩⟩
  obtain ⟨u,lim,G,gy,a,b,t⟩ := mem_filter.mp h
  have uw := mem_powerset.mp u
  by_cases eq : U.card = m
  · exact ⟨U,uw,G,gy,a,b,t,eq⟩
  have := t.size
  let P := nb R Y a \ G
  have ps : P ⊆ Y := sdiff_subset.trans nb_sub
  have pc : 2 ≤ P.card := by
    have := deg _ (uw t.ends.1)
    have := card_le_card (show G ∩ nb R Y a ⊆ G from inter_subset_left)
    unfold P
    rw [card_sdiff]
    omega
  have avoid (j) (hj : j ∈ W \ U) : nb R (Y \ P) j = nb R Y j := by
    obtain ⟨jw,n⟩ := mem_sdiff.mp hj
    have ban (p) (hp : p ∈ P) (jp : R j p) : False := by
      obtain ⟨e,g⟩ := mem_sdiff.mp hp
      have k : Alt R j (insert j U) (insert p G) b := .step ⟨jp,(mem_nb.mp e).2⟩ n g t
      have le := best (insert j U) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset jw uw),
        by rw [card_insert_of_notMem n]; omega,_,insert_subset (ps hp) gy,_,_,k⟩)
      rw [card_insert_of_notMem n] at le
      omega
    ext; simp; grind
  have := card_sdiff_add_card_eq_card uw
  obtain ⟨X,x,sx⟩ := exists_subset_card_eq (show m ≤ (W \ U).card by omega)
  have := card_sdiff_add_card_eq_card ps
  obtain ⟨F,f,cy⟩ := jackson (X := X) (Y := Y \ P) (R := R)
    (by omega) (by omega : X.card ≤ d)
    (fun j h => by rw [avoid _ (x h)]; exact deg _ (mem_sdiff.mp (x h)).1) (by omega)
  obtain ⟨i,j,y,H,r,_,_,rfl⟩ := cy
  exact ⟨X,x.trans sdiff_subset,H,(subset_insert ..).trans (f.trans sdiff_subset),_,_,r,sx⟩

lemma afterBlue (c : Pair R S) (hm : 4 ≤ m) (ms : m ≤ d) (hk : k = d+1)
    (vF : v ∈ F) (vC : v ∉ X) (xs : X ⊆ F) (cx : X.card = 2*m)
    (ys : Y ⊆ F) (cy : Y.card = 2*d) (vy : v ∉ Y) (xy : Disjoint X Y)
    (count : m ≤ (nb R X v).card) (dv : d+1 ≤ (nb R Y v).card)
    (deg : ∀ z ∈ X, d ≤ (nb R Y z).card ∧ (¬ R v z → d+1 ≤ (nb R Y z).card)) :
    Copy R F m k := by
  let W := nb R X v
  let U := X \ W
  have wx : W ⊆ X := nb_sub
  have ux : U ⊆ X := sdiff_subset
  have uw : Disjoint W U := disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h
  have size : U.card + W.card = X.card := card_sdiff_add_card_eq_card wx
  have wv (a) (ha : a ∈ W) := (mem_nb.mp ha).2
  have du (a) (ha : a ∈ U) : d+1 ≤ (nb R Y a).card :=
    (deg _ (ux ha)).2 (fun h => (mem_sdiff.mp ha).2 (mem_nb.mpr ⟨ux ha,h⟩))
  have usePath (V' G : Finset V) (a b) (w : V' ⊆ W) (g : G ⊆ Y)
      (p : Alt R a V' G b) (sz : V'.card = m)
      (extra : W.card = 2*m ∨ Disjoint (nb R Y v) G) : Copy R F m k := by
    have dd := xy.mono (w.trans wx) g
    have vn : v ∉ V' ∪ G := by
      simp only [mem_union,not_or]; exact ⟨fun h => vC (wx (w h)),fun h => vy (g h)⟩
    have js := union_subset (w.trans (wx.trans xs)) (g.trans ys)
    have l := p.size
    refine ⟨v,vF,_,_,_,p.flatten c dd,js,vn,by rw [card_union_of_disjoint dd]; omega,
      wv _ (w p.ends.1),wv _ (w p.ends.2),?_⟩
    let L := nb R Y v
    have d' : Disjoint W L := xy.mono wx nb_sub
    have sub : (W \ V') ∪ (L \ G) ⊆ nb R (F.erase v) v \ (V' ∪ G) := by
      intro i hi
      have iw (h : i ∈ W) : i ∉ G := fun j => disjoint_left.mp xy (wx h) (g j)
      have il (h : i ∈ L) : i ∉ V' := fun j => disjoint_right.mp xy (nb_sub h) (wx (w j))
      rcases mem_union.mp hi with h|h
      · obtain ⟨h,n⟩ := mem_sdiff.mp h
        have iv : i ≠ v := by rintro rfl; exact vC (wx h)
        simp [xs (wx h),iv,wv i h,n,iw h]
      obtain ⟨h,n⟩ := mem_sdiff.mp h
      have iv : i ≠ v := by rintro rfl; exact vy (nb_sub h)
      simp [ys (nb_sub h),(mem_nb.mp h).2,iv,n,il h]
    apply le_trans _ (card_le_card sub)
    rw [card_union_of_disjoint (d'.mono sdiff_subset sdiff_subset),card_sdiff_of_subset w,card_sdiff]
    change d+1 ≤ L.card at dv
    have := card_le_card (show G ∩ L ⊆ G from inter_subset_left)
    rcases extra with e|e
    · omega
    rw [disjoint_iff_inter_eq_empty.mp e.symm,card_empty]
    change m ≤ W.card at count
    omega
  by_cases full : W.card = 2*m
  · obtain ⟨T,t,G,g,a,b,p,l⟩ := redPath full hm ms cy (fun i j => (deg _ (wx j)).1)
    exact usePath T G a b t g p l (.inl full)
  have useTour (T) (sub : T ⊆ X) (l : T.card+1 = m)
      (save : m ≤ (W \ T).card) (co : Covers R (insert v T) Y) : Copy R F m k := by
    obtain ⟨G,g,t⟩ := co
    have vt : v ∉ T := fun h => vC (sub h)
    have dd := disjoint_insert_left.mpr
      (show v ∉ G ∧ Disjoint T G from ⟨fun h => vy (g h),xy.mono sub g⟩)
    have sm : (insert v T).card = m := by rw [card_insert_of_notMem vt]; omega
    apply copyTour c t dd (insert_subset vF (sub.trans xs)) (g.trans ys) sm (by omega)
      (mem_union_left _ (mem_insert_self ..))
    have L : (W \ T) ∪ (nb R Y v \ G) ⊆ nb R (F \ (insert v T ∪ G)) v := by
      intro i hi
      rcases mem_union.mp hi with h|h
      · obtain ⟨h,n⟩ := mem_sdiff.mp h
        have iv : i ≠ v := by rintro rfl; exact vC (wx h)
        have ig : i ∉ G := fun j => disjoint_left.mp xy (wx h) (g j)
        simp [xs (wx h),iv,n,ig,wv _ h]
      obtain ⟨h,n⟩ := mem_sdiff.mp h
      have iv : i ≠ v := by rintro rfl; exact vy (nb_sub h)
      have it : i ∉ T := fun j => disjoint_left.mp xy (sub j) (nb_sub h)
      simp [ys (nb_sub h),iv,it,n,(mem_nb.mp h).2]
    apply le_trans _ (card_le_card L)
    rw [card_union_of_disjoint (xy.mono (sdiff_subset.trans wx) (sdiff_subset.trans nb_sub)),card_sdiff (s := G) (t := nb R Y v)]
    have := card_le_card (show G ∩ nb R Y v ⊆ G from inter_subset_left)
    have := t.size
    have := card_sdiff (s := G) (t := nb R Y v)
    omega
  change m ≤ W.card at count
  by_cases enough : m-1 ≤ U.card
  · obtain ⟨T,t,l⟩ := exists_subset_card_eq enough
    have vt : v ∉ T := fun h => vC (ux (t h))
    apply useTour T (t.trans ux) (by omega)
    · rw [card_sdiff,disjoint_iff_inter_eq_empty.mp (uw.mono_right t).symm,card_empty]; omega
    apply jackson (d := d+1) (by rw [card_insert_of_notMem vt]; omega)
      (by rw [card_insert_of_notMem vt]; omega) _ (by omega)
    intro i hi
    rcases mem_insert.mp hi with rfl|g
    · exact dv
    exact du _ (t g)
  let L := nb R Y v
  let H := W.filter fun i => 2 ≤ (L ∩ nb R Y i).card
  have hw : H ⊆ W := filter_subset ..
  by_cases ok : m-1-U.card ≤ H.card
  · obtain ⟨T,t,l⟩ := exists_subset_card_eq ok
    have d' := uw.mono_left (t.trans hw)
    have sub := union_subset (t.trans (hw.trans wx)) ux
    have vn : v ∉ T ∪ U := fun h => vC (sub h)
    have len : (T ∪ U).card+1 = m := by rw [card_union_of_disjoint d']; omega
    apply useTour _ sub len
    · have h : W \ (T ∪ U) = W \ T := by ext; have := disjoint_left.mp uw; grind
      rw [h,card_sdiff_of_subset (t.trans hw)]; omega
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
    refine Ready.cover (d := d)
      ⟨by rw [card_insert_of_notMem vn]; omega,?_,v,u,mem_insert_self ..,
        mem_insert_of_mem (mem_union_right _ hu),by grind,
        .inr (.inr ⟨cy,dv,du _ hu,?_⟩)⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|g
      · omega
      exact (deg i (sub g)).1
    intro i hi
    rcases mem_insert.mp hi with rfl|g
    · rw [inter_self]; omega
    rcases mem_union.mp g with h|h
    · exact (mem_filter.mp (t h)).2
    have := meet R Y v i
    have := du i h
    omega
  have := card_sdiff_add_card_eq_card hw
  obtain ⟨T,t,l⟩ := exists_subset_card_eq (show m ≤ (W \ H).card by omega)
  have sz : (Y \ L).card + L.card = Y.card := card_sdiff_add_card_eq_card nb_sub
  change d+1 ≤ L.card at dv
  have complete (i) (hi : i ∈ T) : Y \ L = nb R Y i \ L ∧ d-1 ≤ (Y \ L).card := by
    obtain ⟨iw,n⟩ := mem_sdiff.mp (t hi)
    have := (deg _ (wx iw)).1
    have b : (L ∩ nb R Y i).card < 2 := lt_of_not_ge (fun h => n (mem_filter.mpr ⟨iw,h⟩))
    have r := card_sdiff (s := L) (t := nb R Y i)
    have sb : nb R Y i \ L ⊆ Y \ L := by intro j h; simp at h ⊢; tauto
    have := card_le_card sb
    exact ⟨(eq_of_subset_of_card_le sb (by omega)).symm,by omega⟩
  have ne := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨i,h⟩ := ne
  have := (complete i h).2
  obtain ⟨a,b,G,p,g⟩ := fullPath (show T.Nonempty from ⟨i,h⟩) (Y := Y \ L) (R := R) (by omega) (by
    intro j hj z hz
    rw [(complete _ hj).1] at hz
    exact (mem_nb.mp (mem_sdiff.mp hz).1).2)
  exact usePath _ _ a b (t.trans sdiff_subset) (g.trans sdiff_subset) p l
    (.inr (disjoint_left.mpr fun _ h j => (mem_sdiff.mp (g j)).2 h))

end

/-! ## Combining the cases -/

section

variable {V : Type} [DecidableEq V] {R S : V → V → Prop}
  {P Q X Y A B T F G H U W : Finset V} {x y z a b v u w p q r : V} {m k h n d : ℕ}

lemma unbalanced (c : Pair R S) (hm : 4 ≤ m) (hk : k+m=h+1) (hh : 2*m ≤ h)
    (even : h%2 = 0) (cf : F.card = 2*h+1) (vf : v ∈ F) (big : h+1 ≤ (nb R F v).card)
    (nr : ¬ Copy R F m k) (ns : ¬ Copy S F m k) : False := by
  obtain ⟨A,a,ca⟩ := exists_subset_card_eq big
  have af := a.trans nb_sub
  have va (j) (hj : j ∈ A) := (mem_nb.mp (a hj)).2
  have av : v ∉ A := fun h => c.irr _ (va _ h)
  let B := F \ insert v A
  have bf : B ⊆ F := sdiff_subset
  have bv : v ∉ B := by simp [B]
  have cb : B.card + (insert v A).card = F.card :=
    card_sdiff_add_card_eq_card (insert_subset vf af)
  rw [card_insert_of_notMem av] at cb
  have ab : Disjoint A B := by
    apply disjoint_left.mpr
    intro i hi; simp [B,hi]
  have no (U) (u : U ⊆ B) (sz : U.card+1 = m) (co : Covers R (insert v U) A) : False := by
    obtain ⟨G,g,t⟩ := co
    have vn : v ∉ U := fun h => bv (u h)
    have dis := disjoint_insert_left.mpr
      (show v ∉ G ∧ Disjoint U G from ⟨fun h => av (g h),ab.symm.mono u g⟩)
    have len : (insert v U).card = m := by rw [card_insert_of_notMem vn]; omega
    apply nr
    apply copyTour c t dis (insert_subset vf (u.trans bf)) (g.trans af) len (by omega)
      (mem_union_left _ (mem_insert_self ..))
    have := t.size
    have := card_sdiff_add_card_eq_card g
    apply le_trans (show k ≤ (A \ G).card by omega)
    apply card_le_card
    intro j hj
    obtain ⟨jA,n⟩ := mem_sdiff.mp hj
    have jv : j ≠ v := by rintro rfl; contradiction
    have ju : j ∉ U := fun h => disjoint_left.mp ab jA (u h)
    simp [af jA,va j jA,jv,ju,n]
  obtain ⟨U,u,cu,G,g,t⟩ := crossCycle (m := m) (d := h/2+1) c hm
    (by omega) (by omega) (by omega) ab bv va no
  let X := U ∪ G
  let Y := F \ insert v X
  have dis := ab.symm.mono u g
  have cx : X.card = 2*m := by unfold X; rw [card_union_of_disjoint dis,← t.size]; omega
  have xs : X ⊆ F := union_subset (u.trans bf) (g.trans af)
  have ys : Y ⊆ F := sdiff_subset
  have vx : v ∉ X := by simp [X]; exact ⟨fun h => bv (u h),fun h => av (g h)⟩
  have vy : v ∉ Y := by simp [Y]
  have xy : Disjoint X Y := by
    apply disjoint_left.mpr
    intro i hi; simp [Y,hi]
  have cy : Y.card + (insert v X).card = F.card :=
    card_sdiff_add_card_eq_card (insert_subset vf xs)
  rw [card_insert_of_notMem vx] at cy
  have count : G ⊆ nb R X v := fun j h =>
    mem_nb.mpr ⟨mem_union_right _ h,va j (g h)⟩
  have dv : A \ G ⊆ nb R Y v := by
    intro i hi
    obtain ⟨ia,n⟩ := mem_sdiff.mp hi
    have iv : i ≠ v := by rintro rfl; contradiction
    have iu : i ∉ U := fun h => disjoint_left.mp ab ia (u h)
    simp [X,Y,af ia,va i ia,iv,iu,n]
  have := t.size
  have := card_sdiff_add_card_eq_card g
  apply nr
  apply afterBlue (d := k-1) c hm (by omega) (by omega) vf vx xs cx ys (by omega) vy xy
    ((show m ≤ G.card by omega).trans (card_le_card count))
    ((show k-1+1 ≤ (A \ G).card by omega).trans (card_le_card dv))
  intro i hi
  have off : F \ X = insert v Y := by ext; simp [Y]; grind
  have b : (nb S (F \ X) i).card < k :=
    lt_of_not_ge fun j => ns (copyTour c.flip t dis (u.trans bf) (g.trans af) cu
      (by omega) hi j)
  have s := degree_sum c (show i ∉ F \ X by simp [hi])
  rw [off,nb_cons _ vy,card_insert_of_notMem vy] at s
  rw [off] at b
  constructor
  · split_ifs at s <;> omega
  intro n
  rw [ite_eq_right (fun h => n (c.sym h))] at s
  omega

lemma balanced_side (c : Pair R S) (hm : 4 ≤ m) (hk : k+m=h+1) (hh : 2*m ≤ h)
    (vF : v ∈ F) (av : v ∉ A) (bv : v ∉ B) (d : Disjoint A B)
    (eq : insert v (A ∪ B) = F) (ra : ∀ a ∈ A, R v a) (rb : ∀ b ∈ B, S v b)
    (ca : A.card = h) (cb : B.card = h) (dr : ∀ z ∈ F, (nb R F z).card = h)
    (big : h*h ≤ 2*inc R B B) : Copy R F m k :=
  Side.dense ⟨c,hm,hk,hh,vF,av,bv,d,eq,ra,rb,ca,cb,dr⟩ big

theorem upper (c : Pair R S) (hm : 4 ≤ m) (hk : k+m=h+1) (hh : 2*m ≤ h) (even : h%2 = 0)
    (cf : F.card = 2*h+1) : Copy R F m k ∨ Copy S F m k := by
  by_contra! no
  have bal : ∀ z ∈ F, (nb R F z).card = h ∧ (nb S F z).card = h := by
    intro z hz
    have r : ¬ h+1 ≤ (nb R F z).card := fun g =>
      unbalanced c hm hk hh even cf hz g no.1 no.2
    have s : ¬ h+1 ≤ (nb S F z).card := fun g =>
      unbalanced c.flip hm hk hh even cf hz g no.2 no.1
    have d := degree_sum c (notMem_erase z F)
    rw [nb_drop c,nb_drop c.flip] at d
    have := card_erase_add_one hz
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < F.card by omega)
  let A := nb R F v
  let B := nb S F v
  have va : v ∉ A := by simp [A,c.irr]
  have vb : v ∉ B := by simp [B,c.irr']
  have d : Disjoint A B := by
    refine disjoint_left.mpr fun y hy gy => ?_
    have ne : v ≠ y := by rintro rfl; contradiction
    exact (c.comp ne).mp (mem_nb.mp hy).2 (mem_nb.mp gy).2
  have eq : insert v (A ∪ B) = F := by
    ext z
    by_cases ne : v = z
    · subst z; simp [hv]
    · simp [A,B,c.comp ne,Ne.symm ne]; tauto
  have ra : ∀ a ∈ A, R v a := fun _ g => (mem_nb.mp g).2
  have rb : ∀ b ∈ B, S v b := fun _ g => (mem_nb.mp g).2
  have ca : A.card = h := (bal v hv).1
  have cb : B.card = h := (bal v hv).2
  have dr := fun z g => (bal z g).1
  have ds := fun z g => (bal z g).2
  have es : inc R B B + inc S A A = h*h := by
    rw [inc_self c d eq rb ca dr,inc_self c.flip d.symm (by rw [union_comm]; exact eq) ra cb ds,
      inc_flip c A B,inc,inc,← sum_add_distrib]
    calc
      _ = ∑ _x ∈ B, A.card := sum_congr rfl fun x hx => degree_sum c.flip (disjoint_right.mp d hx)
      _ = h*h := by simp [ca,cb]
  by_cases hi : h*h ≤ 2*inc R B B
  · exact no.1 (balanced_side c hm hk hh hv va vb d eq ra rb ca cb dr hi)
  · exact no.2 (balanced_side c.flip hm hk hh hv vb va d.symm
      (by rw [union_comm]; exact eq) rb ra cb ca ds (by omega))

/-- The Ramsey property for the cycle of length 2m with k leaves at one vertex. -/
def Forces (m k n : ℕ) : Prop :=
  ∀ R S : Fin n → Fin n → Prop, Pair R S → Copy R univ m k ∨ Copy S univ m k

/-- Shah's Question 6.1. The least order of a complete graph whose every
red/blue colouring contains a monochromatic copy is 2k + 2m - 1. -/
theorem shah (m k : ℕ) (hm : 4 ≤ m) (hk : m ≤ k) (odd : Odd (k+m)) :
    IsLeast {n : ℕ | Forces m k n} (2*k+2*m-1) := by
  obtain ⟨a,ha⟩ := odd
  constructor
  · intro R S c
    exact upper (h := k+m-1) c hm (by omega) (by omega) (by omega) (by simp; omega)
  · intro n hn
    by_contra! h
    obtain ⟨R,S,c,r,s⟩ := lower (m := m) (k := k) (n := n) (h := k+m-1)
      (by omega) (by omega) (by omega)
    exact ((show Forces m k n from hn) R S c).elim r s

end

end
end PendantCycle
