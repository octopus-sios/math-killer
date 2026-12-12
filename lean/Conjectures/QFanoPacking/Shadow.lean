import Conjectures.QFanoPacking.Flat

/-! For each node L count the outer blocks whose trace projects to L.
A marked lift is a focal point in a spread member that is an actual inner block.
It forces two blocks over each incident node. A clean affine shadow has at least
two doubled points; each is unmarked and can be doubled at most eight times.
Thus exceptional blocks plus unmarked fibers number at least eight. -/

noncomputable section
open Finset Submodule
open scoped Classical
namespace QFanoPacking
attribute [local instance] Fintype.ofFinite
set_option linter.unusedSectionVars false
variable {E : Type*} [AddCommGroup E] [Module 𝔽 E] [Finite E]

/-- Traces in F of blocks outside F. -/
def tr (F B : Space E) := B ⊓ F
def dir (R F B : Space E) := R ⊔ tr F B
def shadow (R F : Space E) (K : Finset (Space E)) (a : E) :=
  (through K a).image (dir R F)

namespace Flat
variable {H F R B C P L : Space E} {K : Finset (Space E)} {b : Form E} {a x y r : E}
variable (g : Flat H K F R b)
include g
lemma trace (i : B ∈ K) (n : ¬B ≤ F) : d (tr F B) = 2 := by
  have t := cut (g.sub i) g.subF (by rw [g.six,g.fiveF]) n
  rw [g.dim i] at t; unfold tr; omega
lemma outside (u : a ∈ fiber F H) : #(shadow R F K a) ≤ 5 :=
  card_image_le.trans (g.five (mp.mpr ⟨fun z => (mf.mp u).2 (by simp [z]),(mf.mp u).1⟩)).le
lemma own (i : B ∈ K) (v : a ∈ B) (n : a ∉ F) : B = tr F B ⊔ pt a := by
  symm
  exact de (sup_le inf_le_left (ptl v)) (by
    rw [plus (show a ∉ tr F B from fun m => n m.2),g.dim i,g.trace i (fun l => n (l v))])
lemma same (i : B ∈ K) (j : C ∈ K) (u : a ∉ F) (v : a ∈ B) (w : y ∉ F)
    (l : y ∈ C) (k : a+y ∈ R) (nd : node b R F L) (s : tr F B ≤ L) (t : tr F C ≤ L) :
    B = C := by
  have ty : y ∈ L ⊔ pt a := by
    have := (L ⊔ pt a).add_mem ((le_sup_left : L ≤ L ⊔ pt a) (nd.1 k))
      ((le_sup_right : pt a ≤ L ⊔ pt a) (self a))
    simpa [add_comm a y,add_assoc,addself] using this
  have m : d (L ⊔ pt a) ≤ 4 := by
    have := plus_le L a; rw [nd.2.2.1,g.rd] at this; omega
  apply g.toPacking.equal_under i j _ _ m
  · rw [g.own i v u]; exact sup_le_sup s le_rfl
  · rw [g.own j l w]; exact sup_le (t.trans le_sup_left) (ptl ty)

lemma through_focal (p : x ∈ foc H K) (t : B ∈ innerTI K F b)
    (v : x ∈ B) (u : x ∉ R) (i : C ∈ K) (j : x ∈ C) (n : ¬C ≤ F) :
    node b R F (dir R F C) ∧ dir R F C ≠ B := by
  have a := g.in_nd t
  have bi := (mi.mp (mem_filter.mp t).1).1
  have m := (mp.mp (g.incl p)).2
  have q : x ∈ tr F C := ⟨j,m⟩
  have z : ¬ tr F C ≤ B := by
    intro w
    have eq := g.toPacking.eq i bi inf_le_left w (g.trace i n).ge
    exact n (eq.symm ▸ a.2.1)
  have no : ¬R ≤ tr F C := by
    intro w
    apply z
    have e := de (sup_le w (ptl q)) (by rw [plus u,g.rd,g.trace i n])
    rw [← e]; exact sup_le a.1 (ptl v)
  have d2 := g.trace i n
  have d3 := lift_dim g.rd no
  have h : tr F C ≤ F := inf_le_right
  have f : Alt b (tr F C) := fun _ h' => g.alt (h h')
  have ti : TI b (tr F C) := by
    obtain ⟨G,y⟩ := (mem_filter.mp p).2
    have foot : x ∈ orth b (tr F C) (tr F C) :=
      mo.mpr ⟨q,fun _ r => (g.flat y r.2).mpr (((y.iff g.toSection i).mpr j) r.1)⟩
    have r := low (mp.mpr ⟨y.2.2.1,foot⟩)
    obtain ⟨W,l,w,j',_,r'⟩ := f.lagrange bot_le (by intro x hx; simp at hx; simp [hx])
    rwa [de w (by omega)] at j'
  have k : TI b (dir R F C) := by
    have w : dir R F C ≤ F := sup_le g.toQuad.sub h
    intro y l z j
    have r : dir R F C ≤ (b y).ker := by
      apply sup_le
      · intro a ha
        exact LinearMap.mem_ker.mpr ((g.alt.sym (w l) (g.toQuad.sub ha)).trans
          (g.toQuad.vanish ha _ (w l)))
      intro a ha
      have m : dir R F C ≤ (b a).ker := sup_le (fun _ hx => LinearMap.mem_ker.mpr
        ((g.alt.sym (h ha) (g.toQuad.sub hx)).trans (g.toQuad.vanish hx _ (h ha))))
        (fun _ hx => ti ha hx)
      exact LinearMap.mem_ker.mpr ((g.alt.sym (w l) (h ha)).trans (m l))
    exact r j
  exact ⟨g.toQuad.of_ti k (sup_le g.toQuad.sub h) (by unfold dir; rw [g.rd,d3,d2]),
    fun e => z (le_sup_right.trans e.le)⟩

end Flat

def outer (K : Finset (Space E)) (F : Space E) := K.filter (fun B => ¬ B ≤ F)
def lifts (K : Finset (Space E)) (R F L : Space E) :=
  (outer K F).filter (fun B => dir R F B = L)

variable {H F R B C P Q L A : Space E} {K S D : Finset (Space E)} {b : Form E} {a x y r : E}
@[simp] lemma om : B ∈ outer K F ↔ B ∈ K ∧ ¬ B ≤ F := mem_filter
@[simp] lemma lm : B ∈ lifts K R F L ↔ B ∈ outer K F ∧ dir R F B = L := mem_filter
lemma lt_tr (i : B ∈ lifts K R F L) : tr F B ≤ L :=
  le_sup_right.trans (lm.mp i).2.le
lemma neq0 (h : x ∈ fiber R P) : x ≠ 0 := fun e => (mf.mp h).2 (by simp [e])
lemma in_pts (h : x ∈ fiber R P) : x ∈ pts P := mp.mpr ⟨neq0 h,(mf.mp h).1⟩
lemma cnt_tot {α : Type*} (T : Finset α) (P : α → Prop) : cnt T P ≤ #T := card_filter_le _ _
lemma cnt_add {α : Type*} (T : Finset α) (P Q : α → Prop) :
    cnt T (fun x => P x ∧ Q x) + cnt T (fun x => P x ∧ ¬Q x) = cnt T P := by
  have w := spl (T.filter P) Q
  unfold cnt at *
  rw [filter_filter,filter_filter] at w
  convert w using 2 <;> congr 1 <;> ext <;> simp
lemma hit {α : Type*} {T : Finset α} {P : α → Prop} (h : ∀ x ∈ T, P x) :
    cnt T P = #T := congrArg card (filter_true_of_mem h)
lemma miss {α : Type*} {T : Finset α} {P : α → Prop} (h : ∀ x ∈ T, ¬ P x) :
    cnt T P = 0 := Nat.eq_zero_of_not_pos fun e => by
  obtain ⟨x,i,j⟩ := cpos.mp e
  exact h _ i j
lemma plus_cnt {α : Type*} (T : Finset α) (P Q : α → Prop) :
    cnt T P + cnt T Q = cnt T (fun i => P i ∨ Q i) + cnt T (fun i => P i ∧ Q i) := by
  simp only [cnt, card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : P i <;> by_cases b : Q i <;> simp [a,b]
lemma p2 (p : P ∈ points R F) (e : d R = 1) : #(fiber R P) = 2 := by rw [fiber_ct p,e]; decide
lemma as_pair {α : Type*} {T : Finset α} (e : #T = 2) :
    ∃ x y, x ≠ y ∧ T = {x,y} := by
  obtain ⟨x,m,y,n,h⟩ := one_lt_card.mp (show 1 < #T by omega)
  exact ⟨x,y,h,(eq_of_subset_of_card_le (show ({x,y} : Finset α) ⊆ T by
    rw [insert_subset_iff,singleton_subset_iff]; exact ⟨m,n⟩) (by simp [e,h])).symm⟩
lemma cnt_pair {α : Type*} {x y : α} (n : x ≠ y) (P : α → Prop) :
    cnt {x,y} P = (if P x then 1 else 0) + (if P y then 1 else 0) := by
  rw [← ind,sum_insert (by simpa using n),sum_singleton]

namespace Flat
variable (g : Flat H K F R b)
include g
lemma oc : #(outer K F) = 40 := by
  have t := spl K (· ≤ F)
  change #(inside K F) + _ = _ at t
  rw [cnt_filter K (fun B => ¬B ≤ F),g.inner,g.toSection.blocks] at t
  change #(K.filter (fun B => ¬ B ≤ F)) = 40; omega

lemma lift_avoids (l : node b R F L) (i : B ∈ lifts K R F L) : ¬R ≤ tr F B := by
  obtain ⟨h,n⟩ := om.mp (lm.mp i).1
  intro r
  have e := (lm.mp i).2
  rw [dir,sup_eq_right.mpr r] at e
  have z := g.trace h n
  rw [e,l.2.2.1,g.rd] at z; omega

lemma lift_meets (l : node b R F L) (i : B ∈ lifts K R F L) (p : P ∈ points R L) :
    cnt (fiber R P) (· ∈ B) = 1 := by
  obtain ⟨h,n⟩ := om.mp (lm.mp i).1
  have u := (mq.mp p).2.2
  have w := u.trans l.2.1
  have m : d (P ⊓ tr F B) = 1 := by
    have e := di u (lt_tr i)
    rw [l.2.2.1,(mq.mp p).2.1,g.rd,g.trace h n] at e
    have z := strict (inf_le_left : P ⊓ tr F B ≤ P) (fun v =>
      g.lift_avoids l i ((mq.mp p).1.trans (inf_eq_left.mp v)))
    rw [(mq.mp p).2.1,g.rd] at z; omega
  have non : ∀ x ∈ pts (P ⊓ tr F B), x ∉ R := by
    intro x j r
    have a := mp.mp j
    exact g.lift_avoids l i ((point_in g.rd (mp.mpr ⟨a.1,r⟩)).symm ▸ ptl a.2.2)
  have eq : cnt (fiber R P) (· ∈ B) = #(pts (P ⊓ tr F B)) := by
    rw [cnt]; congr 1; ext x
    exact ⟨fun h => mp.mpr ⟨neq0 (mem_filter.mp h).1,(mf.mp (mem_filter.mp h).1).1,
      (mem_filter.mp h).2,w (mf.mp (mem_filter.mp h).1).1⟩,
      fun h => mem_filter.mpr ⟨mf.mpr ⟨(mp.mp h).2.1,non x h⟩,(mp.mp h).2.2.1⟩⟩
  rw [eq,cp,m]; decide

lemma cap (l : node b R F L) (p : P ∈ points R L) (v : x ∈ fiber R P) :
    cnt (lifts K R F L) (x ∈ ·) ≤ 2 := by
  obtain ⟨Q,q,n⟩ := exists_mem_ne (show 1 < #(points R L) by rw [l.three]; decide) P
  let T := through (lifts K R F L) x
  have a : ∀ y ∈ fiber R Q, cnt T (y ∈ ·) ≤ 1 := by
    intro y h
    have ne : y ≠ x := by
      rintro rfl
      exact n ((project q h).symm.trans (project p v))
    apply cle.mpr
    intro B i u C j w
    exact g.toPacking.same (om.mp (lm.mp (mt.mp i).1).1).1 (om.mp (lm.mp (mt.mp j).1).1).1
      (mp.mpr ⟨neq0 h,u,w⟩) (mp.mpr ⟨neq0 v,(mt.mp i).2,(mt.mp j).2⟩) ne
  have z := sl a
  have t : ∀ B ∈ T, cnt (fiber R Q) (· ∈ B) = 1 :=
    fun _ i => g.lift_meets l (mt.mp i).1 q
  rw [flip (fiber R Q) T (fun y B => y ∈ B),se t,sum_const,smul_eq_mul,p2 q g.rd,mul_one] at z
  exact z

lemma capacity (l : node b R F L) : #(lifts K R F L) ≤ 4 := by
  obtain ⟨P,p⟩ := card_pos.mp (show 0 < #(points R L) by rw [l.three]; decide)
  have v := sl (s:=fiber R P) (f:=fun x => cnt (lifts K R F L) (x ∈ ·))
    (fun _ h => g.cap l p h)
  have r : ∀ B ∈ lifts K R F L, cnt (fiber R P) (· ∈ B) = 1 :=
    fun _ i => g.lift_meets l i p
  rw [flip (fiber R P) _ (fun x B => x ∈ B),se r,sum_const,smul_eq_mul,p2 p g.rd,mul_one] at v
  exact v

omit g in
lemma mark_line (v : x ∈ fiber R P) (p : P ∈ points R L) (u : L ≤ F)
    (r : x ∈ C) : P ≤ dir R F C := by
  rw [← project p v]; exact sup_le_sup le_rfl (ptl ⟨r,u ((mq.mp p).2.2 (mf.mp v).1)⟩)

def Mark (H F R : Space E) (K : Finset (Space E)) (b : Form E)
    (S : Finset (Space E)) (P : Space E) (x : E) :=
  x ∈ fiber R P ∧ x ∈ foc H K ∧ ∃ B ∈ S, B ∈ innerTI K F b ∧ P ≤ B

variable (q : Grid b R F S D)
include q
lemma forced (l : L ∈ D) (p : P ∈ points R L) (m : Mark H F R K b S P x) :
    cnt (lifts K R F L) (x ∈ ·) = 2 := by
  obtain ⟨v,f,B,t,i,u⟩ := m
  have s := q.nd l
  have j := s.left p
  have e := q.erase_deg l p
  obtain ⟨A,a,h⟩ := cpos.mp (show 0 < cnt (D.erase L) (P ≤ ·) by omega)
  have z := q.nd (mem_erase.mp a).2
  have r : cnt (outer K F) (x ∈ ·) = 4 := by
    have eq := cnt_add K (x ∈ ·) (· ≤ F)
    have w := g.five (mem_filter.mp f).1
    have y := g.one f (mf.mp v).2
    have b' : cnt K (fun C => x ∈ C ∧ C ≤ F) = cnt (inside K F) (x ∈ ·) := by
      unfold cnt inside; congr 1; ext; simp; tauto
    have c' : cnt K (fun C => x ∈ C ∧ ¬ C ≤ F) = cnt (outer K F) (x ∈ ·) := by
      unfold cnt outer; congr 1; ext; simp; tauto
    rw [b',c',y,show cnt K (x ∈ ·) = 5 from w] at eq; omega
  have all : ∀ C ∈ through (outer K F) x,
      C ∈ through (lifts K R F L) x ∪ through (lifts K R F A) x := by
    intro C c
    obtain ⟨k,d'⟩ := mt.mp c
    have h' := (om.mp k)
    obtain ⟨o,n⟩ := g.through_focal f i (u (mf.mp v).1) (mf.mp v).2 h'.1 d' h'.2
    have b' := mark_line v p s.2.1 d'
    have m : dir R F C ∈ D := (q.rest _).mpr ⟨o,fun w => n
      (cle.mp (q.sp.2 _ j).le _ w b' B t u)⟩
    by_cases w : dir R F C = L
    · exact mem_union_left _ (mt.mpr ⟨lm.mpr ⟨k,w⟩,d'⟩)
    · exact mem_union_right _ (mt.mpr ⟨lm.mpr
        ⟨k,cle.mp e.le _ (mem_erase.mpr ⟨w,m⟩) b' A a h⟩,d'⟩)
  have w := (card_le_card all).trans (card_union_le _ _)
  change cnt (outer K F) (x ∈ ·) ≤ cnt (lifts K R F L) (x ∈ ·) + cnt (lifts K R F A) (x ∈ ·) at w
  have := g.cap z (z.transfer j h) v
  have := g.cap s p v
  omega

lemma full (l : L ∈ D) (p : P ∈ points R L)
    (m : ∀ x ∈ fiber R P, Mark H F R K b S P x) :
    #(lifts K R F L) = 4 := by
  have t := flip (fiber R P) (lifts K R F L) (fun x B => x ∈ B)
  have a : ∀ x ∈ fiber R P, cnt (lifts K R F L) (x ∈ ·) = 2 :=
    fun x v => g.forced q l p (m _ v)
  have u : ∀ B ∈ lifts K R F L, cnt (fiber R P) (· ∈ B) = 1 :=
    fun B i => g.lift_meets (q.nd l) i p
  rw [se a,se u,p2 p g.rd] at t; omega

lemma almost (l : L ∈ D) (p : P ∈ points R L) (m : Mark H F R K b S P x)
    (o : Q ∈ points R L) (n : Mark H F R K b S Q y) (r : P ≠ Q) :
    3 ≤ #(lifts K R F L) := by
  have z := plus_cnt (lifts K R F L) (x ∈ ·) (y ∈ ·)
  rw [g.forced q l p m,g.forced q l o n] at z
  have h : cnt (lifts K R F L) (fun B => x ∈ B ∧ y ∈ B) ≤ 1 := by
    apply cle.mpr
    intro B i u C j v
    exact g.toPacking.same (om.mp (lm.mp i).1).1 (om.mp (lm.mp j).1).1
      (mp.mpr ⟨neq0 m.1,u.1,v.1⟩) (mp.mpr ⟨neq0 n.1,u.2,v.2⟩)
      (by rintro rfl; exact r ((project p m.1).symm.trans (project o n.1)))
  have := cnt_tot (lifts K R F L) (fun B => x ∈ B ∨ y ∈ B)
  omega

end Flat

lemma cover_bound {α β : Type*} (X : Finset α) (Y : Finset β) (P : α → β → Prop) (n : ℕ)
    (h : ∀ i ∈ X, ∃ j ∈ Y, P i j) (e : ∀ j ∈ Y, cnt X (fun i => P i j) ≤ n) :
    #X ≤ #Y*n := by
  have v := sl (f:=fun _ => 1) (g:=fun i => cnt Y (P i)) (s:=X) (fun i j => cpos.mpr (h i j))
  rw [sum_const,smul_eq_mul,mul_one,flip] at v
  exact v.trans (by simpa using sl e)

lemma cnt_sub {α : Type*} {X Y : Finset α} (h : X ⊆ Y) (P : α → Prop) :
    cnt X P ≤ cnt Y P := card_le_card (filter_subset_filter _ h)

namespace Flat
def marked (H F R : Space E) (K : Finset (Space E)) (b : Form E)
    (S : Finset (Space E)) (P : Space E) := ∃ x, Mark H F R K b S P x
def holes (H F R : Space E) (K : Finset (Space E)) (b : Form E)
    (S : Finset (Space E)) :=
  (points R F).filter (fun P => ¬marked H F R K b S P)

variable (g : Flat H K F R b) (q : Grid b R F S D)
include g

lemma common (u : a ∈ fiber F H) (i : B ∈ K) (j : C ∈ K)
    (v : a ∈ B) (w : a ∈ C) (t : x ∈ fiber R P) (p : P ≤ F)
    (l : x ∈ B) (m : x ∈ C) : B = C :=
  g.toPacking.same i j (mp.mpr ⟨neq0 u,v,w⟩) (mp.mpr ⟨neq0 t,l,m⟩)
    (by rintro rfl; exact (mf.mp u).2 (p (mf.mp t).1))

lemma collide (i : B ∈ lifts K R F L) (j : C ∈ lifts K R F A)
    (n : L ≠ A) (u : a ∈ fiber F H) (v : a ∈ B) (w : a ∈ C)
    (h : P ∈ points R L) (k : P ∈ points R A)
    (l : node b R F L) (m : node b R F A) (f : x ∈ foc H K) (t : x ∈ fiber R P) : False := by
  have pf := (mq.mp (l.left h)).2.2
  have bi := om.mp (lm.mp i).1
  have ci := om.mp (lm.mp j).1
  have ne : B ≠ C := by
    rintro rfl; exact n ((lm.mp i).2.symm.trans (lm.mp j).2)
  obtain ⟨y,r,d'⟩ := cpos.mp (show 0 < cnt (fiber R P) (· ∈ B) by rw [g.lift_meets l i h]; decide)
  obtain ⟨z,s,e⟩ := cpos.mp (show 0 < cnt (fiber R P) (· ∈ C) by rw [g.lift_meets m j k]; decide)
  have yz : y ≠ z := by rintro rfl; exact ne (g.common u bi.1 ci.1 v w r pf d' e)
  have eq : fiber R P = {y,z} := (eq_of_subset_of_card_le
    (show ({y,z} : Finset E) ⊆ fiber R P by
      rw [insert_subset_iff,singleton_subset_iff]; exact ⟨r,s⟩)
    (by rw [p2 (l.left h) g.rd]; simp [yz])).symm
  obtain ⟨G,f'⟩ := (mem_filter.mp f).2
  have aG : a ∈ G := by
    rw [eq] at t
    rcases mem_insert.mp t with rfl|t
    · exact (f'.iff g.toSection bi.1).mpr d' v
    · obtain rfl := mem_singleton.mp t
      exact (f'.iff g.toSection ci.1).mpr e w
  have uL : L ≤ G := fun _ o => (g.flat f' (l.2.1 o)).mp
    (l.2.2.2 ((mq.mp h).2.2 (mf.mp t).1) o)
  have uA : A ≤ G := fun _ o => (g.flat f' (m.2.1 o)).mp
    (m.2.2.2 ((mq.mp k).2.2 (mf.mp t).1) o)
  have bG : B ≤ G := by rw [g.own bi.1 v (mf.mp u).2]; exact sup_le ((lt_tr i).trans uL) (ptl aG)
  have cG : C ≤ G := by rw [g.own ci.1 w (mf.mp u).2]; exact sup_le ((lt_tr j).trans uA) (ptl aG)
  exact ne (g.common u bi.1 ci.1 v w t pf ((f'.iff g.toSection bi.1).mp bG)
    ((f'.iff g.toSection ci.1).mp cG))

lemma overlap (n : L ≠ A) (h : P ∈ points R L) (k : P ∈ points R A)
    (l : node b R F L) (m : node b R F A) :
    cnt (fiber F H) (fun a => L ∈ shadow R F K a ∧ A ∈ shadow R F K a) ≤ 8 := by
  let X := (fiber F H).filter (fun a => L ∈ shadow R F K a ∧ A ∈ shadow R F K a)
  have hit' : ∀ a ∈ X, ∃ B ∈ lifts K R F L, a ∈ B := by
    intro a u
    obtain ⟨v,t,_⟩ := mem_filter.mp u
    obtain ⟨B,i,j⟩ := mem_image.mp t
    obtain ⟨b',w⟩ := mt.mp i
    exact ⟨B,lm.mpr ⟨om.mpr ⟨b',fun e => (mf.mp v).2 (e w)⟩,j⟩,w⟩
  have aux : ∀ B ∈ lifts K R F L, cnt X (· ∈ B) ≤ 2 := by
    intro B i
    obtain ⟨y,r,d'⟩ := cpos.mp (show 0 < cnt (fiber R P) (· ∈ B) by rw [g.lift_meets l i h]; decide)
    obtain ⟨z,s,e⟩ := exists_mem_ne (show 1 < #(fiber R P) by rw [p2 h g.rd]; decide) y
    have eq : fiber R P = {z,y} := (eq_of_subset_of_card_le
      (show ({z,y} : Finset E) ⊆ fiber R P by
        rw [insert_subset_iff,singleton_subset_iff]; exact ⟨s,r⟩)
      (by rw [p2 h g.rd]; simp [e])).symm
    let T := through (lifts K R F A) z
    let Y := X.filter (· ∈ B)
    have w : ∀ a ∈ Y, ∃ C ∈ T, a ∈ C := by
      intro a t
      obtain ⟨u,v⟩ := mem_filter.mp t
      obtain ⟨p,_,j⟩ := mem_filter.mp u
      obtain ⟨C,c,q⟩ := mem_image.mp j
      obtain ⟨ci,o⟩ := mt.mp c
      have l' : C ∈ lifts K R F A := lm.mpr ⟨om.mpr ⟨ci,fun f => (mf.mp p).2 (f o)⟩,q⟩
      obtain ⟨x,xp,xc⟩ := cpos.mp (show 0 < cnt (fiber R P) (· ∈ C) by
        rw [g.lift_meets m l' k]; decide)
      rw [eq] at xp
      rcases mem_insert.mp xp with rfl|xy
      · exact ⟨C,mt.mpr ⟨l',xc⟩,o⟩
      obtain rfl := mem_singleton.mp xy
      have := g.common p (om.mp (lm.mp i).1).1 ci v o r (mq.mp (l.left h)).2.2 d' xc
      subst C
      exact False.elim (n ((lm.mp i).2.symm.trans q))
    have cap' : #T ≤ 2 := g.cap m k s
    have bnd : ∀ C ∈ T, cnt Y (· ∈ C) ≤ 1 := by
      intro C c
      have j := (mt.mp c).1
      have ne : B ≠ C := by rintro rfl; exact n ((lm.mp i).2.symm.trans (lm.mp j).2)
      have v : ∀ a ∈ Y, a ∈ C → a ∈ pts (B ⊓ C) := fun _ u p => mp.mpr
        ⟨neq0 (mem_filter.mp (mem_filter.mp u).1).1,(mem_filter.mp u).2,p⟩
      exact cle.mpr fun _ u p _ t w => unique_pt (g.meet (om.mp (lm.mp i).1).1
        (om.mp (lm.mp j).1).1 ne) (v _ u p) (v _ t w)
    have e' := cover_bound Y T (fun x C => x ∈ C) 1 w bnd
    change #Y ≤ 2; omega
  have v := cover_bound X (lifts K R F L) (fun a B => a ∈ B) 2 hit' aux
  have := g.capacity l
  rw [cnt_filter]
  change #X ≤ 8; omega

include q
lemma shadow_bound :
    8 ≤ cnt (outer K F) (fun B => dir R F B ∉ D) + #(holes H F R K b S) := by
  let X := (fiber F H).filter (fun a => shadow R F K a ⊆ D)
  let Y := holes H F R K b S
  let Z := (outer K F).filter (fun B => dir R F B ∉ D)
  have size : 32 ≤ #X + #Z * 4 := by
    let T := fiber F H \ X
    have h : ∀ a ∈ T, ∃ B ∈ Z, a ∈ B := by
      intro a t
      obtain ⟨u,n⟩ := mem_sdiff.mp t
      have v : ¬shadow R F K a ⊆ D := fun j => n (mem_filter.mpr ⟨u,j⟩)
      obtain ⟨L,l,m⟩ := not_subset.mp v
      obtain ⟨B,i,rfl⟩ := mem_image.mp l
      obtain ⟨j,r⟩ := mt.mp i
      exact ⟨B,mem_filter.mpr ⟨om.mpr ⟨j,fun e => (mf.mp u).2 (e r)⟩,m⟩,r⟩
    have v : ∀ B ∈ Z, cnt T (· ∈ B) ≤ 4 := by
      intro B i
      obtain ⟨j,n⟩ := om.mp (mem_filter.mp i).1
      refine (cnt_sub (show T ⊆ fiber F H from sdiff_subset) _).trans ?_
      have e : cnt (fiber F H) (· ∈ B) = #(fiber (tr F B) B) := by
        unfold cnt; congr 1; ext a; simp only [tr,mem_filter,mf,Submodule.mem_inf]; have u : a ∈ B → a ∈ H := fun h => g.sub j h; tauto
      rw [e,cf (show tr F B ≤ B from inf_le_left),g.dim j,g.trace j n]; decide
    have w := cover_bound T Z (fun a B => a ∈ B) _ h v
    have eq : #T = 32 - #X := by
      rw [card_sdiff_of_subset (show X ⊆ fiber F H from filter_subset _ _),
        cf g.subF,g.six,g.fiveF]; rfl
    omega
  have sm : ∀ a ∈ X, 2 ≤ cnt Y (fun P => P ∈ doubled R F (shadow R F K a)) := by
    intro a t
    obtain ⟨u,s⟩ := mem_filter.mp t
    have i : # (shadow R F K a) = 5 := by
      rw [shadow,card_image_iff.mpr _,g.five (in_pts u)]
      intro B j C k e
      have bi := mt.mp j
      have ci := mt.mp k
      have l : dir R F B ∈ D := s (mem_image.mpr ⟨B,j,rfl⟩)
      exact g.same bi.1 ci.1 (mf.mp u).2 bi.2 (mf.mp u).2 ci.2
        (by rw [addself]; exact R.zero_mem) (q.nd l) le_sup_right (le_sup_right.trans e.ge)
    rw [cnt_filter]
    refine (q.doubles s i).trans (card_le_card ?_)
    intro P p
    obtain ⟨r,k⟩ := mem_filter.mp p
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨r,?_⟩,p⟩
    rintro ⟨x,h,f,_⟩
    obtain ⟨A,j,v,L,l,w,n⟩ := ctwo.mp k
    have z := q.nd (s j)
    have z' := q.nd (s l)
    obtain ⟨B,b',e⟩ := mem_image.mp j
    obtain ⟨C,c',e'⟩ := mem_image.mp l
    have y : ∀ W ∈ through K a, W ∈ outer K F := fun _ h => om.mpr
      ⟨(mt.mp h).1,fun t => (mf.mp u).2 (t (mt.mp h).2)⟩
    exact g.collide (lm.mpr ⟨y B b',e⟩) (lm.mpr ⟨y C c',e'⟩) n u (mt.mp b').2
      (mt.mp c').2 (z.transfer r v) (z'.transfer r w) z z' f h
  have lg : ∀ P ∈ Y, cnt X (fun a => P ∈ doubled R F (shadow R F K a)) ≤ 8 := by
    intro P p
    have r := (mem_filter.mp p).1
    have eq : #(on D P) = 2 := q.deg r
    obtain ⟨A,L,n,e⟩ := as_pair eq
    have i : A ∈ on D P := by simp [e]
    have j : L ∈ on D P := by simp [e]
    obtain ⟨u,v⟩ := mon.mp i
    obtain ⟨w,z⟩ := mon.mp j
    have l := q.nd u
    have m := q.nd w
    refine le_trans ?_ (g.overlap n (l.transfer r v) (m.transfer r z) l m)
    rw [cnt_filter,cnt_filter]
    apply card_le_card
    intro a k
    obtain ⟨t,d'⟩ := mem_filter.mp k
    have f : on (shadow R F K a) P = on D P := by
      apply eq_of_subset_of_card_le (filter_subset_filter _ (mem_filter.mp t).2)
      change #(on D P) ≤ cnt (shadow R F K a) (P ≤ ·)
      rw [eq]
      exact (mem_filter.mp d').2
    exact mem_filter.mpr ⟨(mem_filter.mp t).1,(mon.mp (show A ∈ on (shadow R F K a) P by rwa [f])).1,(mon.mp (show L ∈ on (shadow R F K a) P by rwa [f])).1⟩
  have t := sl sm
  have u := sl lg
  rw [flip X Y (fun a P => P ∈ doubled R F (shadow R F K a)),sum_const,smul_eq_mul] at t
  rw [sum_const,smul_eq_mul] at u
  rw [cnt_filter]
  change 8 ≤ #Z + #Y; omega

lemma sum_lifts :
    (∑ L ∈ D, #(lifts K R F L)) + cnt (outer K F) (fun B => dir R F B ∉ D) = 40 := by
  have t := flip D (outer K F) (fun L B => dir R F B = L)
  have eq : ∀ B ∈ outer K F, cnt D (fun L => dir R F B = L) =
      if dir R F B ∈ D then 1 else 0 := by
    intro B i
    split
    · next j => exact uniq.mpr ⟨_,⟨j,rfl⟩,fun _ h => h.2.symm⟩
    · next j => exact miss (fun _ z h => j (h.symm ▸ z))
  rw [sum_congr rfl eq,indicator] at t
  have u : ∀ L ∈ D, #(lifts K R F L) = cnt (outer K F) (fun B => dir R F B = L) :=
    fun _ _ => (cnt_filter _ _).symm
  rw [sum_congr rfl u,t,spl,g.oc]
end Flat
end QFanoPacking
