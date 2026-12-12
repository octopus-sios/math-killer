import Conjectures.QFanoPacking.Shadow

/-! Rule out precisely four isotropic inner blocks. Complete them to a spread
by inserting A. At most one eligible point outside A and the fifth block C is
not marked. Every node not contained in R + C is full, and at most two nodes
are contained in R + C. Thus at most three exceptional traces and four holes
are available, contradicting the shadow bound. -/

noncomputable section
open Finset Submodule
open scoped Classical
namespace QFanoPacking
attribute [local instance] Fintype.ofFinite
set_option linter.unusedSectionVars false
variable {E : Type*} [AddCommGroup E] [Module 𝔽 E] [Finite E]
variable {H F R B C P Q L A : Space E} {K S D : Finset (Space E)} {b : Form E} {a x y r : E}

namespace Flat
variable (g : Flat H K F R b) (q : Grid b R F S D)
include g q
lemma inner_missing (a : A ∈ S) (u : ∀ L ∈ S, L ≠ A → L ∈ innerTI K F b)
    (j : C ∈ inside K F) (n : ¬ TI b C) :
    ¬ R ≤ C ∧ A ≤ R ⊔ C ∧ ∃ x : E, ∀ P ∈ points R F, ¬ P ≤ A →
      ∀ y ∈ fiber R P, y ∉ C → ¬ Mark H F R K b S P y → y = x := by
  have l := q.sp.1 A a
  obtain ⟨i,f⟩ := mi.mp j
  have dc := g.dim i
  have da := l.2.2.1
  rw [g.rd] at da
  have z : ∀ x ∈ F, x ∉ A → ∃ B ∈ S, B ∈ innerTI K F b ∧ R ⊔ pt x ≤ B := by
    intro x h v
    have p := proj q.sub x (mf.mpr ⟨h,fun t => v (l.1 t)⟩)
    obtain ⟨B,m,w⟩ := cpos.mp (show 0 < cnt S ((R ⊔ pt x) ≤ ·) by
      rw [q.sp.2 _ p]; decide)
    have ne : B ≠ A := by rintro rfl; exact v ((le_sup_right.trans w : pt x ≤ B) (self x))
    exact ⟨B,m,u B m ne,w⟩
  have r : ¬R ≤ C := by
    intro w
    have h : C ≤ A := by
      intro x hx
      by_contra v
      obtain ⟨B,_,t,e⟩ := z x (f hx) v
      have m := sup_le w (ptl hx)
      have eq := g.toPacking.eq i (mi.mp (mem_filter.mp t).1).1 m e (by
        rw [plus (show x ∉ R from fun h => v (l.1 h)),g.rd])
      exact n (eq.symm ▸ (mem_filter.mp t).2)
    exact n ((de h (by omega)).symm ▸ l.2.2.2)
  have non : ∀ x ∈ foc H K, x ∉ R := by
    intro x h m
    have eq := point_in g.rd (mp.mpr ⟨(mp.mp (g.incl h)).1,m⟩)
    exact r (eq ▸ ptl (((g.central h).mp m).2.2.2 C i f))
  have no : ∀ x ∈ foc H K, x ∈ A → x ∈ C := by
    intro x h m
    obtain ⟨B,t,v⟩ := cpos.mp (show 0 < cnt (inside K F) (x ∈ ·) by
      rw [g.one h (non _ h)]; decide)
    have e : insert C (S.erase A) = inside K F := by
      apply eq_of_subset_of_card_le
      · intro U k
        rcases mem_insert.mp k with rfl|k
        · exact j
        exact (mem_filter.mp (u _ (mem_erase.mp k).2 (mem_erase.mp k).1)).1
      rw [g.inner,card_insert_of_notMem (fun h => n (q.sp.1 C (mem_erase.mp h).2).2.2.2),
        card_erase_of_mem a,q.sizes.1]
    rw [← e] at t
    rcases mem_insert.mp t with rfl|t
    · exact v
    obtain ⟨ne,w⟩ := mem_erase.mp t
    have p := proj q.sub x (mf.mpr ⟨(mp.mp (g.incl h)).2,non _ h⟩)
    exact False.elim (ne (cle.mp (q.sp.2 _ p).le B w (sup_le (q.sp.1 _ w).1 (ptl v)) A a
      (sup_le l.1 (ptl m))))
  let Y := vs F \ (vs A ∪ vs C)
  let T := (foc H K).filter (· ∉ C)
  have s : T ⊆ Y := by
    intro x h
    obtain ⟨m,v⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨mv.mpr (mp.mp (g.incl m)).2,fun k =>
      (mem_union.mp k).elim (fun p => v (no x m (mv.mp p))) (fun p => v (mv.mp p))⟩
  have big : 19 ≤ #T := by
    have h : cnt (foc H K) (· ∈ C) ≤ 1 := le_of_not_gt fun t => n (g.multi i f t)
    have t := spl (foc H K) (· ∈ C)
    rw [cnt_filter (foc H K) (fun x => x ∉ C)] at t
    have := g.big; unfold T; omega
  have k : vs A ∪ vs C ⊆ vs F := union_subset
    (fun _ h => mv.mpr (l.2.1 (mv.mp h))) (fun _ h => mv.mpr (f (mv.mp h)))
  have eq : #Y + 16 = 32 + 2^d (A ⊓ C) := by
    have v := card_le_card k
    have h := card_union_add_card_inter (vs A) (vs C)
    rw [show vs A ∩ vs C = vs (A ⊓ C) by ext; simp,cv,cv,cv,da,dc] at h
    rw [cv,g.fiveF] at v
    unfold Y
    rw [card_sdiff_of_subset k,cv,g.fiveF]
    omega
  have d2 : d (A ⊓ C) = 2 := by
    have t := strict (inf_le_right : A ⊓ C ≤ C) (fun w => n
      ((show C = A from de (inf_eq_right.mp w) (by omega)).symm ▸ l.2.2.2))
    have := card_le_card s
    have h' : d (A ⊓ C) ≤ 2 := by omega
    interval_cases _ : d (A ⊓ C) <;> omega
  have eq' : R ⊔ C = A ⊔ C := de (sup_le_sup l.1 le_rfl) (by
    have := df A C; rw [lift_dim g.rd r]; omega)
  refine ⟨r,eq'.symm ▸ le_sup_left,?_⟩
  have size : #(Y \ T) ≤ 1 := by rw [card_sdiff_of_subset s]; rw [d2] at eq; omega
  have w : ∃ x : E, ∀ y ∈ Y \ T, y = x := by
    by_cases e : (Y \ T).Nonempty
    · obtain ⟨x,h⟩ := e
      exact ⟨x,fun _ k => card_le_one.mp size _ k _ h⟩
    exact ⟨0,fun _ h => False.elim (e ⟨_,h⟩)⟩
  obtain ⟨x,h⟩ := w
  refine ⟨x,?_⟩
  intro P p m y v t ne
  have yf := (mq.mp p).2.2 (mf.mp v).1
  have ya : y ∉ A := fun j => m (by rw [← project p v]; exact sup_le l.1 (ptl j))
  apply h
  refine mem_sdiff.mpr ⟨by simp [Y,yf,ya,t],?_⟩
  intro b'
  exact ne ⟨v,(mem_filter.mp b').1,by rw [← project p v]; exact z y yf ya⟩

omit g q in
lemma cut_points {U : Space E} (s : node b R F L) (_u : R ≤ U) (n : ¬L ≤ U) :
    2 ≤ cnt (points R L) (fun P => ¬P ≤ U) := by
  have t := spl (points R L) (· ≤ U)
  rw [s.three] at t
  have j : cnt (points R L) (· ≤ U) ≤ 1 := by
    apply cle.mpr
    intro P p v Q q w
    by_contra e
    exact n ((tie p q e (mq.mp p).2.2 (mq.mp q).2.2 s.2.2.1).ge.trans (sup_le v w))
  omega

omit q in
lemma missing_point (m : ¬R ≤ C) (p : P ∈ points R F) : ∃ y ∈ fiber R P, y ∉ C := by
  by_contra! h
  obtain ⟨r,j⟩ := card_pos.mp (show 0 < #(pts R) by rw [cp,g.rd]; decide)
  obtain ⟨y,v⟩ := card_pos.mp (show 0 < #(fiber R P) by rw [p2 p g.rd]; decide)
  have w : y+r ∈ fiber R P := by rw [two_points p g.rd j v]; simp
  apply m
  rw [← point_in g.rd j]
  exact ptl (by simpa using C.sub_mem (h _ w) (h _ v))

lemma small_holes (a : A ∈ S) (m : ¬R ≤ C) (e : ∀ P ∈ points R F, ¬ P ≤ A →
      ∀ y ∈ fiber R P, y ∉ C → ¬ Mark H F R K b S P y → y = x) :
    #(holes H F R K b S) ≤ 4 := by
  refine (card_le_card (t:=insert (R ⊔ pt x) (points R A)) ?_).trans
    ((card_insert_le _ _).trans (by rw [(q.sp.1 _ a).three]))
  intro P h
  obtain ⟨p,n⟩ := mem_filter.mp h
  by_cases v : P ≤ A
  · exact mem_insert_of_mem ((q.sp.1 _ a).transfer p v)
  obtain ⟨y,w,l⟩ := g.missing_point m p
  have r := e P p v y w l (fun z => n ⟨y,z⟩)
  exact mem_insert.mpr (Or.inl (by rw [← r,project p w]))

lemma outside_full (_a : A ∈ S) (_m : ¬R ≤ C) (u : A ≤ R ⊔ C)
    (e : ∀ P ∈ points R F, ¬ P ≤ A →
      ∀ y ∈ fiber R P, y ∉ C → ¬ Mark H F R K b S P y → y = x)
    (l : L ∈ D) (n : ¬ L ≤ R ⊔ C) : #(lifts K R F L) = 4 := by
  obtain ⟨P,p,i,Q,r,j,h⟩ := ctwo.mp (cut_points (q.nd l) le_sup_left n)
  have aux : ∀ U ∈ points R L, ¬ U ≤ R ⊔ C → U ≠ R ⊔ pt x → #(lifts K R F L) = 4 := by
    intro U k v ne
    apply g.full q l k
    intro y t
    by_contra z
    have d : y ∉ C := fun w => v (by rw [← project k t]; exact sup_le_sup le_rfl (ptl w))
    exact ne (by rw [← e U ((q.nd l).left k) (fun w => v (w.trans u)) y t d z,project k t])
  by_cases v : P = R ⊔ pt x
  · exact aux Q r j (fun w => h (v.trans w.symm))
  exact aux P p i v

omit g in
lemma inner_shared {M : Space E} (a : A ∈ S) (d' : d M = d R + 3) (z : A ≤ M)
    (i : L ∈ D) (l : L ≤ M) (j : B ∈ D) (v : B ≤ M) (n : L ≠ B) :
    ∃ P ∈ points R F, P ≤ L ∧ P ≤ B ∧ P ≤ A := by
  have meet : ∀ U V : Space E, node b R F U → U ≤ M → node b R F V → V ≤ M → U ≠ V →
      U ⊓ V ∈ points R U := by
    intro U V s h t w ne
    have f := di h w
    have g' := strict (inf_le_left : U ⊓ V ≤ U) (fun e => ne
      (de (inf_eq_left.mp e) (by rw [s.2.2.1,t.2.2.1])))
    rw [s.2.2.1,t.2.2.1] at f
    rw [s.2.2.1] at g'
    exact mq.mpr ⟨le_inf s.1 t.1,by omega,inf_le_left⟩
  have s := q.sp.1 A a
  have li := q.nd i
  have bj := q.nd j
  have p := li.left (meet L B li l bj v n)
  have r : A ≠ L := by rintro rfl; exact q.ns i a
  have t : A ≠ B := by rintro rfl; exact q.ns j a
  exact ⟨_,p,inf_le_left,inf_le_right,s.unique li bj n p inf_le_left inf_le_right
    ⟨r,_,meet A L s z li l r,inf_le_right⟩ ⟨t,_,meet A B s z bj v t,inf_le_right⟩ q.toQuad⟩

lemma missing_absurd (a : A ∈ S) (u : ∀ L ∈ S, L ≠ A → L ∈ innerTI K F b)
    (j : C ∈ inside K F) (n : ¬ TI b C) : False := by
  obtain ⟨m,z,x,e⟩ := g.inner_missing q a u j n
  let M := R ⊔ C
  have dm : d M = d R+3 := by unfold M; rw [lift_dim g.rd m,g.dim (mi.mp j).1,g.rd]
  let I := inside D M
  have ic : #I ≤ 2 := by
    by_contra! h
    obtain ⟨L,l,B,v,U,t,r,s,f⟩ := triple h
    have meet : ∀ L ∈ I, ∀ B ∈ I, L ≠ B → adj R L B := by
      intro L l B v n
      obtain ⟨P,p,h',k,_⟩ := inner_shared q a dm z (mi.mp l).1 (mi.mp l).2
        (mi.mp v).1 (mi.mp v).2 n
      exact ⟨n,P,(q.nd (mi.mp l).1).transfer p h',k⟩
    exact q.no_tri (mi.mp l).1 (mi.mp v).1 (mi.mp t).1
      (meet L l B v r) (meet L l U t s) (meet B v U t f)
  let Bad := I.filter (fun L => #(lifts K R F L) < 3)
  have aux : ∀ L ∈ D, ∃ P ∈ points R L, ¬ P ≤ A ∧ ∃ Q ∈ points R L, ¬ Q ≤ A ∧ P ≠ Q := by
    intro L h
    have ne : ¬L ≤ A := fun v => q.ns h
      (by rw [de v (by rw [(q.nd h).2.2.1,(q.sp.1 _ a).2.2.1])]; exact a)
    exact ctwo.mp (cut_points (q.nd h) (q.sp.1 _ a).1 ne)
  have mark : ∀ P ∈ points R F, ¬ P ≤ A → ¬marked H F R K b S P → P = R ⊔ pt x := by
    intro P p v w
    obtain ⟨y,h,t⟩ := g.missing_point m p
    have eq := e P p v y h t (fun h => w ⟨y,h⟩)
    rw [← eq,project p h]
  have low : ∀ L ∈ D, 2 ≤ #(lifts K R F L) ∧
      (#(lifts K R F L) < 3 → R ⊔ pt x ≤ L ∧ ¬ R ⊔ pt x ≤ A) := by
    intro L l
    obtain ⟨P,p,v,Q,r,w,h⟩ := aux L l
    have i := (q.nd l).left p
    have k := (q.nd l).left r
    by_cases t : marked H F R K b S P
    · obtain ⟨y,t⟩ := t
      refine ⟨(g.forced q l p t).symm.le.trans (cnt_tot _ _),?_⟩
      intro d'
      have f := mark Q k w (by rintro ⟨z,o⟩; exact d'.not_ge (g.almost q l p t r o h))
      rw [← f]
      exact ⟨(mq.mp r).2.2,w⟩
    have f := mark P i v t
    have d : marked H F R K b S Q := by
      by_contra o; exact h (f.trans (mark Q k w o).symm)
    obtain ⟨y,d⟩ := d
    refine ⟨(g.forced q l r d).symm.le.trans (cnt_tot _ _),?_⟩
    rw [← f]; exact fun _ => ⟨(mq.mp p).2.2,v⟩
  have bc : #Bad ≤ 1 := by
    apply card_le_one.mpr
    intro L l B v
    obtain ⟨i,d⟩ := mem_filter.mp l
    obtain ⟨k,w⟩ := mem_filter.mp v
    obtain ⟨il,li⟩ := mi.mp i
    obtain ⟨bk,ki⟩ := mi.mp k
    by_contra ne
    obtain ⟨P,p,r,t,f⟩ := inner_shared q a dm z il li bk ki ne
    have eq := (q.nd il).meet (q.nd bk) ne p r t
    obtain ⟨m',s⟩ := (low L il).2 d
    exact s ((le_inf m' ((low B bk).2 w).1).trans (eq.le.trans f))
  have small : ∀ L ∈ D, 4 ≤ #(lifts K R F L) +
      (if L ∈ I then 1 else 0) + (if L ∈ Bad then 1 else 0) := by
    intro L l
    by_cases v : L ≤ M
    · have h : L ∈ I := mi.mpr ⟨l,v⟩
      have := (low L l).1
      simp only [Bad,h,mem_filter,true_and,ite_true]; split <;> omega
    · rw [g.outside_full q a m z e l v]; omega
  have w := sl small
  have v : Bad ⊆ D := (filter_subset _ _).trans (filter_subset _ _)
  have r : I ⊆ D := filter_subset _ _
  rw [sum_const,smul_eq_mul,q.sizes.2,sum_add_distrib,sum_add_distrib,indicator,indicator,
    cnt_filter D (· ∈ I),cnt_filter D (· ∈ Bad),
    show D.filter (· ∈ I) = I by ext; simp; exact fun h => r h,
    show D.filter (· ∈ Bad) = Bad by ext; simp; exact fun h => v h] at w
  have := g.sum_lifts q
  have := g.small_holes q a m e
  have := g.shadow_bound q
  omega

omit q in
lemma rigid : innerTI K F b = inside K F := by
  have s : innerTI K F b ⊆ inside K F := filter_subset _ _
  by_contra ne
  have h := g.four
  have j := card_lt_card (show innerTI K F b ⊂ inside K F from Finset.ssubset_iff_subset_ne.mpr ⟨s,ne⟩)
  rw [g.inner] at j
  obtain ⟨A,a,t⟩ := g.complete _ (Subset.refl _) (by omega)
  obtain ⟨D,q⟩ := grid_of g.toQuad t
  obtain ⟨C,c,n⟩ := not_subset.mp (show ¬inside K F ⊆ innerTI K F b from fun l => ne (Subset.antisymm s l))
  exact g.missing_absurd q (mem_insert_self _ _) (fun _ i j => (mem_insert.mp i).resolve_left j)
    c (fun v => n (mem_filter.mpr ⟨c,v⟩))
end Flat
end QFanoPacking
