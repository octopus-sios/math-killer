import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

/-!
# No well-ve-covered graph of girth eight and minimum degree two

Conjecture 5.5 of Büyükçolak and Kuenzel. We work with finite simple graphs.
An edge xy is covered by a vertex of S iff one of x,y has a neighbor
in S: an endpoint in S itself is a neighbor of the other endpoint.
-/

namespace WellVeGirth

set_option linter.unusedSectionVars false

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Finset V}
  {a b c d e f g h p q s t u v w x y z : V}

def Hit (G : SimpleGraph V) (D : Finset V) (x : V) : Prop :=
  ∃ d ∈ D, G.Adj d x

def Covers (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → Hit G D x ∨ Hit G D y

def Indep (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ D → ¬ Hit G D x

def WellVeCovered (G : SimpleGraph V) : Prop :=
  ∀ ⦃D E⦄, Indep G D → Minimal (Covers G) D → Indep G E → Minimal (Covers G) E →
    D.card = E.card

def Priv (G : SimpleGraph V) (D : Finset V) (v p : V) : Prop :=
  G.Adj v p ∧ ∀ ⦃u⦄, u ∈ D → G.Adj u p → u = v

structure Good (G : SimpleGraph V) (D : Finset V) : Prop where
  ind : Indep G D
  cov : Covers G D
  priv : ∀ ⦃v⦄, v ∈ D → ∃ p, Priv G D v p

def Dark (G : SimpleGraph V) (D : Finset V) (z : V) : Prop :=
  z ∉ D ∧ ¬ Hit G D z

noncomputable def lit (G : SimpleGraph V) (D : Finset V) :=
  univ.filter fun z => ¬ Dark G D z

noncomputable def own (G : SimpleGraph V) (D : Finset V) (v : V) :=
  univ.filter (Priv G D v)

@[simp] lemma mem_lit : z ∈ lit G D ↔ ¬ Dark G D z := by simp [lit]
@[simp] lemma mem_own : p ∈ own G D v ↔ Priv G D v p := by simp [own]

lemma Hit.mono {E : Finset V} (hx : Hit G D x) (le : D ⊆ E) : Hit G E x := by
  obtain ⟨i, hi, hix⟩ := hx
  exact ⟨i, le hi, hix⟩

lemma cover_of_dark (hh : ∀ ⦃x y⦄, G.Adj x y → Dark G D x → Dark G D y → False) :
    Covers G D := by
  intro i j ij
  by_contra! h
  exact hh ij ⟨fun hi => h.2 ⟨i, hi, ij⟩, h.1⟩ ⟨fun hj => h.1 ⟨j, hj, ij.symm⟩, h.2⟩

lemma Covers.sep (C : Covers G D) (ij : G.Adj x y)
    (dx : Dark G D x) (dy : Dark G D y) : False :=
  (C ij).elim dx.2 dy.2

lemma Good.minimal (H : Good G D) : Minimal (Covers G) D := by
  refine ⟨H.cov, ?_⟩
  intro E he le i hi
  obtain ⟨j, ij, uniq⟩ := H.priv hi
  obtain ⟨k, hk, kj⟩ := (he ij).resolve_left (fun h => H.ind hi (h.mono le))
  rwa [uniq (le hk) kj] at hk

lemma good_of_min (hi : Indep G D) (hm : Minimal (Covers G) D) : Good G D := by
  refine ⟨hi, hm.1, ?_⟩
  intro i h
  by_contra hp
  have aux : ∀ j, Hit G D j → Hit G (D.erase i) j := by
    rintro j ⟨k, hk, kj⟩
    by_cases e : k = i
    · subst k
      by_contra hn
      exact hp ⟨j, kj, fun l hl lj => by
        by_contra hne
        exact hn ⟨l, mem_erase.mpr ⟨hne, hl⟩, lj⟩⟩
    · exact ⟨k, mem_erase.mpr ⟨e, hk⟩, kj⟩
  have cov : Covers G (D.erase i) := fun _ _ ij => (hm.1 ij).imp (aux _) (aux _)
  exact notMem_erase i D (hm.2 cov (erase_subset _ _) h)

lemma Good.bound (H : Good G D) (W : WellVeCovered G) {E : Finset V}
    (hi : Indep G E) (hc : Covers G E) : D.card ≤ E.card := by
  let F := E.powerset.filter (Covers G)
  have he : E ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), hc⟩
  obtain ⟨A, ha, minA⟩ := exists_min_image F card ⟨E, he⟩
  obtain ⟨le, ca⟩ := mem_filter.mp ha
  have ae := mem_powerset.mp le
  have ma : Minimal (Covers G) A := by
    refine ⟨ca, ?_⟩
    intro B cb ba
    have hb : B ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (ba.trans ae), cb⟩
    exact (eq_of_subset_of_card_le ba (minA _ hb)).ge
  have ia : Indep G A := fun _ h h' => hi (ae h) (h'.mono ae)
  rw [W H.ind H.minimal ia ma]
  exact card_le_card ae

lemma Good.of_le (H : Good G D) (W : WellVeCovered G) {E : Finset V}
    (hi : Indep G E) (hc : Covers G E) (le : E.card ≤ D.card) : Good G E := by
  apply good_of_min hi
  refine ⟨hc, ?_⟩
  intro B cb be
  have ib : Indep G B := fun _ h h' => hi (be h) (h'.mono be)
  exact (eq_of_subset_of_card_le be (le.trans (H.bound W ib cb))).ge

set_option maxHeartbeats 800000

structure Sparse (G : SimpleGraph V) : Prop where
  girth : G.girth = 8
  two : ∀ i j, ∃ k, G.Adj i k ∧ k ≠ j

lemma Sparse.c3 (L : Sparse G) (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a)
     : False := by
  let p : G.Walk a a := .cons ab <| .cons bc <| .cons ca <| .nil
  have hp : p.IsCycle := by
    have m0 := ab.ne
    have m1 := bc.ne
    have m2 := ca.ne
    refine { edges_nodup := ?_, ne_nil := by simp [p], support_nodup := ?_ }
    · simp [p]; grind
    · simp [p]; grind
  have h := hp.girth_le_length
  simp [p, L.girth] at h

lemma Sparse.c4 (L : Sparse G) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (n0 : a ≠ c) (n1 : b ≠ d) (n2 : c ≠ a) (_n3 : d ≠ b) : False := by
  let p : G.Walk a a := .cons ab <| .cons bc <| .cons cd <| .cons da <| .nil
  have hp : p.IsCycle := by
    have m0 := ab.ne
    have m1 := bc.ne
    have m2 := cd.ne
    have m3 := da.ne
    refine { edges_nodup := ?_, ne_nil := by simp [p], support_nodup := ?_ }
    · simp [p]; grind
    · simp [p]; grind
  have h := hp.girth_le_length
  simp [p, L.girth] at h

lemma Sparse.c5 (L : Sparse G) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a)
     : False := by
  let p : G.Walk a a := .cons ab <| .cons bc <| .cons cd <| .cons de <| .cons ea <| .nil
  have hp : p.IsCycle := by
    have m0 := ab.ne
    have m1 := bc.ne
    have m2 := cd.ne
    have m3 := de.ne
    have m4 := ea.ne
    have o0 : a ≠ d := fun eq => L.c3 ab bc (eq.symm ▸ cd : G.Adj c a)
    have o1 : b ≠ e := fun eq => L.c3 bc cd (eq.symm ▸ de : G.Adj d b)
    have o2 : c ≠ a := fun eq => L.c3 cd de (eq.symm ▸ ea : G.Adj e c)
    have o3 : d ≠ b := fun eq => L.c3 de ea (eq.symm ▸ ab : G.Adj a d)
    have o4 : e ≠ c := fun eq => L.c3 ea ab (eq.symm ▸ bc : G.Adj b e)
    refine { edges_nodup := ?_, ne_nil := by simp [p], support_nodup := ?_ }
    · simp [p]; grind
    · simp [p]; grind
  have h := hp.girth_le_length
  simp [p, L.girth] at h

lemma Sparse.c6 (L : Sparse G) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ef : G.Adj e f) (fa : G.Adj f a)
    (n0 : a ≠ c) (n1 : b ≠ d) (n2 : c ≠ e) (n3 : d ≠ f) (n4 : e ≠ a) (n5 : f ≠ b) : False := by
  let p : G.Walk a a := .cons ab <| .cons bc <| .cons cd <| .cons de <| .cons ef <| .cons fa <| .nil
  have hp : p.IsCycle := by
    have m0 := ab.ne
    have m1 := bc.ne
    have m2 := cd.ne
    have m3 := de.ne
    have m4 := ef.ne
    have m5 := fa.ne
    have o0 : a ≠ d := fun eq => L.c3 ab bc (eq.symm ▸ cd : G.Adj c a)
    have o1 : b ≠ e := fun eq => L.c3 bc cd (eq.symm ▸ de : G.Adj d b)
    have o2 : c ≠ f := fun eq => L.c3 cd de (eq.symm ▸ ef : G.Adj e c)
    have o3 : d ≠ a := fun eq => L.c3 de ef (eq.symm ▸ fa : G.Adj f d)
    have o4 : e ≠ b := fun eq => L.c3 ef fa (eq.symm ▸ ab : G.Adj a e)
    have o5 : f ≠ c := fun eq => L.c3 fa ab (eq.symm ▸ bc : G.Adj b f)
    refine { edges_nodup := ?_, ne_nil := by simp [p], support_nodup := ?_ }
    · simp [p]; grind
    · simp [p]; grind
  have h := hp.girth_le_length
  simp [p, L.girth] at h

lemma Sparse.c7 (L : Sparse G) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ef : G.Adj e f) (fg : G.Adj f g) (ga : G.Adj g a)
     : False := by
  let p : G.Walk a a := .cons ab <| .cons bc <| .cons cd <| .cons de <| .cons ef <| .cons fg <| .cons ga <| .nil
  have hp : p.IsCycle := by
    have m0 := ab.ne
    have m1 := bc.ne
    have m2 := cd.ne
    have m3 := de.ne
    have m4 := ef.ne
    have m5 := fg.ne
    have m6 := ga.ne
    have o0 : a ≠ d := fun eq => L.c3 ab bc (eq.symm ▸ cd : G.Adj c a)
    have o1 : b ≠ e := fun eq => L.c3 bc cd (eq.symm ▸ de : G.Adj d b)
    have o2 : c ≠ f := fun eq => L.c3 cd de (eq.symm ▸ ef : G.Adj e c)
    have o3 : d ≠ g := fun eq => L.c3 de ef (eq.symm ▸ fg : G.Adj f d)
    have o4 : e ≠ a := fun eq => L.c3 ef fg (eq.symm ▸ ga : G.Adj g e)
    have o5 : f ≠ b := fun eq => L.c3 fg ga (eq.symm ▸ ab : G.Adj a f)
    have o6 : g ≠ c := fun eq => L.c3 ga ab (eq.symm ▸ bc : G.Adj b g)
    have l0 : a ≠ f := fun eq => L.c5 ab bc cd de (eq.symm ▸ ef : G.Adj e a)
    have l1 : b ≠ g := fun eq => L.c5 bc cd de ef (eq.symm ▸ fg : G.Adj f b)
    have l2 : c ≠ a := fun eq => L.c5 cd de ef fg (eq.symm ▸ ga : G.Adj g c)
    have l3 : d ≠ b := fun eq => L.c5 de ef fg ga (eq.symm ▸ ab : G.Adj a d)
    have l4 : e ≠ c := fun eq => L.c5 ef fg ga ab (eq.symm ▸ bc : G.Adj b e)
    have l5 : f ≠ d := fun eq => L.c5 fg ga ab bc (eq.symm ▸ cd : G.Adj c f)
    have l6 : g ≠ e := fun eq => L.c5 ga ab bc cd (eq.symm ▸ de : G.Adj d g)
    refine { edges_nodup := ?_, ne_nil := by simp [p], support_nodup := ?_ }
    · simp [p]; grind
    · simp [p]; grind
  have h := hp.girth_le_length
  simp [p, L.girth] at h

/-! ## Efficient domination (including the bridge argument of Büyükçolak–Kuenzel) -/

structure Best (G : SimpleGraph V) (D : Finset V) : Prop extends Good G D where
  most : ∀ ⦃E⦄, Good G E → (lit G E).card ≤ (lit G D).card

lemma exists_best (G : SimpleGraph V) : ∃ D, Best G D := by
  obtain ⟨A, ha, ma⟩ := exists_max_image (univ.filter (Indep G)) card
    ⟨∅, by simp [Indep]⟩
  have ia := (mem_filter.mp ha).2
  have ca : Covers G A := by
    apply cover_of_dark
    intro i j _ di _
    have ii : Indep G (insert i A) := by
      rintro x hxx ⟨y, hy, yx⟩
      rcases mem_insert.mp hxx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      · exact yx.ne rfl
      · exact di.2 ⟨_, hy, yx⟩
      · exact di.2 ⟨_, hx, yx.symm⟩
      · exact ia hx ⟨_, hy, yx⟩
    have := ma _ (mem_filter.mpr ⟨mem_univ _, ii⟩)
    simp [di.1] at this
  obtain ⟨B, hb, mb⟩ := exists_min_image (A.powerset.filter (Covers G)) card
    ⟨A, by simp [ca]⟩
  obtain ⟨sub, cb⟩ := mem_filter.mp hb
  have ba := mem_powerset.mp sub
  have gb : Good G B := by
    apply good_of_min (fun _ h h' => ia (ba h) (h'.mono ba))
    refine ⟨cb, ?_⟩
    intro E ce eb
    exact (eq_of_subset_of_card_le eb
      (mb E (mem_filter.mpr ⟨mem_powerset.mpr (eb.trans ba), ce⟩))).ge
  obtain ⟨D, hd, md⟩ := exists_max_image (univ.filter (Good G)) (fun D => (lit G D).card)
    ⟨B, by simp [gb]⟩
  exact ⟨D, (mem_filter.mp hd).2, fun _ h => md _ (by simp [h])⟩

lemma Priv.out (hp : Priv G D v p) (hi : Indep G D) (hv : v ∈ D) : p ∉ D :=
  fun h => hi h ⟨v, hv, hp.1⟩

lemma lost_hit {E : Finset V} (le : D.erase v ⊆ E) (hx : Hit G D x)
    (miss : ¬ Hit G E x) : Priv G D v x := by
  have un : ∀ ⦃i⦄, i ∈ D → G.Adj i x → i = v := by
    intro i hi ix
    by_contra ne
    exact miss ⟨_, le (mem_erase.mpr ⟨ne, hi⟩), ix⟩
  obtain ⟨i, hi, ix⟩ := hx
  exact ⟨un hi ix ▸ ix, un⟩

lemma Indep.add {X : Finset V} (hi : Indep G D) (ix : Indep G X)
    (sep : ∀ ⦃p⦄, p ∈ X → ¬ Hit G D p) : Indep G (D ∪ X) := by
  rintro i hh ⟨j, hj, ji⟩
  rcases mem_union.mp hh with h|h <;> rcases mem_union.mp hj with hj|hj
  · exact hi h ⟨_, hj, ji⟩
  · exact sep hj ⟨_, h, ji.symm⟩
  · exact sep h ⟨_, hj, ji⟩
  · exact ix h ⟨_, hj, ji⟩

lemma Best.flip (H : Best G D) (W : WellVeCovered G) (hd : d ∈ D)
    (ht : Priv G D d t) (one : ∀ ⦃i⦄, Priv G D d i → i = t) :
    Best G (insert t (D.erase d)) ∧ (∀ i, Dark G (insert t (D.erase d)) i ↔ Dark G D i) ∧
    ∀ ⦃z⦄, Dark G D z → ¬ G.Adj t z := by
  let E := insert t (D.erase d)
  have ie : Indep G E := by
    rintro i hh ⟨j, hj, ji⟩
    rcases mem_insert.mp hh with rfl|h <;> rcases mem_insert.mp hj with rfl|hj
    · exact ji.ne rfl
    · exact (mem_erase.mp hj).1 (ht.2 (mem_erase.mp hj).2 ji)
    · exact (mem_erase.mp h).1 (ht.2 (mem_erase.mp h).2 ji.symm)
    · exact H.ind (mem_erase.mp h).2 ⟨_, (mem_erase.mp hj).2, ji⟩
  have te : t ∈ E := mem_insert_self _ _
  have sub : D.erase d ⊆ E := subset_insert _ _
  have back : ∀ ⦃i⦄, Dark G E i → Dark G D i := by
    rintro i ⟨no, miss⟩
    refine ⟨fun hi => ?_, fun hit => no ((one (lost_hit sub hit miss)).symm ▸ te)⟩
    by_cases ne : i = d
    · subst i
      exact miss ⟨_, te, ht.1.symm⟩
    exact no (sub (mem_erase.mpr ⟨ne, hi⟩))
  have cov : Covers G E := cover_of_dark fun _ _ ij di dj => H.cov.sep ij (back di) (back dj)
  have le : E.card ≤ D.card := by
    rw [show E = insert t (D.erase d) from rfl, card_insert_of_notMem
      (fun hh => ht.out H.ind hd (mem_erase.mp hh).2), card_erase_add_one hd]
  have ge := H.toGood.of_le W ie cov le
  have incl : lit G D ⊆ lit G E := fun _ h => mem_lit.mpr fun k => mem_lit.mp h (back k)
  have eq := eq_of_subset_of_card_le incl (H.most ge)
  have same (i) : Dark G E i ↔ Dark G D i := by
    simpa using not_congr (show i ∈ lit G E ↔ i ∈ lit G D by rw [eq])
  exact ⟨⟨ge, fun _ h => by rw [← eq]; exact H.most h⟩, same,
    fun z hz tz => ((same z).mpr hz).2 ⟨t, te, tz⟩⟩

def Active (G : SimpleGraph V) (D : Finset V) (v p : V) : Prop :=
  Priv G D v p ∧ ∃ z, Dark G D z ∧ G.Adj p z

structure Critical (G : SimpleGraph V) (D : Finset V) (v p : V) : Prop extends Best G D where
  mem : v ∈ D
  act : Active G D v p
  least : ∀ ⦃E i j⦄, Best G E → i ∈ E → Active G E i j →
    (own G D v).card ≤ (own G E i).card

lemma Critical.other (H : Critical G D v p) (W : WellVeCovered G) :
    ∃ q, Priv G D v q ∧ q ≠ p := by
  by_contra! h
  obtain ⟨z, dz, pz⟩ := H.act.2
  exact (H.toBest.flip W H.mem H.act.1 (fun _ hi => h _ hi)).2.2 dz pz

/-- A singleton private neighbor of a different center cannot touch a second
private neighbor of v: flipping that singleton would improve the tie-break. -/
lemma Critical.no_single (H : Critical G D v p) (L : Sparse G) (W : WellVeCovered G)
    (hq : Priv G D v q) (ne : q ≠ p) (hd : d ∈ D) (nd : d ≠ v)
    (ht : Priv G D d t) (one : ∀ ⦃i⦄, Priv G D d i → i = t) (qt : G.Adj q t) :
    False := by
  obtain ⟨he, same, _⟩ := H.toBest.flip W hd ht one
  let E := insert t (D.erase d)
  have vn : v ∈ E := mem_insert_of_mem (mem_erase.mpr ⟨nd.symm, H.mem⟩)
  have tn : t ≠ v := fun eq => ht.out H.ind hd (eq.symm ▸ H.mem)
  have hp := H.act.1
  have tp : ¬ G.Adj t p := fun adj =>
    L.c4 hq.1 qt adj hp.1.symm tn.symm ne tn ne.symm
  have pe : Priv G E v p := by
    refine ⟨hp.1, ?_⟩
    intro i hi ip
    rcases mem_insert.mp hi with rfl|hi
    · exact (tp ip).elim
    exact hp.2 (mem_erase.mp hi).2 ip
  obtain ⟨z, dz, pz⟩ := H.act.2
  have lower := H.least he vn (show Active G E v p from ⟨pe, z, (same z).mpr dz, pz⟩)
  apply (not_lt_of_ge lower)
  apply card_lt_card
  constructor
  · intro j hj
    have hj' := mem_own.mp hj
    refine mem_own.mpr ⟨hj'.1, ?_⟩
    intro i hi ij
    by_cases id : i = d
    · subst i
      exact (L.c5 hj'.1 ij.symm ht.1 qt.symm hq.1.symm).elim
    exact hj'.2 (mem_insert_of_mem (mem_erase.mpr ⟨id, hi⟩)) ij
  · exact fun sub => tn ((mem_own.mp (sub (mem_own.mpr hq))).2 (mem_insert_self _ _) qt.symm)

lemma Sparse.unique (L : Sparse G) (ab : G.Adj a b) (cd : G.Adj c d)
    (ad : G.Adj a d) (cb : G.Adj c b) (ac : a ≠ c) : b = d := by
  by_contra bd
  exact L.c4 ab cb.symm cd ad.symm ac bd ac.symm (Ne.symm bd)

lemma Critical.keep (H : Critical G D v p) (L : Sparse G) (W : WellVeCovered G)
    (hq : Priv G D v q) (ne : q ≠ p) {X : Finset V}
    (dark : ∀ ⦃z⦄, z ∈ X → Dark G D z)
    (fromX : ∀ ⦃z⦄, z ∈ X → ∃ i, Priv G D v i ∧ i ≠ q ∧ G.Adj i z)
    (small : X.card < (own G D v).card) (hd : d ∈ D) (nd : d ≠ v) :
    ∃ t, Priv G D d t ∧ ¬ Hit G (insert q X) t := by
  by_contra! h
  have typ : ∀ ⦃t⦄, Priv G D d t → Hit G X t := by
    intro t ht
    obtain ⟨i, hi, it⟩ := h t ht
    rcases mem_insert.mp hi with rfl|hi
    · exfalso
      apply H.no_single L W hq ne hd nd ht _ it
      intro j hj
      obtain ⟨k, hk, kj⟩ := h j hj
      rcases mem_insert.mp hk with rfl|hk
      · exact L.unique hj.1 it ht.1 kj (fun e => hq.out H.ind H.mem (e ▸ hd))
      obtain ⟨l, hl, -, lk⟩ := fromX hk
      exact (L.c7 hq.1 it ht.1.symm hj.1 kj.symm lk.symm hl.1.symm).elim
    exact ⟨_, hi, it⟩
  have : Nonempty V := ⟨v⟩
  have hits : ∀ t ∈ own G D d, ∃ z, z ∈ X ∧ G.Adj z t := fun _ h => typ (mem_own.mp h)
  choose! f hf af using hits
  have upper : (own G D d).card ≤ X.card := by
    apply card_le_card_of_injOn f (fun _ h => hf _ h)
    intro i hi j hj eq
    have fi := af i hi
    have fj := af j hj
    rw [← eq] at fj
    exact L.unique (mem_own.mp hi).1 fj (mem_own.mp hj).1 fi
      (fun e => (dark (hf i hi)).1 (e ▸ hd))
  obtain ⟨t, ht⟩ := H.priv hd
  obtain ⟨z, hz, zt⟩ := typ ht
  exact (not_lt_of_ge (H.least H.toBest hd (show Active G D d t from
    ⟨ht, z, dark hz, zt.symm⟩))) (upper.trans_lt small)

lemma Critical.impossible (H : Critical G D v p) (L : Sparse G) (W : WellVeCovered G) :
    False := by
  obtain ⟨q, hq, ne⟩ := H.other W
  let A := univ.filter fun i => Active G D v i ∧ i ≠ q
  have ha : ∀ i ∈ A, ∃ z, Dark G D z ∧ G.Adj i z :=
    fun _ hi => (mem_filter.mp hi).2.1.2
  have : Nonempty V := ⟨v⟩
  choose! f df af using ha
  let X := A.image f
  have dark : ∀ ⦃z⦄, z ∈ X → Dark G D z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact df i hi
  have fromX : ∀ ⦃z⦄, z ∈ X → ∃ i, Priv G D v i ∧ i ≠ q ∧ G.Adj i z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    have hh := (mem_filter.mp hi).2
    exact ⟨i, hh.1.1, hh.2, af _ hi⟩
  have small : X.card < (own G D v).card := by
    refine card_image_le.trans_lt (card_lt_card ⟨?_, ?_⟩)
    · exact fun _ h => mem_own.mpr (mem_filter.mp h).2.1.1
    exact fun sub => (mem_filter.mp (sub (mem_own.mpr hq))).2.2 rfl
  have pos : 0 < X.card := card_pos.mpr
    ⟨f p, mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, H.act, ne.symm⟩)⟩
  let Y := insert q X
  have avoid : ∀ ⦃z i⦄, z ∈ X → Priv G D v i → G.Adj z i → i ≠ q := by
    intro z i hz hi zi
    obtain ⟨j, hj, nj, jz⟩ := fromX hz
    rwa [L.unique hi.1 jz.symm hj.1 zi (fun e => (dark hz).1 (e ▸ H.mem))]
  have iy : Indep G Y := by
    rintro i hii ⟨j, hj, ji⟩
    rcases mem_insert.mp hii with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
    · exact ji.ne rfl
    · exact avoid hj hq ji rfl
    · exact avoid hi hq ji.symm rfl
    · exact H.cov.sep ji (dark hj) (dark hi)
  have out : ∀ ⦃i⦄, i ∈ Y → i ∉ D := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hq.out H.ind H.mem
    exact (dark hi).1
  let E := D.erase v ∪ Y
  have sub : D.erase v ⊆ E := subset_union_left
  have inc : Y ⊆ E := subset_union_right
  have qe : q ∈ E := inc (mem_insert_self _ _)
  have ie : Indep G E := by
    refine Indep.add (fun _ h k => H.ind (mem_erase.mp h).2 (k.mono (erase_subset _ _))) iy ?_
    rintro i hi ⟨j, hj, ji⟩
    rcases mem_insert.mp hi with rfl|hi
    · exact (mem_erase.mp hj).1 (hq.2 (mem_erase.mp hj).2 ji)
    exact (dark hi).2 ⟨j, (mem_erase.mp hj).2, ji⟩
  have freed : ∀ ⦃i⦄, Dark G E i → ¬Dark G D i → Priv G D v i ∧ ¬Active G D v i := by
    intro i di lit'
    have ni : i ∉ D := by
      intro hi
      by_cases e : i = v
      · subst i; exact di.2 ⟨_, qe, hq.1.symm⟩
      exact di.1 (sub (mem_erase.mpr ⟨e, hi⟩))
    have hit : Hit G D i := Classical.byContradiction fun nh => lit' ⟨ni, nh⟩
    refine ⟨lost_hit sub hit di.2, fun act => ?_⟩
    have ai : i ∈ A := mem_filter.mpr ⟨mem_univ _, act, fun eq => di.1 (eq.symm ▸ qe)⟩
    exact di.2 ⟨_, inc (mem_insert_of_mem (mem_image_of_mem _ ai)), (af i ai).symm⟩
  have ce : Covers G E := by
    apply cover_of_dark
    intro i j ij di dj
    by_cases oi : Dark G D i <;> by_cases oj : Dark G D j
    · exact H.cov.sep ij oi oj
    · exact (freed dj oj).2 ⟨(freed dj oj).1, i, oi, ij.symm⟩
    · exact (freed di oi).2 ⟨(freed di oi).1, j, oj, ij⟩
    exact L.c3 (freed di oi).1.1 ij (freed dj oj).1.1.symm
  have ge : Good G E := by
    refine ⟨ie, ce, ?_⟩
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨t, ht, no⟩ := H.keep L W hq ne dark fromX small (mem_erase.mp hi).2
        (mem_erase.mp hi).1
      refine ⟨t, ht.1, ?_⟩
      intro j hj jt
      rcases mem_union.mp hj with hj|hj
      · exact ht.2 (mem_erase.mp hj).2 jt
      exact (no ⟨_, hj, jt⟩).elim
    rcases mem_insert.mp hi with rfl|hi
    · refine ⟨v, hq.1.symm, ?_⟩
      intro j hj jv
      rcases mem_union.mp hj with hj|hj
      · exact (H.ind H.mem ⟨_, (mem_erase.mp hj).2, jv⟩).elim
      rcases mem_insert.mp hj with eq|hj
      · exact eq
      exact ((dark hj).2 ⟨_, H.mem, jv.symm⟩).elim
    obtain ⟨j, hj, nj, ji⟩ := fromX hi
    refine ⟨j, ji.symm, ?_⟩
    intro k hk kj
    rcases mem_union.mp hk with hk|hk
    · exact ((mem_erase.mp hk).1 (hj.2 (mem_erase.mp hk).2 kj)).elim
    rcases mem_insert.mp hk with rfl|hk
    · exact (L.c3 hq.1 kj hj.1.symm).elim
    obtain ⟨l, hl, -, lk⟩ := fromX hk
    have eq := L.unique hj.1 lk.symm hl.1 kj (fun e => (dark hk).1 (e ▸ H.mem))
    subst l
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hk
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
    have sj := L.unique (mem_filter.mp hs).2.1.1.1 kj hj.1 (af _ hs).symm
      (fun e => (df _ hs).1 (e ▸ H.mem))
    have rj := L.unique (mem_filter.mp hr).2.1.1.1 ji.symm hj.1 (af _ hr).symm
      (fun e => (df _ hr).1 (e ▸ H.mem))
    rw [sj, rj]
  have eq := W H.ind H.toGood.minimal ge.ind ge.minimal
  have dis : Disjoint (D.erase v) Y :=
    disjoint_left.mpr fun _ h k => out k (mem_erase.mp h).2
  have qx : q ∉ X := fun k => (dark k).2 ⟨v, H.mem, hq.1⟩
  dsimp [E] at eq
  rw [card_union_of_disjoint dis, show Y = insert q X from rfl, card_insert_of_notMem qx] at eq
  have := card_erase_add_one H.mem
  omega

lemma Best.inactive (H : Best G D) (L : Sparse G) (W : WellVeCovered G) (hv : v ∈ D)
    (hp : Active G D v p) : False := by
  let F := univ.filter (fun r : Finset V × V × V =>
    Best G r.1 ∧ r.2.1 ∈ r.1 ∧ Active G r.1 r.2.1 r.2.2)
  have he : (D, v, p) ∈ F := mem_filter.mpr ⟨mem_univ _, H, hv, hp⟩
  obtain ⟨⟨E,i,j⟩, h, m⟩ := exists_min_image F (fun r => (own G r.1 r.2.1).card)
    ⟨_, he⟩
  obtain ⟨b, hi, hj⟩ := (mem_filter.mp h).2
  exact Critical.impossible (G := G) (D := E) (v := i) (p := j)
    ⟨b, hi, hj, fun S x y bs hx hy => m (S,x,y) (mem_filter.mpr ⟨mem_univ _, bs, hx, hy⟩)⟩ L W

/-- Merge all centers hitting the same vertex. -/
lemma Best.unique (H : Best G D) (L : Sparse G) (W : WellVeCovered G)
    (ha : a ∈ D) (hb : b ∈ D) (ax : G.Adj a x) (bx : G.Adj b x) : a = b := by
  by_contra ne
  let U := D.filter (fun i => G.Adj i x)
  let E := insert x (D \ U)
  have ex : x ∈ E := mem_insert_self _ _
  have avoid : ∀ ⦃i⦄, i ∈ D \ U → ¬ G.Adj i x :=
    fun _ hi ix => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, ix⟩)
  have ie : Indep G E := by
    rintro i hii ⟨j, hj, ji⟩
    rcases mem_insert.mp hii with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
    · exact ji.ne rfl
    · exact avoid hj ji
    · exact avoid hi ji.symm
    exact H.ind (mem_sdiff.mp hi).1 ⟨_, (mem_sdiff.mp hj).1, ji⟩
  have loss : ∀ ⦃i⦄, Dark G E i → ¬Dark G D i → ∃ d ∈ D, G.Adj d x ∧ Priv G D d i := by
    intro i di lit'
    have ni : i ≠ x := fun e => di.1 (e.symm ▸ ex)
    have nd : i ∉ D := by
      intro hi
      apply di.1
      apply mem_insert_of_mem
      exact mem_sdiff.mpr ⟨hi, fun h => di.2 ⟨_, ex, (mem_filter.mp h).2.symm⟩⟩
    have ux : ∀ ⦃j⦄, j ∈ D → G.Adj j i → G.Adj j x := by
      intro j hj ji
      by_contra no
      exact di.2 ⟨j, mem_insert_of_mem (mem_sdiff.mpr ⟨hj, fun h => no (mem_filter.mp h).2⟩), ji⟩
    have hit : Hit G D i := Classical.byContradiction fun nh => lit' ⟨nd, nh⟩
    obtain ⟨d, hd, id'⟩ := hit
    exact ⟨_, hd, ux hd id', id', fun j hj ji =>
      L.unique ji.symm (ux hd id').symm id'.symm (ux hj ji).symm ni⟩
  have ce : Covers G E := by
    apply cover_of_dark
    intro i j ij di dj
    by_cases oi : Dark G D i
    · by_cases oj : Dark G D j
      · exact H.cov.sep ij oi oj
      obtain ⟨d, hd, -, hp⟩ := loss dj oj
      exact H.inactive L W hd (p := j) ⟨hp, i, oi, ij.symm⟩
    obtain ⟨d, hd, dx, hp⟩ := loss di oi
    by_cases oj : Dark G D j
    · exact H.inactive L W hd (p := i) ⟨hp, j, oj, ij⟩
    obtain ⟨e, -, ex', hp'⟩ := loss dj oj
    exact L.c5 dx ex'.symm hp'.1 ij.symm hp.1.symm
  have lower := H.toGood.bound W ie ce
  have upper : E.card ≤ (D \ U).card + 1 := card_insert_le _ _
  have size := card_sdiff_add_card_eq_card (show U ⊆ D from filter_subset _ _)
  have big : 1 < U.card := one_lt_card.mpr
    ⟨a, mem_filter.mpr ⟨ha,ax⟩, b, mem_filter.mpr ⟨hb,bx⟩, ne⟩
  omega

structure Code (G : SimpleGraph V) (D : Finset V) : Prop extends Good G D where
  dom : ∀ ⦃i⦄, i ∉ D → Hit G D i
  unique : ∀ ⦃a b i⦄, a ∈ D → b ∈ D → G.Adj a i → G.Adj b i → a = b

lemma Best.code (H : Best G D) (L : Sparse G) (W : WellVeCovered G) : Code G D := by
  refine ⟨H.toGood, ?_, fun _ _ _ => H.unique L W⟩
  intro i hi
  by_contra no
  obtain ⟨j, ij, -⟩ := L.two i i
  obtain ⟨v, hv, vj⟩ := (H.cov ij).resolve_left no
  exact H.inactive L W hv (p := j)
    ⟨⟨vj, fun _ h h' => H.unique L W h hv h' vj⟩, i, ⟨hi,no⟩, ij.symm⟩

lemma Good.toCode (H : Good G D) (L : Sparse G) (W : WellVeCovered G) {E : Finset V}
    (hi : Indep G E) (dom : ∀ ⦃i⦄, i ∉ E → Hit G E i)
    (le : E.card ≤ D.card) : Code G E := by
  have no : ∀ i, ¬Dark G E i := fun _ h => h.2 (dom h.1)
  have hc : Covers G E := cover_of_dark fun _ _ _ h _ => no _ h
  have eq : lit G E = univ := eq_univ_of_forall (fun i => mem_lit.mpr (no i))
  refine Best.code ⟨H.of_le W hi hc le, ?_⟩ L W
  intro A _
  rw [eq]
  exact card_le_univ _

/-! ## Geometry and exchanges on the stars of a code -/

/-- The link from center d to center e has ports a and x. -/
structure Link (G : SimpleGraph V) (d e a x : V) : Prop where
  left : G.Adj d a
  edge : G.Adj a x
  right : G.Adj e x

def Low (G : SimpleGraph V) (d : V) : Prop :=
  ∀ ⦃i j⦄, G.Adj d i → G.Adj d j → i ≠ j → ∀ ⦃k⦄, G.Adj d k → k = i ∨ k = j

lemma low_of_pair (cover : ∀ ⦃k⦄, G.Adj d k → k = a ∨ k = b) : Low G d := by
  intro i j hi hj ne k hk
  have := cover hi
  have := cover hj
  have := cover hk
  grind

lemma Sparse.third (_L : Sparse G) (high : ¬ Low G d) (a b : V) :
    ∃ t, G.Adj d t ∧ t ≠ a ∧ t ≠ b := by
  by_contra! h
  exact high (low_of_pair (a := a) (b := b) fun k hk => or_iff_not_imp_left.mpr (h k hk))

lemma Link.rev (A : Link G d e a x) : Link G e d x a := ⟨A.right,A.edge.symm,A.left⟩

lemma Link.ne (A : Link G d e a x) (L : Sparse G) : d ≠ e := by
  rintro rfl
  exact L.c3 A.left A.edge A.right.symm

lemma Code.out (H : Code G D) (hd : d ∈ D) (da : G.Adj d a) : a ∉ D :=
  fun h => H.ind h ⟨d,hd,da⟩

lemma Code.diff (H : Code G D) (hd : d ∈ D) (he : e ∈ D)
    (ne : d ≠ e) (da : G.Adj d a) (ex : G.Adj e x) : a ≠ x := by
  rintro rfl
  exact ne (H.unique hd he da ex)

lemma Link.only (A : Link G d e a x) (L : Sparse G) (H : Code G D) (hd : d ∈ D)
    (he : e ∈ D) (B : Link G d e b y) : a = b ∧ x = y := by
  have de := A.ne L
  by_cases eq : a = b
  · subst b
    exact ⟨rfl, L.unique A.edge B.right B.edge A.right
      (fun h => H.out hd A.left (h.symm ▸ he))⟩
  have xy : x ≠ y := by
    rintro rfl
    exact eq (L.unique A.left B.edge.symm B.left A.edge.symm
      (fun h => H.out he A.right (h ▸ hd)))
  have dx : d ≠ x := fun h => H.out he A.right (h ▸ hd)
  have ae : a ≠ e := fun h => H.out hd A.left (h.symm ▸ he)
  have eb : e ≠ b := fun h => H.out hd B.left (h ▸ he)
  have yd : y ≠ d := fun h => H.out he B.right (h.symm ▸ hd)
  exact (L.c6 A.left A.edge A.right.symm B.right B.edge.symm B.left.symm
    dx ae xy eb yd (Ne.symm eq)).elim

lemma Code.next (H : Code G D) (L : Sparse G) (hd : d ∈ D) (da : G.Adj d a) :
    ∃ e x, e ∈ D ∧ Link G d e a x := by
  obtain ⟨x, ax, ne⟩ := L.two a d
  have no : x ∉ D := fun h => ne (H.unique h hd ax.symm da)
  obtain ⟨e, he, ex⟩ := H.dom no
  exact ⟨e,x,he,da,ax,ex⟩

structure Corner (G : SimpleGraph V) (D : Finset V) (d e f a b x y : V) : Prop where
  hd : d ∈ D
  he : e ∈ D
  hf : f ∈ D
  A : Link G d e a x
  B : Link G d f b y
  ab : a ≠ b

lemma Code.corner (H : Code G D) (L : Sparse G) (hd : d ∈ D) :
    ∃ e f a b x y, Corner G D d e f a b x y := by
  obtain ⟨a, da, -⟩ := L.two d d
  obtain ⟨b, db, ne⟩ := L.two d a
  obtain ⟨e,x,he,A⟩ := H.next L hd da
  obtain ⟨f,y,hf,B⟩ := H.next L hd db
  exact ⟨e,f,a,b,x,y,hd,he,hf,A,B,ne.symm⟩

namespace Corner
variable (K : Corner G D d e f a b x y)

include K

lemma rev : Corner G D d f e b a y x := ⟨K.hd,K.hf,K.he,K.B,K.A,K.ab.symm⟩

lemma ef (L : Sparse G) (H : Code G D) : e ≠ f := by
  rintro rfl
  exact K.ab (K.A.only L H K.hd K.he K.B).1

lemma away (L : Sparse G) (ft : G.Adj f t) : ¬G.Adj x t :=
  fun xt => L.c7 K.A.left K.A.edge xt ft.symm K.B.right K.B.edge.symm K.B.left.symm

lemma size (L : Sparse G) (H : Code G D) : (D \ {d,e,f}).card + 3 = D.card := by
  have sub : ({d,e,f} : Finset V) ⊆ D := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact K.hd
    · exact K.he
    exact K.hf
  have z := card_sdiff_add_card_eq_card sub
  have eq : ({d,e,f} : Finset V).card = 3 := by
    simp [K.A.ne L, K.B.ne L, K.ef L H]
  rwa [eq] at z

end Corner

/-- Swap out a set R of centers in favor of ports X in their stars. -/
noncomputable def swap (D R X : Finset V) := D \ R ∪ X

variable {R X : Finset V}

lemma Code.clear (H : Code G D) (hd : d ∈ D) (dr : d ∈ R) (da : G.Adj d a) :
    ¬ Hit G (D \ R) a := by
  rintro ⟨i, hi, ia⟩
  exact (mem_sdiff.mp hi).2 ((H.unique hd (mem_sdiff.mp hi).1 da ia) ▸ dr)

lemma Code.swap_ind (H : Code G D) (ix : Indep G X)
    (place : ∀ ⦃i⦄, i ∈ X → ∃ d ∈ D, d ∈ R ∧ G.Adj d i) : Indep G (swap D R X) := by
  refine Indep.add (fun _ h k => H.ind (mem_sdiff.mp h).1 (k.mono sdiff_subset)) ix ?_
  intro i hi
  obtain ⟨d, hd, dr, di⟩ := place hi
  exact H.clear hd dr di

lemma Code.swap_dark (H : Code G D) (di : Dark G (swap D R X) x) :
    x ∈ R ∨ ∃ i ∈ R, G.Adj i x := by
  by_cases hx : x ∈ D
  · left
    by_contra no
    exact di.1 (mem_union_left _ (mem_sdiff.mpr ⟨hx,no⟩))
  obtain ⟨i, hi, ix⟩ := H.dom hx
  right
  refine ⟨i,?_,ix⟩
  by_contra no
  exact di.2 ⟨i,mem_union_left _ (mem_sdiff.mpr ⟨hi,no⟩),ix⟩

lemma Dark.avoid {i : V} (di : Dark G (swap D R X) x) (hi : i ∈ X) : ¬ G.Adj i x :=
  fun adj => di.2 ⟨_,mem_union_right _ hi,adj⟩

lemma Corner.close (K : Corner G D d e f a b x y) (L : Sparse G) (H : Code G D)
    (W : WellVeCovered G) (low : Low G d) : ∃ z t, Link G e f z t := by
  by_contra no
  let R : Finset V := {d,e,f}
  let X : Finset V := {x,y}
  have xx : x ∈ X := by simp [X]
  have yy : y ∈ X := by simp [X]
  have nxy := K.away L K.B.right
  have ix : Indep G X := by
    rintro i hi ⟨j,hj,ji⟩
    simp only [X, mem_insert, mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact ji.ne rfl
    · exact nxy ji.symm
    · exact nxy ji
    exact ji.ne rfl
  have ie : Indep G (swap D R X) := by
    apply H.swap_ind ix
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨e,K.he,by simp [R],K.A.right⟩
    obtain rfl := mem_singleton.mp hi
    exact ⟨f,K.hf,by simp [R],K.B.right⟩
  have aux : ∀ ⦃i⦄, Dark G (swap D R X) i → i = d ∨ G.Adj e i ∨ G.Adj f i := by
    intro i di
    rcases H.swap_dark di with hi|⟨j,hj,ji⟩
    · simp only [R,mem_insert,mem_singleton] at hi
      rcases hi with h|rfl|rfl
      · exact Or.inl h
      · exact (di.avoid xx K.A.right.symm).elim
      exact (di.avoid yy K.B.right.symm).elim
    simp only [R,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · rcases low K.A.left K.B.left K.ab ji with rfl|rfl
      · exact (di.avoid xx K.A.edge.symm).elim
      exact (di.avoid yy K.B.edge.symm).elim
    · exact Or.inr (Or.inl ji)
    exact Or.inr (Or.inr ji)
  have ce : Covers G (swap D R X) := by
    apply cover_of_dark
    intro i j ij di dj
    have nd : ∀ k, Dark G (swap D R X) k → ¬ G.Adj d k := by
      intro k dk dk'
      rcases low K.A.left K.B.left K.ab dk' with rfl|rfl
      · exact dk.avoid xx K.A.edge.symm
      exact dk.avoid yy K.B.edge.symm
    have ni : i ≠ d := by rintro rfl; exact nd _ dj ij
    have nj : j ≠ d := by rintro rfl; exact nd _ di ij.symm
    rcases (aux di).resolve_left ni with ei|fi <;> rcases (aux dj).resolve_left nj with ej|fj
    · exact L.c3 ei ij ej.symm
    · exact no ⟨_,_,ei,ij,fj⟩
    · exact no ⟨_,_,ej,ij.symm,fi⟩
    exact L.c3 fi ij fj.symm
  have lb := H.toGood.bound W ie ce
  have ub : (swap D R X).card ≤ (D \ R).card + X.card := card_union_le _ _
  have small : X.card ≤ 2 := by simpa [X] using card_insert_le x ({y} : Finset V)
  have size : (D \ R).card + 3 = D.card := K.size L H
  omega

/-- A low center h connecting two ports i and j of other blocks. -/
structure Bridge (G : SimpleGraph V) (D : Finset V) (h i j u v : V) : Prop where
  mem : h ∈ D
  low : Low G h
  left : G.Adj h u
  right : G.Adj h v
  apart : u ≠ v
  iu : G.Adj i u
  jv : G.Adj j v

def Attack (G : SimpleGraph V) (a z i : V) : Prop :=
  G.Adj a i ∨ G.Adj z i

lemma Link.few (A : Link G d e a x) (L : Sparse G) (H : Code G D)
    (hd : d ∈ D) (he : e ∈ D) (ez : G.Adj e z) (hh : h ∈ D)
    (hu : G.Adj h u) (hv : G.Adj h v) (au : Attack G a z u) (av : Attack G a z v) :
    u = v := by
  rcases au with au|zu <;> rcases av with av|zv
  · exact L.unique hu av hv au (fun eq => H.out hd A.left (eq ▸ hh))
  · exact (L.c7 A.edge A.right.symm ez zv hv.symm hu au.symm).elim
  · exact (L.c7 A.edge A.right.symm ez zu hu.symm hv av.symm).elim
  · exact L.unique hu zv hv zu (fun eq => H.out he ez (eq ▸ hh))

lemma Corner.block (K : Corner G D d e f a b x y) (L : Sparse G) (H : Code G D)
    (ez : G.Adj e z) (ft : G.Adj f t) (hh : h ∈ D)
    (hit : ∀ ⦃i⦄, G.Adj h i → Hit G {a,b,z,t} i) :
    Low G h ∧ ∃ i j u v, (i = a ∨ i = z) ∧ (j = b ∨ j = t) ∧ Bridge G D h i j u v := by
  have typ : ∀ ⦃i⦄, G.Adj h i → Attack G a z i ∨ Attack G b t i := by
    intro i hi
    obtain ⟨k,hk,ki⟩ := hit hi
    simp only [mem_insert, mem_singleton] at hk
    unfold Attack
    grind
  have one := fun {i j} (hi : G.Adj h i) (hj : G.Adj h j) =>
    K.A.few L H K.hd K.he ez hh hi hj
  have two := fun {i j} (hi : G.Adj h i) (hj : G.Adj h j) =>
    K.B.few L H K.hd K.hf ft hh hi hj
  obtain ⟨r, hr, -⟩ := L.two h h
  obtain ⟨s, hs, ne⟩ := L.two h r
  have ex : ∃ u v, G.Adj h u ∧ G.Adj h v ∧ u ≠ v ∧ Attack G a z u ∧ Attack G b t v := by
    rcases typ hr with ar|br <;> rcases typ hs with as'|bs
    · exact (ne (one hs hr as' ar)).elim
    · exact ⟨_,_,hr,hs,ne.symm,ar,bs⟩
    · exact ⟨_,_,hs,hr,ne,as',br⟩
    exact (ne (two hs hr bs br)).elim
  obtain ⟨u,v,hu,hv,uv,au,bv⟩ := ex
  have lo : Low G h := by
    refine low_of_pair (a := u) (b := v) ?_
    intro k hk
    exact (typ hk).imp (fun ak => one hk hu ak au) (fun bk => two hk hv bk bv)
  have pick : ∀ {i j k}, Attack G i j k → ∃ p, (p = i ∨ p = j) ∧ G.Adj p k := by
    rintro i j k (ik|jk)
    · exact ⟨_,Or.inl rfl,ik⟩
    exact ⟨_,Or.inr rfl,jk⟩
  obtain ⟨i,hi,iu⟩ := pick au
  obtain ⟨j,hj,jv⟩ := pick bv
  exact ⟨lo,i,j,u,v,hi,hj,hh,lo,hu,hv,uv,iu,jv⟩

lemma Corner.side (K : Corner G D d e f a b x y) (L : Sparse G) (H : Code G D)
    (ez : G.Adj e z) (ft : G.Adj f t) (zx : z ≠ x) :
    ¬ G.Adj a z ∧ ¬ G.Adj b z ∧
    (∀ i, i = a ∨ i = b ∨ i = z ∨ i = t → G.Adj i x → i = a) ∧
    (∀ i, i = a ∨ i = b ∨ i = z ∨ i = t → G.Adj i e → i = z) := by
  refine ⟨fun az => zx (K.A.only L H K.hd K.he ⟨K.A.left,az,ez⟩).2.symm,
    fun bz => K.ab (K.A.only L H K.hd K.he ⟨K.B.left,bz,ez⟩).1, ?_, ?_⟩
  · rintro i (rfl|rfl|rfl|rfl) ix
    · rfl
    · exact (K.ab (K.A.only L H K.hd K.he ⟨K.B.left,ix,K.A.right⟩).1).elim
    · exact (L.c3 ez ix K.A.right.symm).elim
    exact (K.away L ft ix.symm).elim
  · rintro i (rfl|rfl|rfl|rfl) ie
    · exact (K.A.ne L (H.unique K.hd K.he K.A.left ie.symm)).elim
    · exact (K.A.ne L (H.unique K.hd K.he K.B.left ie.symm)).elim
    · rfl
    exact (K.ef L H (H.unique K.he K.hf ie.symm ft)).elim

/-- An oversized exchange. The four ports have private neighbors x,y,e,f.
Thus some surviving center must lose all its private neighbors. -/
lemma Corner.big (K : Corner G D d e f a b x y) (L : Sparse G) (H : Code G D)
    (W : WellVeCovered G) (ez : G.Adj e z) (ft : G.Adj f t) (zx : z ≠ x) (ty : t ≠ y)
    (nt : ¬ G.Adj z t) (cross : ∀ ⦃i j⦄, Link G e f i j → i = z ∨ j = t) :
    ∃ h ∈ D \ {d,e,f}, Low G h ∧ ∃ i j u v,
      (i = a ∨ i = z) ∧ (j = b ∨ j = t) ∧ Bridge G D h i j u v := by
  let R : Finset V := {d,e,f}
  let T : Finset V := {a,b,z,t}
  let E := swap D R T
  have dr : d ∈ R := by simp [R]
  have er : e ∈ R := by simp [R]
  have fr : f ∈ R := by simp [R]
  have at' : a ∈ T := by simp [T]
  have bt : b ∈ T := by simp [T]
  have zt : z ∈ T := by simp [T]
  have tt : t ∈ T := by simp [T]
  have place : ∀ ⦃i⦄, i ∈ T → ∃ k ∈ D, k ∈ R ∧ G.Adj k i := by
    intro i hi
    simp only [T, mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨_,K.hd,dr,K.A.left⟩
    · exact ⟨_,K.hd,dr,K.B.left⟩
    · exact ⟨_,K.he,er,ez⟩
    exact ⟨_,K.hf,fr,ft⟩
  obtain ⟨az,bz,px,pe⟩ := K.side L H ez ft zx
  obtain ⟨bn,an,py,pf⟩ := K.rev.side L H ft ez ty
  have ie : Indep G E := by
    refine H.swap_ind ?_ place
    rintro i hi ⟨j,hj,ji⟩
    have na : ¬ G.Adj a b := fun ab => L.c3 K.A.left ab K.B.left.symm
    have := ji.ne
    have := ji.symm
    simp only [T,mem_insert,mem_singleton] at hi hj
    grind
  have ce : Covers G E := by
    have aux : ∀ ⦃i⦄, Dark G E i → G.Adj d i ∨ G.Adj e i ∨ G.Adj f i := by
      intro i di
      rcases H.swap_dark di with hi|⟨j,hj,ji⟩
      · simp only [R,mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl|rfl
        · exact (di.avoid at' K.A.left.symm).elim
        · exact (di.avoid zt ez.symm).elim
        exact (di.avoid tt ft.symm).elim
      simp only [R,mem_insert,mem_singleton] at hj
      grind
    have left : ∀ ⦃i j⦄, G.Adj i j → Dark G E i → Dark G E j → ¬ G.Adj d i := by
      intro i j ij di dj di'
      rcases aux dj with dj'|ej|fj
      · exact L.c3 di' ij dj'.symm
      · have := (K.A.only L H K.hd K.he ⟨di',ij,ej⟩).1
        exact di.1 (mem_union_right _ (this ▸ at'))
      have := (K.B.only L H K.hd K.hf ⟨di',ij,fj⟩).1
      exact di.1 (mem_union_right _ (this ▸ bt))
    have no : ∀ ⦃i j⦄, G.Adj i j → Dark G E i → Dark G E j → G.Adj e i → G.Adj f j → False := by
      intro i j ij di dj ei fj
      rcases cross ⟨ei,ij,fj⟩ with rfl|rfl
      · exact di.1 (mem_union_right _ zt)
      exact dj.1 (mem_union_right _ tt)
    apply cover_of_dark
    intro i j ij di dj
    rcases (aux di).resolve_left (left ij di dj) with ei|fi <;>
      rcases (aux dj).resolve_left (left ij.symm dj di) with ej|fj
    · exact L.c3 ei ij ej.symm
    · exact no ij di dj ei fj
    · exact no ij.symm dj di ej fi
    exact L.c3 fi ij fj.symm
  by_contra fail
  have surv : ∀ ⦃h⦄, h ∈ D \ R → ∃ i, G.Adj h i ∧ ¬ Hit G T i := by
    intro h hh
    by_contra! no
    exact fail ⟨h,hh,K.block L H ez ft (mem_sdiff.mp hh).1 (fun _ => no _)⟩
  have good : Good G E := by
    refine ⟨ie,ce,?_⟩
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨j,ij,no⟩ := surv hi
      refine ⟨j,ij,?_⟩
      intro k hk kj
      rcases mem_union.mp hk with hk|hk
      · exact H.unique (mem_sdiff.mp hk).1 (mem_sdiff.mp hi).1 kj ij
      exact (no ⟨_,hk,kj⟩).elim
    have help : ∀ ⦃j⦄, G.Adj i j → ¬ Hit G (D \ R) j →
        (∀ k ∈ T, G.Adj k j → k = i) → ∃ j, Priv G E i j := by
      intro j ij miss alone
      refine ⟨j,ij,?_⟩
      intro k hk kj
      rcases mem_union.mp hk with hk|hk
      · exact (miss ⟨_,hk,kj⟩).elim
      exact alone k hk kj
    have clear : ∀ ⦃j⦄, j ∈ D → ¬ Hit G (D \ R) j :=
      fun _ h hh => H.ind h (hh.mono sdiff_subset)
    simp only [T,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact help K.A.edge (H.clear K.he er K.A.right)
        (fun _ hk => px _ (by simpa [T] using hk))
    · exact help K.B.edge (H.clear K.hf fr K.B.right)
        (fun _ hk => py _ (by simpa [T,or_comm,or_left_comm,or_assoc] using hk))
    · exact help ez.symm (clear K.he) (fun _ hk => pe _ (by simpa [T] using hk))
    exact help ft.symm (clear K.hf) (fun _ hk => pf _
      (by simpa [T,or_comm,or_left_comm,or_assoc] using hk))
  have eq := W H.ind H.toGood.minimal ie good.minimal
  have dis : Disjoint (D \ R) T := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    obtain ⟨k,hk,-,ki⟩ := place ht
    exact H.out hk ki (mem_sdiff.mp hi).1
  have size : (D \ R).card + 3 = D.card := K.size L H
  have n : T.card = 4 := by
    simp [T, K.ab, H.diff K.hd K.he (K.A.ne L) K.A.left ez,
      H.diff K.hd K.hf (K.B.ne L) K.A.left ft, H.diff K.hd K.he (K.A.ne L) K.B.left ez,
      H.diff K.hd K.hf (K.B.ne L) K.B.left ft, H.diff K.he K.hf (K.ef L H) ez ft]
  change D.card = (D \ R ∪ T).card at eq
  rw [card_union_of_disjoint dis,n] at eq
  omega

structure Tri (G : SimpleGraph V) (D : Finset V) (d e f a b x y z w : V) : Prop
    extends Corner G D d e f a b x y where
  C : Link G e f z w

namespace Tri
variable (P : Tri G D d e f a b x y z w)
include P

lemma zx (L : Sparse G) : z ≠ x := fun eq =>
  P.toCorner.away L P.C.right (eq ▸ P.C.edge)

lemma rev : Tri G D d f e b a y x w z := ⟨P.toCorner.rev,P.C.rev⟩

lemma turn (L : Sparse G) : Tri G D e d f x z a w b y :=
  ⟨⟨P.he,P.hd,P.hf,P.A.rev,P.C,(P.zx L).symm⟩,P.B⟩

lemma extra (L : Sparse G) (H : Code G D) (W : WellVeCovered G)
    (ft : G.Adj f t) (ty : t ≠ y) (tw : t ≠ w) :
    ∃ h u v, Bridge G D h a t u v ∨ Bridge G D h z b u v := by
  have nt : ¬ G.Adj z t := fun zt =>
    tw (P.C.only L H P.he P.hf ⟨P.C.left,zt,ft⟩).2.symm
  have cover : ∀ ⦃i j⦄, Link G e f i j → i = z ∨ j = t :=
    fun _ _ lk => Or.inl (P.C.only L H P.he P.hf lk).1.symm
  obtain ⟨h,hh,_,i,j,u,v,hi,hj,M⟩ := P.toCorner.big L H W P.C.left ft (P.zx L) ty nt cover
  refine ⟨h,u,v,?_⟩
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · have l1 := Link.mk P.A.left M.iu M.left
    exact (P.ab (l1.only L H P.hd M.mem ⟨P.B.left,M.jv,M.right⟩).1).elim
  · exact Or.inl M
  · exact Or.inr M
  exact (L.c7 P.C.edge P.C.right.symm ft M.jv M.right.symm M.left M.iu.symm).elim

end Tri

lemma Code.has_low (H : Code G D) (L : Sparse G) (W : WellVeCovered G) (hd : d ∈ D) :
    ∃ h ∈ D, Low G h := by
  obtain ⟨e,f,a,b,x,y,K⟩ := H.corner L hd
  by_contra! high
  by_cases cross : ∃ z w, Link G e f z w
  · obtain ⟨z,w,C⟩ := cross
    have P : Tri G D d e f a b x y z w := ⟨K,C⟩
    obtain ⟨t,ft,ty,tw⟩ := L.third (high f K.hf) y w
    obtain ⟨h,u,v,M|M⟩ := P.extra L H W ft ty tw
    · exact high h M.mem M.low
    exact high h M.mem M.low
  obtain ⟨z,ez,zx⟩ := L.two e x
  obtain ⟨t,ft,ty⟩ := L.two f y
  obtain ⟨h,hh,low,-⟩ := K.big L H W ez ft zx ty (fun zt => cross ⟨z,t,ez,zt,ft⟩)
    (fun i j C => (cross ⟨i,j,C⟩).elim)
  exact high h (mem_sdiff.mp hh).1 low

/-- A low center forces a triangle; the exchange then forces a low pair. -/
lemma Code.pair (H : Code G D) (L : Sparse G) (W : WellVeCovered G) (hd : d ∈ D)
    (ld : Low G d) :
    ∃ e f a b x y z w, Tri G D d e f a b x y z w ∧ Low G e := by
  obtain ⟨e,f,a,b,x,y,K⟩ := H.corner L hd
  obtain ⟨z,w,C⟩ := K.close L H W ld
  have P : Tri G D d e f a b x y z w := ⟨K,C⟩
  by_cases lf : Low G f
  · exact ⟨_,_,_,_,_,_,_,_,P.rev,lf⟩
  obtain ⟨t,ft,ty,tw⟩ := L.third lf y w
  obtain ⟨h,u,v,M|M⟩ := P.extra L H W ft ty tw
  · exact ⟨h,f,a,b,u,y,v,t,⟨⟨hd,M.mem,K.hf,⟨K.A.left,M.iu,M.left⟩,K.B,K.ab⟩,
      ⟨M.right,M.jv.symm,ft⟩⟩,M.low⟩
  exact ⟨h,e,b,a,v,x,u,z,⟨⟨hd,M.mem,K.he,⟨K.B.left,M.jv,M.right⟩,K.A,K.ab.symm⟩,
      ⟨M.left,M.iu.symm,C.left⟩⟩,M.low⟩

/-! ## Simultaneous rotation -/

/-- Replace all centers that meet X. If X uses at most one port per star
and the rotation dominates, the result must again be a code. -/
lemma Code.rotate (H : Code G D) (L : Sparse G) (W : WellVeCovered G)
    (ix : Indep G X) (out : ∀ ⦃i⦄, i ∈ X → i ∉ D)
    (one : ∀ ⦃d i j⦄, d ∈ D → i ∈ X → j ∈ X → G.Adj d i → G.Adj d j → i = j)
    (fill : ∀ ⦃d i k⦄, d ∈ D → i ∈ X → G.Adj d i → G.Adj d k → k ∉ X → Hit G X k) :
    Code G (D.filter (fun d => ¬ Hit G X d) ∪ X) := by
  let A := D.filter (fun d => ¬ Hit G X d)
  let E := A ∪ X
  have sub : A ⊆ D := filter_subset _ _
  have ie : Indep G E := by
    refine Indep.add (fun _ hi hit => H.ind (sub hi) (hit.mono sub)) ix ?_
    rintro i hi ⟨j,hj,ji⟩
    exact (mem_filter.mp hj).2 ⟨i,hi,ji.symm⟩
  have dom : ∀ ⦃i⦄, i ∉ E → Hit G E i := by
    intro i hi
    have xi : i ∉ X := fun hh => hi (mem_union_right _ hh)
    by_cases id : i ∈ D
    · by_contra miss
      exact hi (mem_union_left _ (mem_filter.mpr ⟨id,fun hx => miss (hx.mono subset_union_right)⟩))
    obtain ⟨j,hj,ji⟩ := H.dom id
    by_cases hit : Hit G X j
    · obtain ⟨k,hk,kj⟩ := hit
      exact (fill hj hk kj.symm ji xi).mono subset_union_right
    exact ⟨_,mem_union_left _ (mem_filter.mpr ⟨hj,hit⟩),ji⟩
  apply H.toGood.toCode L W ie dom
  have small : X.card ≤ (D.filter (Hit G X)).card := by
    by_cases ne : Nonempty V
    · have chooseD : ∀ i ∈ X, ∃ d ∈ D, G.Adj d i := fun _ h => H.dom (out h)
      choose! f hf af using chooseD
      refine card_le_card_of_injOn f (fun i hi => mem_filter.mpr
        ⟨hf i hi, i, hi, (af i hi).symm⟩) ?_
      intro i hi j hj eq
      exact one (hf i hi) hi hj (af i hi) (eq.symm ▸ af j hj)
    have : X = ∅ := eq_empty_iff_forall_notMem.mpr fun i _ => ne ⟨i⟩
    simp [this]
  have ub := card_union_le A X
  have eq : (D.filter (Hit G X)).card + A.card = D.card := card_filter_add_card_filter_not ..
  change (A ∪ X).card ≤ D.card
  omega

def Arm (G : SimpleGraph V) (D : Finset V) (f y a v : V) : Prop :=
  ∃ h u t, G.Adj f t ∧ t ≠ y ∧ Bridge G D h a t u v

lemma Arm.links (M : Arm G D f y a v) (da : G.Adj d a) :
    ∃ h u t, t ≠ y ∧ Bridge G D h a t u v ∧ Link G d h a u ∧ Link G f h t v := by
  obtain ⟨h,u,t,ft,ne,B⟩ := M
  exact ⟨h,u,t,ne,B,⟨da,B.iu,B.left⟩,⟨ft,B.jv,B.right⟩⟩

lemma Arm.centers (M : Arm G D f y a v) (L : Sparse G) (da : G.Adj d a) :
    ∃ h ∈ D, G.Adj h v ∧ h ≠ d ∧ h ≠ f := by
  obtain ⟨h,_,_,_,B,A,C⟩ := M.links da
  exact ⟨h,B.mem,B.right,(A.ne L).symm,(C.ne L).symm⟩

lemma rotate_fan (L : Sparse G) (H : Code G D) (W : WellVeCovered G)
    (hd : d ∈ D) (hf : f ∈ D) (ld : Low G d)
    (da : G.Adj d a) (ab : a ≠ b) (B : Link G d f b y)
    (arms : ∀ ⦃t⦄, G.Adj f t → t ≠ y → ∃ h u v, Bridge G D h a t u v) :
    Low G y := by
  let X := univ.filter (fun i => i = a ∨ i = y ∨ Arm G D f y a i)
  have pick : ∀ ⦃i⦄, i ∈ X ↔ i = a ∨ i = y ∨ Arm G D f y a i :=
    fun _ => by simp [X]
  have xa : a ∈ X := pick.mpr (Or.inl rfl)
  have xy : y ∈ X := pick.mpr (Or.inr (Or.inl rfl))
  have df := B.ne L
  have out : ∀ ⦃i⦄, i ∈ X → i ∉ D := by
    intro i hi
    rcases pick.mp hi with rfl|rfl|m
    · exact H.out hd da
    · exact H.out hf B.right
    obtain ⟨h,mh,hv,-⟩ := m.centers L da
    exact H.out mh hv
  have awayA : ∀ ⦃i⦄, i ∈ X → ¬ G.Adj a i := by
    intro i hi ai
    rcases pick.mp hi with rfl|rfl|m
    · exact ai.ne rfl
    · exact ab.symm (B.only L H hd hf ⟨da,ai,B.right⟩).1
    obtain ⟨h,u,t,_,M,A,_⟩ := m.links da
    exact M.apart (A.only L H hd M.mem ⟨da,ai,M.right⟩).2
  have awayY : ∀ ⦃i⦄, i ∈ X → ¬ G.Adj y i := by
    intro i hi yi
    rcases pick.mp hi with rfl|rfl|m
    · exact awayA xy yi.symm
    · exact yi.ne rfl
    obtain ⟨h,u,t,ty,M,_,C⟩ := m.links da
    exact ty (C.only L H hf M.mem ⟨B.right,yi,M.right⟩).1
  have ix : Indep G X := by
    rintro i hi ⟨j,hj,ji⟩
    rcases pick.mp hi with rfl|rfl|m
    · exact awayA hj ji.symm
    · exact awayY hj ji.symm
    rcases pick.mp hj with rfl|rfl|n
    · exact awayA hi ji
    · exact awayY hi ji
    obtain ⟨_,_,_,_,_,M⟩ := m
    obtain ⟨_,_,_,_,_,N⟩ := n
    exact L.c7 M.iu M.left.symm M.right ji.symm N.right.symm N.left N.iu.symm
  have atD : ∀ ⦃i⦄, i ∈ X → G.Adj d i → i = a := by
    intro i hi di
    rcases pick.mp hi with eq|rfl|m
    · exact eq
    · exact (df (H.unique hd hf di B.right)).elim
    obtain ⟨_,mh,hv,ne,-⟩ := m.centers L da
    exact (ne (H.unique mh hd hv di)).elim
  have atF : ∀ ⦃i⦄, i ∈ X → G.Adj f i → i = y := by
    intro i hi fi
    rcases pick.mp hi with rfl|eq|m
    · exact (df (H.unique hd hf da fi)).elim
    · exact eq
    obtain ⟨_,mh,hv,_,ne⟩ := m.centers L da
    exact (ne (H.unique mh hf hv fi)).elim
  have other : ∀ ⦃r i⦄, r ∈ D → i ∈ X → G.Adj r i → r ≠ d → r ≠ f →
      ∃ u t, t ≠ y ∧ Bridge G D r a t u i ∧ Link G f r t i := by
    intro r i hr hi ri rd rf
    rcases pick.mp hi with rfl|rfl|m
    · exact (rd (H.unique hr hd ri da)).elim
    · exact (rf (H.unique hr hf ri B.right)).elim
    obtain ⟨h,u,t,ne,M,_,C⟩ := m.links da
    have := H.unique hr M.mem ri M.right
    subst h
    exact ⟨u,t,ne,M,C⟩
  have one : ∀ ⦃r i j⦄, r ∈ D → i ∈ X → j ∈ X → G.Adj r i → G.Adj r j → i = j := by
    intro r i j hr hi hj ri rj
    by_cases rd : r = d
    · subst r; exact (atD hi ri).trans (atD hj rj).symm
    by_cases rf : r = f
    · subst r; exact (atF hi ri).trans (atF hj rj).symm
    obtain ⟨_,_,_,_,C⟩ := other hr hi ri rd rf
    obtain ⟨_,_,_,_,C'⟩ := other hr hj rj rd rf
    exact (C.only L H hf hr C').2
  have fill : ∀ ⦃r i k⦄, r ∈ D → i ∈ X → G.Adj r i → G.Adj r k → k ∉ X → Hit G X k := by
    intro r i k hr hi ri rk nk
    by_cases rd : r = d
    · subst r
      rcases ld da B.left ab rk with rfl|rfl
      · exact (nk xa).elim
      exact ⟨_,xy,B.edge.symm⟩
    by_cases rf : r = f
    · subst r
      have ky : k ≠ y := fun e => nk (e.symm ▸ xy)
      obtain ⟨h,u,v,M⟩ := arms rk ky
      exact ⟨v,pick.mpr (Or.inr (Or.inr ⟨h,u,k,rk,ky,M⟩)),M.jv.symm⟩
    obtain ⟨_,_,_,M,_⟩ := other hr hi ri rd rf
    rcases M.low M.left ri M.apart rk with rfl|rfl
    · exact ⟨_,xa,M.iu⟩
    exact (nk hi).elim
  have Q := H.rotate L W ix out one fill
  refine low_of_pair (a := f) (b := b) ?_
  intro k yk
  by_cases kd : k ∈ D
  · exact Or.inl (H.unique kd hf yk.symm B.right)
  obtain ⟨r,hr,rk⟩ := H.dom kd
  have hit : Hit G X r := by
    by_contra no
    have ne := out xy
    exact ne ((Q.unique (mem_union_left _ (mem_filter.mpr ⟨hr,no⟩))
      (mem_union_right _ xy) rk yk) ▸ hr)
  obtain ⟨i,hi,ir⟩ := hit
  right
  by_cases rd : r = d
  · subst r
    exact (B.only L H hd hf ⟨rk,yk.symm,B.right⟩).1.symm
  by_cases rf : r = f
  · subst r; exact (L.c3 rk yk.symm B.right.symm).elim
  obtain ⟨u,t,ty,_,C⟩ := other hr hi ir.symm rd rf
  exact (ty (C.only L H hf hr ⟨B.right,yk,rk⟩).1).elim

def NoTriple (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ ⦃d e f a b x y z w⦄, Tri G D d e f a b x y z w → Low G d → Low G e → Low G f → False

namespace Tri
variable (P : Tri G D d e f a b x y z w)
include P

lemma arms (L : Sparse G) (H : Code G D) (W : WellVeCovered G) (N : NoTriple G D)
    (ld : Low G d) (le : Low G e) (ft : G.Adj f t) (ty : t ≠ y) :
    ∃ h u v, Bridge G D h a t u v := by
  by_cases eq : t = w
  · subst t
    exact ⟨e,x,z,P.he,le,P.A.right,P.C.left,(P.zx L).symm,P.A.edge,P.C.edge.symm⟩
  obtain ⟨h,u,v,M|M⟩ := P.extra L H W ft ty eq
  · exact ⟨_,_,_,M⟩
  have tri : Tri G D d e h a b x v z u :=
    ⟨⟨P.hd,P.he,M.mem,P.A,⟨P.B.left,M.jv,M.right⟩,P.ab⟩,⟨P.C.left,M.iu,M.left⟩⟩
  exact (N tri ld le M.low).elim

lemma port (L : Sparse G) (H : Code G D) (W : WellVeCovered G) (N : NoTriple G D)
    (ld : Low G d) (le : Low G e) : Low G y :=
  rotate_fan L H W P.hd P.hf ld P.A.left P.ab P.B (fun _ => P.arms L H W N ld le)

lemma force (L : Sparse G) (H : Code G D) (W : WellVeCovered G) (N : NoTriple G D)
    (ld : Low G d) (le : Low G e) : False := by
  obtain ⟨t,ft,ty,tw⟩ := L.third (N P ld le) y w
  obtain ⟨h,u,v,M⟩ := P.arms L H W N ld le ft ty
  obtain ⟨g,i,j,Q⟩ := (P.turn L).arms L H W N le ld ft tw
  have tri : Tri G D h d f u v a t b y :=
    ⟨⟨M.mem,P.hd,P.hf,⟨M.left,M.iu.symm,P.A.left⟩,⟨M.right,M.jv.symm,ft⟩,
      M.apart⟩,P.B⟩
  have lt' := tri.port L H W N M.low ld
  have fv : f ≠ v := fun eq => H.out M.mem M.right (eq ▸ P.hf)
  have jv : j = v := (lt' ft.symm M.jv fv Q.jv).resolve_left
    (fun eq => H.out Q.mem Q.right (eq.symm ▸ P.hf))
  subst j
  have gh := H.unique Q.mem M.mem Q.right M.right
  subst g
  have iu := (M.low M.left M.right M.apart Q.left).resolve_right Q.apart
  subst i
  exact L.c3 P.A.edge Q.iu M.iu.symm

lemma last_low (L : Sparse G) (H : Code G D) (W : WellVeCovered G)
    (ld : Low G d) (le : Low G e) (lf : Low G f) : Low G y := by
  apply rotate_fan L H W P.hd P.hf ld P.A.left P.ab P.B
  intro t ft ty
  have := (lf P.C.right P.B.right (P.rev.zx L) ft).resolve_right ty
  subst t
  exact ⟨e,x,z,P.he,le,P.A.right,P.C.left,(P.zx L).symm,P.A.edge,P.C.edge.symm⟩

end Tri

/-! ## An all-low triangle gives a whole component of order nine -/

lemma closed_ring (C : G.Connected) {S : Finset V} (ha : a ∈ S)
    (low : ∀ i ∈ S, Low G i)
    (two : ∀ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, G.Adj i j ∧ G.Adj i k ∧ j ≠ k) :
    S = univ := by
  apply eq_univ_of_forall
  intro i
  have r := (reachable_iff_reflTransGen ..).mp (C.preconnected a i)
  induction r with
  | refl => exact ha
  | @tail j k _ jk hj =>
    obtain ⟨s,hs,t,ht,js,jt,st⟩ := two j hj
    rcases low j hj js jt st jk with rfl|rfl <;> assumption

lemma size_eight (C : G.Connected) (L : Sparse G) (allLow : ∀ i, Low G i) :
    Fintype.card V = 8 := by
  have cyclic : ¬ G.IsAcyclic := fun hc => by
    have := girth_eq_zero.mpr hc
    rw [L.girth] at this
    contradiction
  obtain ⟨a,p,hp,len⟩ := exists_girth_eq_length.mpr cyclic
  rw [L.girth] at len
  cases p
  · simp at len
  rename_i b ab p
  cases p
  · simp at len
  rename_i c bc p
  cases p
  · simp at len
  rename_i d cd p
  cases p
  · simp at len
  rename_i e de p
  cases p
  · simp at len
  rename_i f ef p
  cases p
  · simp at len
  rename_i g fg p
  cases p
  · simp at len
  rename_i h gh p
  cases p
  · simp at len
  rename_i i ha p
  cases p
  case cons => simp at len
  have nd := hp.support_nodup
  simp at nd
  let S : Finset V := [a,b,c,d,e,f,g,h].toFinset
  have sz : S.card = 8 := by
    have hh : ([a,b,c,d,e,f,g,h] : List V).Nodup := by simp; grind (splits := 60)
    exact List.toFinset_card_of_nodup hh
  have eq : S = univ := by
    apply closed_ring C (a := a) (by simp [S]) (fun i _ => allLow i)
    intro k hk
    simp [S] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,by simp [S],_,by simp [S],ha.symm,ab,by grind⟩
    · exact ⟨_,by simp [S],_,by simp [S],ab.symm,bc,by grind⟩
    · exact ⟨_,by simp [S],_,by simp [S],bc.symm,cd,by grind⟩
    · exact ⟨_,by simp [S],_,by simp [S],cd.symm,de,by grind⟩
    · exact ⟨_,by simp [S],_,by simp [S],de.symm,ef,by grind⟩
    · exact ⟨_,by simp [S],_,by simp [S],ef.symm,fg,by grind⟩
    · exact ⟨_,by simp [S],_,by simp [S],fg.symm,gh,by grind⟩
    · exact ⟨_,by simp [S],_,by simp [S],gh.symm,ha,by grind⟩
  simpa [eq] using sz

lemma no_triple (C : G.Connected) (L : Sparse G) (H : Code G D) (W : WellVeCovered G) :
    NoTriple G D := by
  intro d e f a b x y z w P ld le lf
  have ly := P.last_low L H W ld le lf
  have lw := (P.turn L).last_low L H W le ld lf
  have lx := P.rev.last_low L H W ld lf le
  have lz := (P.rev.turn L).last_low L H W lf ld le
  have la := (P.turn L).rev.last_low L H W le lf ld
  have lb := ((P.turn L).rev.turn L).last_low L H W lf le ld
  have de := P.A.ne L
  have df := P.B.ne L
  have ef := P.toCorner.ef L H
  have ab := P.ab
  have zx := P.zx L
  have wy := P.rev.zx L
  have oa := H.out P.hd P.A.left
  have ax := H.diff P.hd P.he de P.A.left P.A.right
  have az := H.diff P.hd P.he de P.A.left P.C.left
  have ay := H.diff P.hd P.hf df P.A.left P.B.right
  have aw := H.diff P.hd P.hf df P.A.left P.C.right
  have ob := H.out P.hd P.B.left
  have bx := H.diff P.hd P.he de P.B.left P.A.right
  have bz := H.diff P.hd P.he de P.B.left P.C.left
  have by' := H.diff P.hd P.hf df P.B.left P.B.right
  have bw := H.diff P.hd P.hf df P.B.left P.C.right
  have ox := H.out P.he P.A.right
  have xy := H.diff P.he P.hf ef P.A.right P.B.right
  have xw := H.diff P.he P.hf ef P.A.right P.C.right
  have oz := H.out P.he P.C.left
  have zy := H.diff P.he P.hf ef P.C.left P.B.right
  have zw := H.diff P.he P.hf ef P.C.left P.C.right
  have oy := H.out P.hf P.B.right
  have ow := H.out P.hf P.C.right
  have hd := P.hd
  have he := P.he
  have hf := P.hf
  let S : Finset V := [d,a,x,e,z,w,f,y,b].toFinset
  have sz : S.card = 9 := by
    have hh : ([d,a,x,e,z,w,f,y,b] : List V).Nodup := by simp; grind (splits := 60)
    exact List.toFinset_card_of_nodup hh
  have low : ∀ i ∈ S, Low G i := by
    intro i hi
    simp [S] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have eq : S = univ := by
    apply closed_ring C (a := d) (by simp [S]) low
    intro k hk
    simp [S] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,by simp [S],_,by simp [S],P.B.left.symm.symm,P.A.left,by grind⟩
    · exact ⟨_,by simp [S],_,by simp [S],P.A.left.symm,P.A.edge,by grind⟩
    · exact ⟨_,by simp [S],_,by simp [S],P.A.edge.symm,P.A.right.symm,by grind⟩
    · exact ⟨_,by simp [S],_,by simp [S],P.A.right.symm.symm,P.C.left,by grind⟩
    · exact ⟨_,by simp [S],_,by simp [S],P.C.left.symm,P.C.edge,by grind⟩
    · exact ⟨_,by simp [S],_,by simp [S],P.C.edge.symm,P.C.right.symm,by grind⟩
    · exact ⟨_,by simp [S],_,by simp [S],P.C.right.symm.symm,P.B.right,by grind⟩
    · exact ⟨_,by simp [S],_,by simp [S],P.B.right.symm,P.B.edge.symm,by grind⟩
    · exact ⟨_,by simp [S],_,by simp [S],P.B.edge.symm.symm,P.B.left.symm,by grind⟩
  have n := size_eight C L (fun i => low i (by simp [eq]))
  simp [eq,n] at sz

/-- Büyükçolak–Kuenzel, Conjecture 5.5 (arXiv:2612.08962). -/
theorem no_girth_eight (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Connected) (deg : 2 ≤ G.minDegree) (gir : G.girth = 8) :
    ¬ WellVeCovered G := by
  intro W
  have L : Sparse G := by
    refine ⟨gir,?_⟩
    intro i j
    have h : 1 < (G.neighborFinset i).card := by
      rw [card_neighborFinset_eq_degree]
      exact deg.trans (G.minDegree_le_degree i)
    obtain ⟨k,hk,ne⟩ := exists_mem_ne h j
    exact ⟨k,by simpa using hk,ne⟩
  obtain ⟨D,M⟩ := exists_best G
  have H := M.code L W
  obtain ⟨i⟩ := C.nonempty
  have ne : D.Nonempty := by
    by_cases hi : i ∈ D
    · exact ⟨i,hi⟩
    obtain ⟨d,hd,_⟩ := H.dom hi
    exact ⟨d,hd⟩
  obtain ⟨i,hi⟩ := ne
  obtain ⟨d,hd,ld⟩ := H.has_low L W hi
  obtain ⟨e,f,a,b,x,y,z,w,P,le⟩ := H.pair L W hd ld
  exact P.force L H W (no_triple C L H W) ld le

end WellVeGirth
