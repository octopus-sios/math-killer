import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.List.FinRange

/-!
# Width-four Hamilton multiplicity: decomposing the actual graph

An edge is the unordered two-element set of its ends. There are no parallel
edges. We keep the original vertex names throughout. Running intersection
is expressed by the cut criterion for connectedness of a subtree. No
normal form of the decomposition is assumed.
-/

namespace Sheehan
open Finset SimpleGraph

abbrev Edges (V : Type) := Finset (Finset V)

variable {V T : Type} [DecidableEq V] {G : Edges V} {k : ℕ}

def Simple (G : Edges V) : Prop := ∀ e ∈ G, e.card = 2

def deg (G : Edges V) (x : V) : ℕ := #{e ∈ G | x ∈ e}

def Regular (G : Edges V) (n : ℕ) : Prop := ∀ x, deg G x = n

/-- Here `k` bounds bag size, not width. The indexing tree needn't be finite. -/
structure Bags (G : Edges V) (k : ℕ) (R : SimpleGraph T) (b : T → Finset V) : Prop where
  tree : R.IsTree
  size : ∀ t, (b t).card ≤ k
  covers : ∀ x, ∃ t, x ∈ b t
  edges : ∀ e ∈ G, ∃ t, e ⊆ b t
  running : ∀ x (P : T → Prop) i j, x ∈ b i → x ∈ b j → P i → ¬P j →
    ∃ a c, R.Adj a c ∧ x ∈ b a ∧ x ∈ b c ∧ P a ∧ ¬P c

def WidthLE (G : Edges V) (w : ℕ) : Prop :=
  ∃ (T : Type) (R : SimpleGraph T) (b : T → Finset V), Bags G (w+1) R b

/-- No edge leaving the interior misses the boundary. -/
def Sealed (G : Edges V) (I B : Finset V) : Prop :=
  ∀ e ∈ G, ∀ x ∈ e, x ∈ I → e ⊆ I ∪ B

/-- Build on boundary B with finished interior I. The edges represented
are precisely those of G incident with I. Each step attaches a new term:
forget x at the bag {x} ∪ C (inserting all still missing incident edges),
pad C to B by isolated introductions, then join on B. In particular at
maximum bag size the added term always has an isolated boundary vertex. -/
inductive Build (G : Edges V) (k : ℕ) : Finset V → Finset V → Prop
  | start {B} : B.card ≤ k → Build G k ∅ B
  | step {B C I J x} :
      Build G k I B → Build G k J (insert x C) →
      x ∉ B → C ⊆ B → Disjoint (insert x J) B →
      Disjoint I (insert x J) → Sealed G (insert x J) C →
      Build G k (I ∪ insert x J) B

variable {B C I J : Finset V}

lemma Build.facts (h : Build G k I B) :
    B.card ≤ k ∧ Disjoint I B ∧ Sealed G I B := by
  induction h with
  | start hs => simp [hs, Sealed]
  | @step B C I J x _ _ _ sub hd _ hSeal hi _ =>
    refine ⟨hi.1, disjoint_union_left.mpr ⟨hi.2.1, hd⟩, ?_⟩
    intro e he y hy hm z hz
    rcases mem_union.mp hm with hm|hm
    · have := hi.2.2 e he y hy hm hz
      simp only [mem_union] at *
      tauto
    · have := hSeal e he y hy hm hz
      simp only [mem_union] at *
      tauto

lemma Build.join (hi : Build G k I B) (hj : Build G k J B) (hd : Disjoint I J) :
    Build G k (I ∪ J) B := by
  induction hj with
  | start => simpa
  | step _ h hx hs hd' hsep hseal ih _ =>
    rw [← union_assoc]
    obtain ⟨h1,h2⟩ := disjoint_union_right.mp hd
    exact .step (ih hi h1) h hx hs hd' (disjoint_union_left.mpr ⟨h2,hsep⟩) hseal

private lemma firstEntry {R : SimpleGraph T} (hit : T → Prop) {r t : T}
    (p : R.Walk r t) (hn : ¬hit r) (ht : hit t) :
    ∃ a c, R.Adj a c ∧ ¬hit a ∧ hit c ∧ (R.deleteEdges {s(a,c)}).Reachable r a := by
  induction p with
  | nil => exact (hn ht).elim
  | @cons r u t h _ ih =>
    by_cases hu : hit u
    · exact ⟨r,u,h,hn,hu,.rfl⟩
    obtain ⟨a,c,hac,ha,hc,hr⟩ := ih hu ht
    refine ⟨a,c,hac,ha,hc,Reachable.trans (Adj.reachable ?_) hr⟩
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    exact ⟨h, by grind⟩

variable {R : SimpleGraph T} {b : T → Finset V}

/-- Either the interior splits, or there is a bag meeting it which
retains every boundary vertex still needed. -/
private lemma pivot (d : Bags G k R b) (hI : I.Nonempty)
    (r : T) (hr : B ⊆ b r) (hs : Sealed G I B) :
    (∃ J K, I = J ∪ K ∧ Disjoint J K ∧ J ⊂ I ∧ K ⊂ I ∧ Sealed G J B ∧ Sealed G K B) ∨
    (∃ c x, x ∈ I ∧ x ∈ b c ∧ Sealed G I (B ∩ b c)) := by
  classical
  let hit := fun t => ∃ x ∈ I, x ∈ b t
  by_cases h : hit r
  · obtain ⟨x,hx,hb⟩ := h
    exact .inr ⟨r,x,hx,hb,by rwa [inter_eq_left.mpr hr]⟩
  obtain ⟨w,hw⟩ := hI
  obtain ⟨t,ht⟩ := d.covers w
  obtain ⟨p⟩ := d.tree.connected.preconnected r t
  obtain ⟨a,c,hac,ha,hc,hr'⟩ := firstEntry hit p h ⟨w,hw,ht⟩
  let P := (R.deleteEdges {s(a,c)}).Reachable a
  have hn : ¬P c := isBridge_iff.mp
    (isAcyclic_iff_forall_adj_isBridge.mp d.tree.isAcyclic hac)
  have cut : ∀ x i j, x ∈ b i → x ∈ b j → P i → ¬P j → x ∈ b a ∧ x ∈ b c := by
    intro x i j xi xj pi pj
    obtain ⟨u,v,huv,xu,xv,pu,pv⟩ := d.running x P i j xi xj pi pj
    have eq : s(u,v) = s(a,c) := by
      by_contra ne
      exact pv (Reachable.trans pu (Adj.reachable (deleteEdges_adj.mpr ⟨huv,ne⟩)))
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨xu,xv⟩
    · exact ⟨xv,xu⟩
  let Q := fun x => ∃ i, x ∈ b i ∧ P i
  have spec : ∀ x ∈ I, ∀ i, x ∈ b i → (Q x ↔ P i) := by
    intro x hx i xi
    refine ⟨?_,fun pi => ⟨i,xi,pi⟩⟩
    rintro ⟨j,xj,pj⟩
    by_contra np
    exact ha ⟨x,hx,(cut x j i xj xi pj np).1⟩
  by_cases q : ∃ x ∈ I, Q x
  · left
    obtain ⟨x,hx,qx⟩ := q
    obtain ⟨y,hy,yc⟩ := hc
    have ny := mt (spec y hy c yc).mp hn
    refine ⟨I.filter Q,I.filter (¬Q ·),by ext i; by_cases hq : Q i <;> simp [hq],?_,
      filter_ssubset.mpr ⟨y,hy,ny⟩,filter_ssubset.mpr ⟨x,hx,not_not.mpr qx⟩,?_,?_⟩
    · simp [Finset.disjoint_left]; grind
    · intro e he z hz hm v hv
      obtain ⟨zh,zq⟩ := mem_filter.mp hm
      obtain ⟨i,hi⟩ := d.edges e he
      rcases mem_union.mp (hs e he z hz zh hv) with vi|vb
      · exact mem_union.mpr (.inl (mem_filter.mpr
          ⟨vi,i,hi hv,(spec z zh i (hi hz)).mp zq⟩))
      · exact mem_union_right _ vb
    · intro e he z hz hm v hv
      obtain ⟨zh,zq⟩ := mem_filter.mp hm
      obtain ⟨i,hi⟩ := d.edges e he
      rcases mem_union.mp (hs e he z hz zh hv) with vi|vb
      · exact mem_union.mpr (.inl (mem_filter.mpr
          ⟨vi,fun vq => zq ⟨i,hi hz,(spec v vi i (hi hv)).mp vq⟩⟩))
      · exact mem_union_right _ vb
  obtain ⟨x,hx,xc⟩ := hc
  refine .inr ⟨c,x,hx,xc,?_⟩
  intro e he z hz zm v hv
  obtain ⟨i,hi⟩ := d.edges e he
  rcases mem_union.mp (hs e he z hz zm hv) with vi|vb
  · exact mem_union_left _ vi
  have np : ¬P i := fun pi => q ⟨z,zm,i,hi hz,pi⟩
  exact mem_union_right _ (mem_inter.mpr ⟨vb,(cut v r i (hr vb) (hi hv) hr'.symm np).2⟩)

theorem Bags.build (d : Bags G k R b) (r : T) (hr : B ⊆ b r)
    (hd : Disjoint I B) (hs : Sealed G I B) : Build G k I B := by
  induction I using Finset.strongInductionOn generalizing B r with
  | _ I ih =>
    have size := (card_le_card hr).trans (d.size r)
    rcases I.eq_empty_or_nonempty with h|h
    · subst I; exact .start size
    rcases pivot d h r hr hs with
      ⟨J,K,eq,dis,sj,sk,hj,hk⟩ | ⟨c,x,hx,xc,sc⟩
    · rw [eq]
      exact (ih J sj r hr (Disjoint.mono_left sj.1 hd) hj).join
        (ih K sk r hr (Disjoint.mono_left sk.1 hd) hk) dis
    have sub : insert x (B ∩ b c) ⊆ b c := insert_subset xc inter_subset_right
    have dis : Disjoint (I.erase x) (insert x (B ∩ b c)) := by
      simp only [Finset.disjoint_left,mem_insert,mem_inter,mem_erase]
      have := Finset.disjoint_left.mp hd
      grind
    have se : Sealed G (I.erase x) (insert x (B ∩ b c)) := by
      intro e he z hz zm v hv
      have := sc e he z hz (mem_of_mem_erase zm) hv
      simp only [mem_union,mem_erase,mem_insert] at *
      grind
    have hj := ih _ (erase_ssubset hx) c sub dis se
    have hxB := Finset.disjoint_left.mp hd hx
    have ht := Build.step (Build.start (G := G) size) hj hxB inter_subset_left
      (by rwa [insert_erase hx]) (by simp) (by rwa [insert_erase hx])
    simpa [insert_erase hx] using ht

theorem WidthLE.atEdge [Fintype V] {w} (h : WidthLE G w) {e} (he : e ∈ G) :
    Build G (w+1) (univ \ e) e := by
  obtain ⟨T,R,b,d⟩ := h
  obtain ⟨r,hr⟩ := d.edges e he
  exact d.build r hr disjoint_sdiff.symm (by
    intro f _ x _ _; rw [sdiff_union_of_subset (subset_univ e)]; exact subset_univ _)

lemma deg_le {x : V} (hs : Simple G) (ha : x ∈ B)
    (h : ∀ e ∈ G, x ∈ e → e ⊆ B) : deg G x < B.card := by
  have sub : G.filter (x ∈ ·) ⊆ (B.erase x).image (fun y => ({x,y} : Finset V)) := by
    intro e he
    obtain ⟨hg,hx⟩ := mem_filter.mp he
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp (hs e hg)
    have h' := h _ hg hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_image.mpr ⟨b,mem_erase.mpr ⟨ne.symm,h' (by simp)⟩,rfl⟩
    · exact mem_image.mpr ⟨a,mem_erase.mpr ⟨ne,h' (by simp)⟩,pair_comm _ _⟩
  exact lt_of_le_of_lt ((card_le_card sub).trans card_image_le) (card_lt_card (erase_ssubset ha))

lemma Build.small (h : Build G k I B) (hs : Simple G) (hn : I.Nonempty) :
    ∃ x, deg G x < k := by
  induction h with
  | start => simp at hn
  | @step B C I J x _ h _ _ _ _ se _ ih =>
    rcases J.eq_empty_or_nonempty with hJ|hJ
    · subst J
      refine ⟨x,lt_of_lt_of_le (deg_le hs (mem_insert_self x C) ?_) h.facts.1⟩
      intro e he hx
      simpa using se e he x hx (by simp)
    exact ih hJ

theorem WidthLE.small [Fintype V] [Nonempty V] {w} (h : WidthLE G w) (hs : Simple G) :
    ∃ x, deg G x ≤ w := by
  obtain ⟨T,R,b,d⟩ := h
  obtain ⟨t⟩ := d.tree.connected.nonempty
  have built : Build G (w+1) univ ∅ := d.build t (empty_subset _) (by simp)
    (by intro e _ x _ _; simp)
  simpa only [Nat.lt_succ_iff] using built.small hs univ_nonempty

end Sheehan
