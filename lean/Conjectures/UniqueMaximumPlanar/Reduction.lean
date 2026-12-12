import Conjectures.UniqueMaximumPlanar
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Reduction of the seven-colour question to one side of a planar bipartite graph

The packing, passage to a cut, and lifting of a colouring do not need
planarity. We also extract a minimal obstruction: every variable has
five distinct incident constraints, one of which has size two.
-/

namespace UniqueMaximumPlanar

section Packing

variable {X : Type*} (G : SimpleGraph X)

/-- Pairwise distance at least three, also allowing different components. -/
def Packing (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ¬ G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z

def ringOf (D : Set X) : Set X := {x | ∃ d ∈ D, G.Adj x d}

variable {G} {D : Set X}

lemma Packing.outside (hp : Packing G D) {d} (hd : d ∈ D) : d ∉ ringOf G D := by
  rintro ⟨y,hy,he⟩
  exact (hp d hd y hy he.ne).1 he

lemma Packing.unique (hp : Packing G D) (v) (hv : v ∈ ringOf G D) :
    ∃! d, d ∈ D ∧ G.Adj v d := by
  obtain ⟨d,hd,he⟩ := hv
  refine ⟨d, ⟨hd,he⟩, ?_⟩
  rintro e ⟨he',he''⟩
  by_contra hn
  exact (hp e he' d hd hn).2 ⟨v,he''.symm,he.symm⟩

lemma packing_exists [Finite X] (G : SimpleGraph X) : ∃ D, Maximal (Packing G) D :=
  (Set.toFinite {D | Packing G D}).exists_maximal ⟨∅, by simp [Packing]⟩

/-- Each vertex not in the ring has a neighbour in the ring. -/
lemma ring_dominates (hi : ∀ x, ∃ y, G.Adj x y)
    (hp : Maximal (Packing G) D) (v) (hv : v ∉ ringOf G D) :
    ∃ y ∈ ringOf G D, G.Adj v y := by
  by_cases hd : v ∈ D
  · obtain ⟨y,hy⟩ := hi v
    exact ⟨y,⟨v,hd,hy.symm⟩,hy⟩
  by_contra hn
  have ha : Packing G (insert v D) := by
    intro x hx y hy hxy
    rcases Set.mem_insert_iff.mp hx with rfl|hxD <;>
      rcases Set.mem_insert_iff.mp hy with rfl|hyD
    · exact (hxy rfl).elim
    · refine ⟨fun h => hv ⟨y,hyD,h⟩, ?_⟩
      rintro ⟨z,hz,hz'⟩
      exact hn ⟨z,⟨y,hyD,hz'.symm⟩,hz⟩
    · refine ⟨fun h => hv ⟨x,hxD,h.symm⟩, ?_⟩
      rintro ⟨z,hz,hz'⟩
      exact hn ⟨z,⟨x,hxD,hz.symm⟩,hz'⟩
    · exact hp.1 _ hxD _ hyD hxy
  exact hd (hp.2 ha (Set.subset_insert v D) (Set.mem_insert _ _))

/-- The palette is ordered. Empty intersections impose no condition. -/
def Wins {k : ℕ} (c : X → Fin k) (s : Set X) : Prop :=
  s.Nonempty → ∃ w ∈ s, ∀ u ∈ s, u ≠ w → c u < c w

def traceAt (G : SimpleGraph X) (U : Set X) (x : X) := {y | y ∈ U ∧ G.Adj x y}

def Solves (G : SimpleGraph X) (U W : Set X) {k} (c : X → Fin k) : Prop :=
  ∀ x ∈ W, Wins c (traceAt G U x)

/-- A k-colouring on the cut gives a (k+2)-colouring on the original
graph: give the packing the top colour and the remainder the bottom. -/
theorem lift_cut (hi : ∀ x, ∃ y, G.Adj x y)
    (hp : Maximal (Packing G) D) {k : ℕ} {c : X → Fin k}
    (hc : Solves G (ringOf G D) (ringOf G D)ᶜ c) : HasUM G (k+2) := by
  classical
  let U := ringOf G D
  let f := fun x => if x ∈ D then (⟨k+1, by omega⟩ : Fin (k+2))
    else if x ∈ U then ⟨(c x).val+1, by omega⟩ else 0
  have eqU (x) (hx : x ∈ U) : (f x).val = (c x).val+1 := by
    have hd : x ∉ D := fun h => hp.1.outside h hx
    simp [f,hd,hx]
  refine ⟨f, fun x => ?_⟩
  by_cases hx : x ∈ U
  · obtain ⟨d,⟨hd,he⟩,hun⟩ := hp.1.unique x hx
    refine ⟨d,he,fun u hu hn => ?_⟩
    have hd' : u ∉ D := fun h => hn (hun u ⟨h,hu⟩)
    change (f u).val < (f d).val
    simp only [f, hd, hd', ↓reduceIte]
    split <;> simp
  · obtain ⟨y,hy,he⟩ := ring_dominates hi hp x hx
    obtain ⟨w,⟨hw,he'⟩,hm⟩ := hc x hx ⟨y,hy,he⟩
    refine ⟨w,he',fun u hu hn => ?_⟩
    change (f u).val < (f w).val
    rw [eqU w hw]
    by_cases h : u ∈ U
    · rw [eqU u h]
      exact Nat.succ_lt_succ (hm u ⟨h,hu⟩ hn)
    · have hd : u ∉ D := fun h' => hx ⟨u,h',hu⟩
      simp [f,hd,h]

end Packing

section Cut

variable {X : Type*} (G : SimpleGraph X) (U W : Set X)

/-- Even when neither side is independent in G, the constraints
from W on variables U come from a bipartite subgraph. -/
def cut : SimpleGraph X where
  Adj x y := G.Adj x y ∧ ((x ∈ U ∧ y ∈ W) ∨ (x ∈ W ∧ y ∈ U))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma cut_le : cut G U W ≤ G := fun _ _ h => h.1

lemma cut_bipartite (hd : Disjoint U W) : (cut G U W).IsBipartiteWith U W :=
  ⟨hd, fun _ _ h => h.2⟩

lemma cut_row (hd : Disjoint U W) {w} (hw : w ∈ W) :
    (cut G U W).neighborSet w = traceAt G U w := by
  ext x
  have hn := Set.disjoint_right.mp hd hw
  change G.Adj w x ∧ _ ↔ x ∈ U ∧ G.Adj w x
  simp [hw,hn,and_comm]

end Cut

lemma Planar.mono {n} {G H : SimpleGraph (Fin n)} (hp : Planar G) (hle : H ≤ G) :
    Planar H := by
  rcases hp with h|⟨K,hk,hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨K,hle.trans hk,hs⟩

section Critical

variable {X : Type*} {G : SimpleGraph X} {k : ℕ} {U W : Set X}

/-- A bipartite obstruction, ordered by inclusion on both sides. -/
def Bad (G : SimpleGraph X) (k : ℕ) (p : Set X × Set X) :=
  Disjoint p.1 p.2 ∧ ¬ ∃ c : X → Fin k, Solves G p.1 p.2 c

lemma critical_subsets [Finite X] (h : Bad G k (U,W)) :
    ∃ p, p ≤ (U,W) ∧ Minimal (Bad G k) p := by
  obtain ⟨p,hp⟩ := (Set.toFinite {p | p ≤ (U,W) ∧ Bad G k p}).exists_minimal
    ⟨(U,W),le_rfl,h⟩
  exact ⟨p,hp.1.1,hp.1.2,fun q hq hle => hp.2 ⟨hle.trans hp.1.1,hq⟩ hle⟩

lemma critical_rows (h : Minimal (Bad G k) (U,W)) {w} (hw : w ∈ W) :
    ∃ c : X → Fin k, ¬ Wins c (traceAt G U w) ∧
      ∀ v ∈ W, v ≠ w → Wins c (traceAt G U v) := by
  have he : ∃ c : X → Fin k, Solves G U (W \ {w}) c := by
    by_contra hn
    have hm := h.2 (show Bad G k (U,W \ {w}) from ⟨h.1.1.mono_right Set.sdiff_subset, hn⟩)
      ⟨le_rfl, Set.sdiff_subset⟩
    exact (hm.2 hw).2 rfl
  obtain ⟨c,hc⟩ := he
  refine ⟨c,fun hw' => h.1.2 ⟨c,fun v hv => ?_⟩,fun v hv hn => hc v ⟨hv,hn⟩⟩
  by_cases e : v = w
  · subst v; exact hw'
  · exact hc v ⟨hv,e⟩

lemma nontrivial_row (h : Minimal (Bad G k) (U,W)) {w} (hw : w ∈ W) :
    (traceAt G U w).Nontrivial := by
  obtain ⟨c,hn,_⟩ := critical_rows h hw
  by_contra he
  apply hn
  rintro ⟨x,hx⟩
  exact ⟨x,hx,fun y hy hne => (he ⟨y,hy,x,hx,hne⟩).elim⟩

lemma distinct_rows (h : Minimal (Bad G k) (U,W)) :
    Set.InjOn (traceAt G U) W := by
  intro w hw v hv he
  by_contra hn
  obtain ⟨_,hf,hs⟩ := critical_rows h hw
  rw [he] at hf
  exact hf (hs v hv (Ne.symm hn))

/-- In an obstruction minimal on its variables, removing any one variable
leaves a solvable problem. Each of the k choices to put it back must be
blocked by a different incident row. -/
lemma blockers (h : Minimal (Bad G k) (U,W)) {u} (hu : u ∈ U) :
    ∃ c : X → Fin k, ∀ i : Fin k, ∃ w ∈ W, G.Adj w u ∧
      ∃ x ∈ traceAt G (U \ {u}) w, c x = i ∧
        ∀ y ∈ traceAt G (U \ {u}) w, y ≠ x → c y < c x := by
  classical
  have he : ∃ c : X → Fin k, Solves G (U \ {u}) W c := by
    by_contra hn
    have hm := h.2 (show Bad G k (U \ {u},W) from ⟨h.1.1.mono_left Set.sdiff_subset, hn⟩)
      ⟨Set.sdiff_subset,le_rfl⟩
    exact (hm.1 hu).2 rfl
  obtain ⟨c,hc⟩ := he
  refine ⟨c,fun i => ?_⟩
  let f := fun x => if x = u then i else c x
  have hfail : ¬ ∀ w ∈ W, Wins f (traceAt G U w) := fun hs => h.1.2 ⟨f,hs⟩
  push Not at hfail
  obtain ⟨w,hw,hf⟩ := hfail
  have tr {y} (hy : y ∈ traceAt G U w) (hne : y ≠ u) : y ∈ traceAt G (U \ {u}) w :=
    ⟨⟨hy.1,hne⟩,hy.2⟩
  have hab : (traceAt G (U \ {u}) w).Nonempty := by
    obtain ⟨a,ha,b,hb,hne⟩ := nontrivial_row h hw
    by_cases h' : a = u
    · exact ⟨b,tr hb (fun e => hne (h'.trans e.symm))⟩
    · exact ⟨a,tr ha h'⟩
  obtain ⟨x,hx,hm⟩ := hc w hw hab
  have hx' : x ∈ traceAt G U w := ⟨hx.1.1,hx.2⟩
  have nx : x ≠ u := hx.1.2
  have aux (y) (hy : y ∈ traceAt G U w) (hn : y ≠ u) (hne : y ≠ x) : f y < f x := by
    simpa [f,hn,nx] using hm y (tr hy hn) hne
  have hu' : G.Adj w u := by
    by_contra hn
    exact hf fun _ => ⟨x,hx',fun y hy => aux y hy (fun e => hn (e ▸ hy.2))⟩
  refine ⟨w,hw,hu',x,hx,?_,hm⟩
  rcases lt_trichotomy (c x) i with hlt | hEq | hgt
  · exfalso
    apply hf
    refine fun _ => ⟨u,⟨hu,hu'⟩,fun y hy hn => ?_⟩
    have hxu : f x < f u := by simpa [f,nx] using hlt
    by_cases e : y = x
    · subst y; exact hxu
    exact (aux y hy hn e).trans hxu
  · exact hEq
  · exfalso
    apply hf
    refine fun _ => ⟨x,hx',fun y hy hn => ?_⟩
    by_cases e : y = u
    · simpa [f,nx,e] using hgt
    exact aux y hy e hn

lemma many_rows (h : Minimal (Bad G k) (U,W)) {u} (hu : u ∈ U) :
    ∃ g : Fin k ↪ X, ∀ i, g i ∈ W ∧ G.Adj (g i) u := by
  classical
  obtain ⟨c,hc⟩ := blockers h hu
  choose g hg hadj x hx he hm using hc
  refine ⟨⟨g, ?_⟩, fun i => ⟨hg i,hadj i⟩⟩
  intro i j hij
  have hxi := hx i
  have hxj := hx j
  rw [hij] at hxi
  rw [← hij] at hxj
  by_cases e : x i = x j
  · exact (he i).symm.trans ((congrArg c e).trans (he j))
  exact (asymm (hm i _ hxj (Ne.symm e)) (hm j _ hxi e)).elim

lemma pair_row (h : Minimal (Bad G (k+1)) (U,W)) {u} (hu : u ∈ U) :
    ∃ w ∈ W, ∃ x ≠ u, traceAt G U w = {u,x} := by
  obtain ⟨c,hc⟩ := blockers h hu
  obtain ⟨w,hw,ha,x,hx,he,hm⟩ := hc 0
  refine ⟨w,hw,x,hx.1.2,?_⟩
  ext y
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hy
    by_cases e : y = u
    · exact Or.inl e
    right
    by_contra hn
    have := hm y ⟨⟨hy.1,e⟩,hy.2⟩ hn
    rw [he] at this
    exact (not_lt_of_ge (Fin.zero_le _)) this
  · rintro (rfl|rfl)
    · exact ⟨hu,ha⟩
    · exact ⟨hx.1.1,hx.2⟩

end Critical

/-- What a failure of the upper bound would entail. The subgraph
is on the same vertex type; vertices outside the two parts are isolated.
Only W-neighbourhoods are tested and each has at least two elements. -/
theorem obstruction {n : ℕ} (G : SimpleGraph (Fin n)) (hp : Planar G)
    (hi : ∀ x, ∃ y, G.Adj x y) (hn : ¬ HasUM G 7) :
    ∃ (H : SimpleGraph (Fin n)) (U W : Set (Fin n)), H ≤ G ∧ Planar H ∧
      H.IsBipartiteWith U W ∧
      (∀ w ∈ W, (H.neighborSet w).Nontrivial) ∧ Set.InjOn H.neighborSet W ∧
      (∀ u ∈ U, ∃ g : Fin 5 ↪ Fin n, ∀ i, g i ∈ W ∧ H.Adj (g i) u) ∧
      (∀ u ∈ U, ∃ w ∈ W, ∃ x ≠ u, H.neighborSet w = {u,x}) ∧
      ¬ ∃ c : Fin n → Fin 5, ∀ w ∈ W, Wins c (H.neighborSet w) := by
  obtain ⟨D,hd⟩ := packing_exists G
  have hb : Bad G 5 (ringOf G D, (ringOf G D)ᶜ) := by
    refine ⟨disjoint_compl_right, ?_⟩
    rintro ⟨c,hc⟩
    exact hn (lift_cut hi hd hc)
  obtain ⟨⟨U,W⟩,_,hm⟩ := critical_subsets hb
  have hr {w} (hw : w ∈ W) := cut_row G U W hm.1.1 hw
  refine ⟨cut G U W,U,W,cut_le _ _ _,hp.mono (cut_le _ _ _),cut_bipartite _ _ _ hm.1.1,
    ?_,?_,?_,?_,?_⟩
  · intro w hw
    rw [hr hw]
    exact nontrivial_row hm hw
  · intro w hw v hv he
    rw [hr hw,hr hv] at he
    exact distinct_rows hm hw hv he
  · intro u hu
    obtain ⟨g,hg⟩ := many_rows hm hu
    exact ⟨g,fun i => ⟨(hg i).1,(hg i).2,Or.inr ⟨(hg i).1,hu⟩⟩⟩
  · intro u hu
    obtain ⟨w,hw,x,hx,he⟩ := pair_row hm hu
    exact ⟨w,hw,x,hx,(hr hw).trans he⟩
  · rintro ⟨c,hc⟩
    refine hm.1.2 ⟨c,fun w hw => ?_⟩
    rw [← hr hw]
    exact hc w hw

end UniqueMaximumPlanar
