import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Card

/-!
# Property O: fifty-two directed 4-edges and an excess bound for critical digraphs

The list of four-tuples below is a simple oriented hypergraph on eleven
vertices. Increasing means increasing under *any* injective labelling into a
linear order, not necessarily the numerical ordering on the vertex names.
-/

namespace PropertyOFourEdges

abbrev Vertex := Fin 11
abbrev Edge := Vertex × Vertex × Vertex × Vertex

def vertices (e : Edge) : List Vertex := [e.1, e.2.1, e.2.2.1, e.2.2.2]

variable {α : Type} [LinearOrder α]

def increasing (p : Vertex → α) (e : Edge) : Prop :=
  p e.1 < p e.2.1 ∧ p e.2.1 < p e.2.2.1 ∧ p e.2.2.1 < p e.2.2.2

def hits (p : Vertex → α) (E : List Edge) : Prop :=
  ∃ e ∈ E, increasing p e

def PropertyO (E : List Edge) : Prop :=
  ∀ (β : Type) [LinearOrder β] (p : Vertex → β), Function.Injective p → hits p E

def fan (x y z a b c : Vertex) : List Edge :=
  [(a,x,y,z), (x,y,z,b), (x,a,b,z), (x,b,a,c), (x,y,c,a),
   (c,y,z,a), (b,x,y,c), (b,c,y,z), (c,b,a,z)]

/-- Exactly the unequal pairs used by the comparison tree. -/
def apart (x y z a b c : Vertex) : Prop :=
  a ≠ x ∧ z ≠ b ∧ a ≠ b ∧ y ≠ c ∧ c ≠ a ∧ x ≠ b ∧ b ≠ c ∧ z ≠ a

private theorem fan_hits {p : Vertex → α} (hp : Function.Injective p)
    {x y z a b c : Vertex} (h : apart x y z a b c)
    (hxy : p x < p y) (hyz : p y < p z) : hits p (fan x y z a b c) := by
  obtain ⟨u, v, w, r, s, t, j, k⟩ := h
  rcases lt_or_gt_of_ne (hp.ne u) with hax | hxa
  · exact ⟨(a,x,y,z), by simp [fan], hax, hxy, hyz⟩
  rcases lt_or_gt_of_ne (hp.ne v) with hzb | hbz
  · exact ⟨(x,y,z,b), by simp [fan], hxy, hyz, hzb⟩
  rcases lt_or_gt_of_ne (hp.ne w) with hab | hba
  · exact ⟨(x,a,b,z), by simp [fan], hxa, hab, hbz⟩
  rcases lt_or_gt_of_ne (hp.ne r) with hyc | hcy
  · rcases lt_or_gt_of_ne (hp.ne s) with hca | hac
    · exact ⟨(x,y,c,a), by simp [fan], hxy, hyc, hca⟩
    rcases lt_or_gt_of_ne (hp.ne t) with hxb | hbx
    · exact ⟨(x,b,a,c), by simp [fan], hxb, hba, hac⟩
    · exact ⟨(b,x,y,c), by simp [fan], hbx, hxy, hyc⟩
  · rcases lt_or_gt_of_ne (hp.ne j) with hbc | hcb
    · exact ⟨(b,c,y,z), by simp [fan], hbc, hcy, hyz⟩
    rcases lt_or_gt_of_ne (hp.ne k) with hza | haz
    · exact ⟨(c,y,z,a), by simp [fan], hcy, hyz, hza⟩
    · exact ⟨(c,b,a,z), by simp [fan], hcb, hba, haz⟩

/-- The first two fans both use (b,x,y,c). -/
def wing (x y z a b c d e f g : Vertex) : List Edge :=
  fan x y z a b c ++ fan z x y c d b ++ fan x z y e f g

private theorem hits_append (p : Vertex → α) (E F : List Edge) :
    hits p (E ++ F) ↔ hits p E ∨ hits p F := by
  simp only [hits, List.mem_append, or_and_right, exists_or]

private theorem wing_hits {p : Vertex → α} (hp : Function.Injective p)
    {x y z a b c d e f g : Vertex}
    (h : apart x y z a b c ∧ apart z x y c d b ∧ apart x z y e f g ∧
      y ≠ z ∧ z ≠ x) (hxy : p x < p y) : hits p (wing x y z a b c d e f g) := by
  obtain ⟨h₁, h₂, h₃, u, v⟩ := h
  rw [wing, hits_append, hits_append]
  rcases lt_or_gt_of_ne (hp.ne u) with hyz | hzy
  · exact Or.inl (Or.inl (fan_hits hp h₁ hxy hyz))
  rcases lt_or_gt_of_ne (hp.ne v) with hzx | hxz
  · exact Or.inl (Or.inr (fan_hits hp h₂ hzx hxy))
  · exact Or.inr (fan_hits hp h₃ hxz hzy)

def witness : List Edge :=
  (wing 0 1 2 3 4 5 6 7 8 9 ++ wing 1 0 3 4 6 7 8 9 10 2).dedup

theorem witness_property : PropertyO witness := by
  intro β inst p hp
  unfold witness
  have dedup_hits (E : List Edge) : hits p E.dedup ↔ hits p E := by
    simp only [hits, List.mem_dedup]
  rw [dedup_hits, hits_append]
  rcases lt_or_gt_of_ne (hp.ne (show (0 : Vertex) ≠ 1 by decide)) with h | h
  · exact Or.inl (wing_hits hp (by unfold apart; decide) h)
  · exact Or.inr (wing_hits hp (by unfold apart; decide) h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Upper bound on the number of diedges in Barbosa's question about f(4). -/
theorem fifty_two_edges :
    ∃ E : List Edge, E.length = 52 ∧ (∀ e ∈ E, (vertices e).Nodup) ∧
      E.Pairwise (fun e f => (vertices e).toFinset ≠ (vertices f).toFinset) ∧
      PropertyO E := by
  refine ⟨witness, ?_, ?_, ?_, witness_property⟩
  · decide +kernel
  · decide +kernel
  · have sep : witness.Pairwise (fun e f => ∃ x ∈ vertices e, x ∉ vertices f) := by
      decide +kernel
    refine sep.imp ?_
    intro e f pair eq
    obtain ⟨x, hx, hn⟩ := pair
    have mem : x ∈ (vertices e).toFinset := List.mem_toFinset.mpr hx
    rw [eq] at mem
    exact hn (List.mem_toFinset.mp mem)

/-! ## Critical digraphs in arbitrary uniformity

We use finite sets of vertices and of tuples. A test order on a finite set V
is specified by giving its vertices distinct natural-number ranks. There is
no condition on ranks off V. -/

namespace Critical

variable {X : Type} {k : ℕ}

def Digraph (V : Finset X) (E : Finset (Fin k → X)) : Prop :=
  (∀ e ∈ E, Function.Injective e ∧ ∀ i, e i ∈ V) ∧
  (∀ e ∈ E, ∀ f ∈ E, Set.range e = Set.range f → e = f)

def Covers (V : Finset X) (E : Finset (Fin k → X)) : Prop :=
  ∀ p : X → ℕ, Set.InjOn p V → ∃ e ∈ E, StrictMono (p ∘ e)

def IsCritical (V : Finset X) (E : Finset (Fin k → X)) : Prop :=
  Digraph V E ∧ Covers V E ∧
  ∀ W ⊆ V, ∀ F ⊆ E, Digraph W F → W.card + F.card < V.card + E.card → ¬ Covers W F

/-- Prepending x to an avoiding order on V minus x forces a hit starting at x. -/
private theorem starts {V : Finset X} {E : Finset (Fin k → X)}
    (H : IsCritical V E) (hk : 0 < k) {x : X} (hx : x ∈ V) :
    ∃ e ∈ E, e ⟨0,hk⟩ = x := by
  classical
  let F := E.filter fun e => ∀ i, e i ≠ x
  have sub : F ⊆ E := Finset.filter_subset _ _
  have ok : Digraph (V.erase x) F := by
    refine ⟨?_, fun e he f hf => H.1.2 e (sub he) f (sub hf)⟩
    intro e he
    obtain ⟨hinj, hv⟩ := H.1.1 e (sub he)
    exact ⟨hinj, fun i => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp he).2 i, hv i⟩⟩
  have bad := H.2.2 _ (Finset.erase_subset x V) F sub ok
    (Nat.add_lt_add_of_lt_of_le (Finset.card_erase_lt_of_mem hx) (Finset.card_le_card sub))
  by_contra noStart
  apply bad
  intro p hp
  let r := fun y => if y = x then 0 else p y + 1
  have hir : Set.InjOn r V := by
    intro y hy z hz h
    by_cases ey : y = x
    · by_cases ez : z = x
      · exact ey.trans ez.symm
      · simp [r, ey, ez] at h
    by_cases ez : z = x
    · simp [r, ey, ez] at h
    exact hp (Finset.mem_erase.mpr ⟨ey,hy⟩) (Finset.mem_erase.mpr ⟨ez,hz⟩)
      (by simpa [r, ey, ez] using h)
  obtain ⟨e, he, inc⟩ := H.2.1 r hir
  have h0 : e ⟨0,hk⟩ ≠ x := fun h => noStart ⟨e, he, h⟩
  have avoid (i : Fin k) : e i ≠ x := by
    intro eq
    have le := inc.monotone (show (⟨0,hk⟩ : Fin k) ≤ i from Nat.zero_le _)
    simp [Function.comp, r, h0, eq] at le
  refine ⟨e, Finset.mem_filter.mpr ⟨he, avoid⟩, ?_⟩
  intro i j hij
  simpa [Function.comp, r, avoid] using inc hij

/-- A queue of at most b requests. Each request gets served no later than its
position (zero-based); processing x appends just g x. Duplicate and stale
requests are harmless, and if the front is stale we may process any vertex. -/
private theorem schedule (g : X → X) {b : ℕ} (hb : 0 < b) (V : Finset X)
    (q : List X) (hq : q.length ≤ b) :
    ∃ p : X → ℕ, Set.InjOn p V ∧
      (∀ x ∈ V, g x ∈ V → p (g x) ≤ p x + b) ∧
      ∀ (A : List X) (x : X) (B : List X), q = A ++ x :: B → x ∈ V → p x ≤ A.length := by
  classical
  induction V using Finset.strongInductionOn generalizing q with
  | _ V ih =>
    by_cases hv : V.Nonempty
    · have pick : ∃ x ∈ V, ∀ y ∈ V, ∀ z, q = y :: z → y = x := by
        by_cases front : ∃ y ∈ V, ∃ z, q = y :: z
        · obtain ⟨x, hx, z, eq⟩ := front
          exact ⟨x, hx, fun y _ t h => (List.cons.inj (h.symm.trans eq)).1⟩
        · obtain ⟨x, hx⟩ := hv
          exact ⟨x, hx, fun y hy z eq => (front ⟨y, hy, z, eq⟩).elim⟩
      obtain ⟨x, hx, first⟩ := pick
      have room : q.tail.length + 1 ≤ b := by simp only [List.length_tail]; omega
      obtain ⟨p, hp, bound, pos⟩ :=
        ih (V.erase x) (Finset.erase_ssubset hx) (q.tail ++ [g x]) (by simpa using room)
      let r := fun y => if y = x then 0 else p y + 1
      refine ⟨r, ?_, ?_, ?_⟩
      · intro y hy z hz h
        by_cases ey : y = x
        · by_cases ez : z = x
          · exact ey.trans ez.symm
          · simp [r, ey, ez] at h
        by_cases ez : z = x
        · simp [r, ey, ez] at h
        exact hp (Finset.mem_erase.mpr ⟨ey,hy⟩) (Finset.mem_erase.mpr ⟨ez,hz⟩)
          (by simpa [r, ey, ez] using h)
      · intro y hy hg
        by_cases eg : g y = x
        · simp [r, eg]
        have hg' := Finset.mem_erase.mpr ⟨eg,hg⟩
        by_cases ey : y = x
        · subst y
          have h := pos q.tail (g x) [] rfl hg'
          simp only [r, if_neg eg, if_pos rfl]
          omega
        · have h := bound y (Finset.mem_erase.mpr ⟨ey,hy⟩) hg'
          simp only [r, if_neg eg, if_neg ey]
          omega
      · intro A y B eq hy
        by_cases ey : y = x
        · simp [r, ey]
        cases A with
        | nil => exact (ey (first y hy B eq)).elim
        | cons a A =>
          have h := pos A y (B ++ [g x]) (by simp [eq]) (Finset.mem_erase.mpr ⟨ey,hy⟩)
          simpa [r, ey] using h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hv]
      exact ⟨fun _ => 0, by simp, by simp, by simp⟩

private theorem span {u : Fin k → ℕ} (h : StrictMono u) (hk : 0 < k)
    (i : ℕ) (hi : i < k) : u ⟨0,hk⟩ + i ≤ u ⟨i,hi⟩ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h' : i < k := by omega
    exact (Nat.succ_le_succ (ih h')).trans (h (show (⟨i,h'⟩ : Fin k) < ⟨i+1,hi⟩ from Nat.lt_succ_self _))

/-- Barbosa's structural question: the excess over the number of vertices
is at least k − 1, so equality in his bound is impossible for k ≥ 4. -/
theorem critical_bound {V : Finset X} {E : Finset (Fin k → X)} (hk : 3 ≤ k)
    (H : IsCritical V E) : V.card + (k - 1) ≤ E.card := by
  classical
  by_contra small
  let a : Fin k := ⟨0, by omega⟩
  let z : Fin k := ⟨k-1, by omega⟩
  have select (x : X) : ∃ e : Fin k → X, x ∈ V → e ∈ E ∧ e a = x := by
    by_cases hx : x ∈ V
    · obtain ⟨e, he⟩ := starts H (by omega) hx
      exact ⟨e, fun _ => he⟩
    · exact ⟨fun _ => x, fun h => (hx h).elim⟩
  choose rep rep_ok using select
  let C := V.image rep
  have sub : C ⊆ E := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    exact (rep_ok x hx).1
  have card : C.card = V.card := by
    apply Finset.card_image_iff.mpr
    intro x hx y hy eq
    exact (rep_ok x hx).2.symm.trans ((congrFun eq a).trans (rep_ok y hy).2)
  let q := (E \ C).toList.map (fun e => e z)
  have size : q.length ≤ k - 2 := by
    simp only [q, List.length_map, Finset.length_toList, Finset.card_sdiff_of_subset sub, card]
    omega
  obtain ⟨p, hp, step, pos⟩ :=
    schedule (fun x => rep x z) (show 0 < k - 2 by omega) V q size
  obtain ⟨e, he, inc⟩ := H.2.1 p hp
  have far : p (e a) + (k - 1) ≤ p (e z) := span inc (by omega) (k - 1) (by omega)
  have hz := (H.1.1 e he).2 z
  by_cases hc : e ∈ C
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
    rw [(rep_ok x hx).2] at far
    have near : p (rep x z) ≤ p x + (k - 2) := step x hx hz
    omega
  · have mem : e z ∈ q :=
      List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨he,hc⟩), rfl⟩
    obtain ⟨A,B,eq⟩ := List.mem_iff_append.mp mem
    have near := pos A (e z) B eq hz
    rw [eq, List.length_append, List.length_cons] at size
    omega

end Critical

end PropertyOFourEdges
