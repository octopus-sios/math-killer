import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Sum

/-!
Caro–Lauri–Zarb, Problem 7. A degree-monotone path can be read
in nondecreasing order. Five consecutive vertices suffice.

The lower bound uses the insertion obstructions and counts of Zixuan He
(doi:10.5281/zenodo.25122257), specialized and extended here; see PROOF.md.
Main statements: Graph.lower, Graph.upper, Graph.bounds, Graph.progressions.
-/
namespace DegreeMonotoneSaturationFive
open Finset

structure Graph (V : Type) where
  adj : V → V → Bool
  sym : ∀ {x y}, adj x y → adj y x
  irr : ∀ x, ¬ adj x x

structure Distinct {V : Type} (a b c d e : V) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  ae : a ≠ e
  bc : b ≠ c
  bd : b ≠ d
  be : b ≠ e
  cd : c ≠ d
  ce : c ≠ e
  de : d ≠ e

def HasFive {V : Type} (r : V → V → Prop) : Prop :=
  ∃ a b c d e, r a b ∧ r b c ∧ r c d ∧ r d e ∧ Distinct a b c d e

namespace Graph
variable {V : Type} (G : Graph V) [Fintype V]

def deg (x : V) := ∑ y, if G.adj x y then 1 else 0

def edges := (∑ x, G.deg x) / 2

def step (x y : V) := G.adj x y ∧ G.deg x ≤ G.deg y

def Endpt (u v x : V) := x = u ∨ x = v

def link (u v x y : V) := x = u ∧ y = v ∨ x = v ∧ y = u

variable [DecidableEq V]

/-- At a missing edge with distinct endpoints, precisely these two
degrees increase by one. -/
def up (u v x : V) := if x = u ∨ x = v then G.deg x + 1 else G.deg x

def after (u v x y : V) :=
  (G.adj x y ∨ link u v x y) ∧ G.up u v x ≤ G.up u v y

def Saturated : Prop :=
  ¬ HasFive G.step ∧ ∀ u v, u ≠ v → ¬ G.adj u v → HasFive (G.after u v)

variable {G} {a b c d e x y z u v : V}

omit [DecidableEq V] in
theorem hand (G : Graph V) : ∑ x, G.deg x = 2 * G.edges := by
  let A : SimpleGraph V := ⟨fun x y => G.adj x y, ⟨fun _ _ h => G.sym h⟩, ⟨G.irr⟩⟩
  let _ : DecidableRel A.Adj := fun x y => inferInstanceAs (Decidable (G.adj x y = true))
  have eq (x : V) : G.deg x = A.degree x := by
    rw [deg, sum_boole, Nat.cast_id, ← A.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    rfl
  unfold edges
  simp_rw [eq]
  rw [A.sum_degrees_eq_twice_card_edges]
  omega

omit [Fintype V] [DecidableEq V] in
lemma ne_of (h : G.adj a b) : a ≠ b := by
  rintro rfl
  exact G.irr _ h

omit [DecidableEq V] in
lemma pos (h : G.adj a b) : 1 ≤ G.deg a := by
  simp only [deg, sum_boole, Nat.cast_id]
  exact card_pos.mpr ⟨b, by simpa using h⟩

omit [DecidableEq V] in
lemma two (ha : G.adj a b) (hb : G.adj a c) (h : b ≠ c) : 2 ≤ G.deg a := by
  simp only [deg, sum_boole, Nat.cast_id]
  exact one_lt_card.mpr ⟨b, by simpa using ha, c, by simpa using hb, h⟩

omit [DecidableEq V] in
lemma only (ha : G.adj a b) (hb : G.adj a c) (h : G.deg a ≤ 1) : b = c := by
  by_contra hn
  exact (by have := two ha hb hn; omega : False)

lemma either (ha : G.adj a b) (hb : G.adj a c) (h : b ≠ c)
    (lo : G.deg a ≤ 2) (hy : G.adj a y) : y = b ∨ y = c := by
  have sub : ({b,c} : Finset V) ⊆ (univ.filter fun p => G.adj a p) := by
    simp [insert_subset_iff, ha, hb]
  have eq := eq_of_subset_of_card_le sub (by
    simp only [deg, sum_boole, Nat.cast_id] at lo
    simpa [h] using lo)
  have hy' : y ∈ ({b,c} : Finset V) := eq.symm ▸ (show y ∈ (univ.filter fun p => G.adj a p) from by simp [hy])
  simpa using hy'

omit [Fintype V] [DecidableEq V] in
lemma raw (h : G.adj x y ∨ link u v x y) (hx : ¬Endpt u v x) : G.adj x y := by
  rcases h with h | ⟨h,_⟩ | ⟨h,_⟩
  · exact h
  · exact (hx (.inl h)).elim
  · exact (hx (.inr h)).elim

omit [Fintype V] [DecidableEq V] in
lemma rev (h : G.adj x y ∨ link u v x y) : G.adj y x ∨ link u v y x := by
  unfold link at *
  rcases h with h | ⟨h,k⟩ | ⟨h,k⟩
  · exact .inl (G.sym h)
  · exact .inr (.inr ⟨k,h⟩)
  · exact .inr (.inl ⟨k,h⟩)

lemma down (h : G.after u v x y) (hy : ¬Endpt u v y) : G.step x y := by
  refine ⟨G.sym (raw (rev h.1) hy), ?_⟩
  have := h.2
  unfold up at this
  unfold Endpt at hy
  rw [ite_eq_right hy] at this
  split at this <;> omega

/-- Weak local maximum for the old degrees. -/
def Sink (G : Graph V) (x : V) := ∀ y, G.adj x y → G.deg y ≤ G.deg x

lemma restore (h : G.after u v x y) (hx : ¬Endpt u v x)
    (hs : Endpt u v y → G.Sink y) : G.step x y := by
  by_cases hy : Endpt u v y
  · have t := raw h.1 hx
    exact ⟨t, hs hy _ (G.sym t)⟩
  exact down h hy

lemma stop (h : G.after u v x y) (hx : Endpt u v x) (hs : G.Sink x) : Endpt u v y := by
  by_contra hy
  have := hs _ (down h hy).1
  have ht := h.2
  unfold Endpt at hx hy
  rw [up, ite_eq_left hx, up, ite_eq_right hy] at ht
  omega

omit [Fintype V] [DecidableEq V] in
lemma noThree (hx : Endpt u v x) (hy : Endpt u v y) (hz : Endpt u v z)
    (p : x ≠ y) (q : x ≠ z) (r : y ≠ z) : False := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with h | h <;> solve | exact p rfl | exact q h.symm | exact r h.symm

/-- A new path at two sinks has to finish with the inserted edge.
Record just the part needed for excluding short low runs. -/
def Tail (G : Graph V) (x y : V) :=
  ∃ a b c, G.step a b ∧ G.step b c ∧ G.step c x ∧ Distinct a b c x y ∧ G.deg x ≤ G.deg y

lemma sinks (sat : G.Saturated) (ne : u ≠ v) (miss : ¬G.adj u v)
    (hu : G.Sink u) (hv : G.Sink v) : G.Tail u v ∨ G.Tail v u := by
  obtain ⟨a,b,c,d,e,p,q,r,s,t⟩ := sat.2 u v ne miss
  have sn {x} (h : Endpt u v x) : G.Sink x := by rcases h with rfl | rfl <;> assumption
  have early {x y z} (f : G.after u v x y) (g : G.after u v y z)
      (i : x ≠ y) (j : x ≠ z) (k : y ≠ z) : ¬Endpt u v x := by
    intro h
    have m := stop f h (sn h)
    exact noThree h m (stop g m (sn m)) i j k
  have b0 := early q r t.bc t.bd t.cd
  have c0 := early r s t.cd t.ce t.de
  have P := down p b0
  have Q := down q c0
  have R := restore r c0 sn
  by_cases h : Endpt u v d
  · have k := stop s h (sn h)
    have le := s.2
    unfold Endpt at h k
    rw [up, ite_eq_left h, up, ite_eq_left k] at le
    have de := t.de
    rcases h with rfl | rfl <;> rcases k with h | h <;> subst e
    · exact (de rfl).elim
    · exact .inl ⟨_,_,_,P,Q,R,t,Nat.le_of_succ_le_succ le⟩
    · exact .inr ⟨_,_,_,P,Q,R,t,Nat.le_of_succ_le_succ le⟩
    · exact (de rfl).elim
  exact (sat.1 ⟨_,_,_,_,_,P,Q,R,restore s h sn,t⟩).elim

lemma small (sat : G.Saturated) (S : Finset V) (size : #S ≤ 4)
    (closed : ∀ x ∈ S, ∀ y, G.adj x y → y ∈ S)
    (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v) (miss : ¬G.adj u v) : False := by
  obtain ⟨a,b,c,d,e,p,q,r,s,t⟩ := sat.2 u v ne miss
  have inside {x} (h : Endpt u v x) : x ∈ S := by rcases h with rfl | rfl <;> assumption
  have f {x y} (h : G.adj x y ∨ link u v x y) (hx : x ∈ S) : y ∈ S := by
    rcases h with h | ⟨_,h⟩ | ⟨_,h⟩
    · exact closed _ hx _ h
    · exact inside (.inr h)
    · exact inside (.inl h)
  have g {x y} (h : G.after u v x y) : x ∈ S ↔ y ∈ S := ⟨f h.1, f (rev h.1)⟩
  by_cases ha : a ∈ S
  · have hb := (g p).mp ha
    have hc := (g q).mp hb
    have hd := (g r).mp hc
    have he := (g s).mp hd
    have h := card_le_card (show ({a,b,c,d,e} : Finset V) ⊆ S by simp [insert_subset_iff,ha,hb,hc,hd,he])
    simp [t.ab,t.ac,t.ad,t.ae,t.bc,t.bd,t.be,t.cd,t.ce,t.de] at h
    omega
  have hb := mt (g p).mpr ha
  have hc := mt (g q).mpr hb
  have hd := mt (g r).mpr hc
  have he := mt (g s).mpr hd
  exact sat.1 ⟨_,_,_,_,_,down p (mt inside hb),down q (mt inside hc),
    down r (mt inside hd),down s (mt inside he),t⟩

lemma stub (ab : G.adj a b) (bc : G.adj b c) (cd : G.adj c d) (ac : a ≠ c) (bd : b ≠ d)
    (la : G.deg a ≤ 1) (lb : G.deg b ≤ 2) (lc : G.deg c ≤ 2) : ¬G.Tail b d := by
  rintro ⟨x,y,z,_,q,r,t,_⟩
  rcases either (G.sym ab) bc ac lb (G.sym r.1) with rfl | rfl
  · exact t.bd (only (G.sym q.1) ab la)
  rcases either (G.sym bc) cd bd lc (G.sym q.1) with h | h
  · exact t.bd h
  · exact t.be h

lemma escape (sat : G.Saturated) (ab : G.adj a b) (bc : G.adj b c) (cd : G.adj c d)
    (de : G.adj d e) (t : Distinct a b c d e)
    (la : G.deg a ≤ 2) (lb : G.deg b ≤ 2) (lc : G.deg c ≤ 2) (ld : G.deg d ≤ 2) : False := by
  have B := two (G.sym ab) bc t.ac
  have C := two (G.sym bc) cd t.bd
  have D := two (G.sym cd) de t.ce
  have le : G.deg e ≤ 1 := by
    by_contra h
    exact sat.1 ⟨_,_,_,_,_,⟨ab,by omega⟩,⟨bc,by omega⟩,⟨cd,by omega⟩,⟨de,by omega⟩,t⟩
  have l : G.deg a ≤ 1 := by
    by_contra h
    exact sat.1 ⟨e,d,c,b,a,⟨G.sym de,by omega⟩,⟨G.sym cd,by omega⟩,⟨G.sym bc,by omega⟩,
      ⟨G.sym ab,by omega⟩,t.de.symm,t.ce.symm,t.be.symm,t.ae.symm,t.cd.symm,t.bd.symm,
      t.ad.symm,t.bc.symm,t.ac.symm,t.ab.symm⟩
  have miss : ¬G.adj b d := by
    intro h
    exact (either (G.sym ab) bc t.ac lb h).elim t.ad.symm t.cd.symm
  have sb : G.Sink b := by
    intro y h
    rcases either (G.sym ab) bc t.ac lb h with h | h <;> rw [h] <;> omega
  have sd : G.Sink d := by
    intro y h
    rcases either (G.sym cd) de t.ce ld h with h | h <;> rw [h] <;> omega
  exact (sinks sat t.bd miss sb sd).elim
    (stub ab bc cd t.ac t.bd l lb lc)
    (stub (G.sym de) (G.sym cd) (G.sym bc) t.ce.symm t.bd.symm le ld lc)

lemma lowFour (sat : G.Saturated) (ab : G.adj a b) (bc : G.adj b c) (cd : G.adj c d)
    (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d)
    (la : G.deg a ≤ 2) (lb : G.deg b ≤ 2) (lc : G.deg c ≤ 2) (ld : G.deg d ≤ 2) : False := by
  have i := ne_of ab
  have j := ne_of bc
  have k := ne_of cd
  have miss : ¬G.adj b d := by
    intro h
    exact (either (G.sym ab) bc ac lb h).elim ad.symm k.symm
  refine small sat {a,b,c,d} (by simp [i,j,k,ac,ad,bd]) ?_ (by simp) (by simp) bd miss
  intro x hx y hy
  by_contra h
  simp only [mem_insert, mem_singleton, not_or] at hx h
  rcases hx with rfl | rfl | rfl | rfl
  · exact escape sat (G.sym cd) (G.sym bc) (G.sym ab) hy
      ⟨k.symm,bd.symm,ad.symm,(Ne.symm h.2.2.2),j.symm,ac.symm,(Ne.symm h.2.2.1),i.symm,
        (Ne.symm h.2.1),(Ne.symm h.1)⟩ ld lc lb la
  · exact (either (G.sym ab) bc ac lb hy).elim h.1 h.2.2.1
  · exact (either (G.sym bc) cd bd lc hy).elim h.2.1 h.2.2.2
  · exact escape sat ab bc cd hy
      ⟨i,ac,ad,(Ne.symm h.1),j,bd,(Ne.symm h.2.1),k,(Ne.symm h.2.2.1),(Ne.symm h.2.2.2)⟩ la lb lc ld

lemma tailLow (sat : G.Saturated) (lo : G.deg u ≤ 2) : ¬ G.Tail u v := by
  rintro ⟨a,b,c,p,q,r,t,_⟩
  have C := r.2.trans lo
  have B := q.2.trans C
  exact lowFour sat p.1 q.1 r.1 t.ac t.ad t.bd (p.2.trans B) B C lo

lemma up_ge (G : Graph V) (u v x : V) : G.deg x ≤ G.up u v x := by
  unfold up
  split <;> omega

/-- A leaf, or isolate, has to see every local maximum of degree at least two. -/
lemma leafSink (sat : G.Saturated) (lo : G.deg u ≤ 1) (hi : 2 ≤ G.deg v)
    (sv : G.Sink v) : G.adj u v := by
  have ne : u ≠ v := by rintro rfl; omega
  by_contra miss
  obtain ⟨a,b,c,d,e,p,q,r,s,t⟩ := sat.2 u v ne miss
  have uv : G.up u v u ≤ 2 := by simp [up]; omega
  have vv : 3 ≤ G.up u v v := by simp [up]; omega
  have last {x y} (f : G.after u v x y) (i : x ≠ y) : x ≠ v := by
    rintro rfl
    have := (stop f (.inr rfl) sv).resolve_right i.symm
    have h := f.2
    rw [this] at h
    omega
  have middle {x y z} (f : G.after u v x y) (g : G.after u v y z)
      (i : x ≠ y) (j : x ≠ z) (k : y ≠ z) (m : z ≠ v) : ¬ Endpt u v y := by
    intro hy
    have yh := hy.resolve_right (last g k)
    have h1 := raw f.1 (fun h => (h.resolve_right (last f i) |>.trans yh.symm) |> i)
    have h2 := raw (rev g.1) (fun h => k (yh.trans (h.resolve_right m).symm))
    exact j (only (G.sym h1) (G.sym h2) (by rwa [yh]))
  have b0 := middle p q t.ab t.ac t.bc (last r t.cd)
  have c0 := middle q r t.bc t.bd t.cd (last s t.de)
  have P := down p b0
  have Q := down q c0
  by_cases hu : d = u
  · have C : G.deg c ≤ 2 := (G.up_ge u v c).trans (r.2.trans (by rw [hu]; exact uv))
    have B := Q.2.trans C
    exact lowFour sat P.1 Q.1 (raw r.1 c0) t.ac t.ad t.bd (P.2.trans B) B C (by rw [hu]; omega)
  have d0 : ¬Endpt u v d := fun h => hu (h.resolve_right (last s t.de))
  have R := down r d0
  by_cases eu : e = u
  · have D : G.deg d ≤ 2 := (G.up_ge u v d).trans (s.2.trans (by rw [eu]; exact uv))
    have C := R.2.trans D
    exact lowFour sat Q.1 R.1 (raw s.1 d0) t.bd t.be t.ce (Q.2.trans C) C D (by rw [eu]; omega)
  exact sat.1 ⟨_,_,_,_,_,P,Q,R,restore s d0 (fun h => (h.resolve_left eu).symm ▸ sv),t⟩

def Maximal (G : Graph V) (v : V) := ∀ x, G.deg x ≤ G.deg v

omit [DecidableEq V] in
lemma Maximal.sink (h : G.Maximal v) : G.Sink v := fun y _ => h y

lemma maxHigh (sat : G.Saturated) (n : 5 ≤ Fintype.card V) (h : G.Maximal v) :
    3 ≤ G.deg v := by
  by_contra! lo
  have allv (x : V) (ne : x ≠ v) : G.adj x v := by
    by_cases sn : G.Sink x
    · by_contra miss
      exact (sinks sat ne miss sn h.sink).elim
        (tailLow sat ((h x).trans (by omega))) (tailLow sat (by omega))
    unfold Sink at sn
    push Not at sn
    obtain ⟨y,hxy,lt⟩ := sn
    have := h y
    have xp := pos (G := G) (a := x) (b := y) hxy
    exact leafSink sat (by omega) (by omega) h.sink
  have hx : univ.filter (fun x => G.adj v x) = univ.erase v := by
    ext x
    by_cases eq : x = v
    · simp [eq,G.irr]
    · simp [eq,G.sym (allv x eq)]
  simp only [deg, sum_boole, Nat.cast_id, hx, card_erase_of_mem (mem_univ v), card_univ] at lo
  omega

omit [DecidableEq V] in
lemma maximum (G : Graph V) (n : 5 ≤ Fintype.card V) : ∃ v, G.Maximal v := by
  obtain ⟨v, _, h⟩ := exists_max_image univ G.deg (card_pos.mp (by rw [card_univ]; omega))
  exact ⟨v, fun x => h x (mem_univ x)⟩

lemma leaves (sat : G.Saturated) (mv : G.Maximal v) (hi : 3 ≤ G.deg v)
    (la : G.deg x ≤ 1) (lb : G.deg y ≤ 1) : x = y := by
  by_contra ne
  have p := leafSink sat la (by omega) mv.sink
  have q := leafSink sat lb (by omega) mv.sink
  have miss : ¬ G.adj x y := by
    intro h
    exact ne_of q (only h p la)
  have uniq {w} (h : G.Maximal w) : v = w :=
    only p (leafSink sat la (by have := h v; omega) h.sink) la
  obtain ⟨a,b,c,d,e,f,g,r,s,t⟩ := sat.2 x y ne miss
  have low {w} (h : Endpt x y w) : G.up x y w ≤ 2 := by
    rcases h with rfl | rfl <;> simp [up] <;> omega
  have touch {w z} (h : Endpt x y w) (adj : G.adj w z) : z = v := by
    rcases h with rfl | rfl
    · exact only adj p la
    · exact only adj q lb
  have back {w z} (h : G.after x y w z) (hz : Endpt x y z) : Endpt x y w := by
    by_contra hw
    have eq := touch hz (G.sym (raw h.1 hw))
    have l := (G.up_ge x y w).trans (h.2.trans (low hz))
    rw [eq] at l
    omega
  have c0 : ¬Endpt x y c := by
    intro h
    have m := back g h
    exact noThree (back f m) m h t.ab t.ac t.bc
  have d0 := mt (back r) c0
  have e0 := mt (back s) d0
  by_cases hb : Endpt x y b
  · have eq := touch hb (down g c0).1
    have L := (down r d0).2
    rw [eq] at L
    exact t.cd (eq.trans (uniq fun w => (mv w).trans L))
  exact sat.1 ⟨_,_,_,_,_,down f hb,down g c0,down r d0,down s e0,t⟩

def Bare (G : Graph V) (x : V) := ∀ y, G.adj x y → G.deg y ≤ 2

lemma lowSees (sat : G.Saturated) (mv : G.Maximal v) (hi : 3 ≤ G.deg v)
    (lo : G.deg x ≤ 2) : ¬G.Bare x := by
  intro h
  have miss : ¬G.adj x v := by intro f; have := h _ f; omega
  by_cases one : G.deg x ≤ 1
  · exact miss (leafSink sat one (by omega) mv.sink)
  have sn : G.Sink x := fun y f => (h y f).trans (by omega)
  rcases sinks sat (by rintro rfl; omega) miss sn mv.sink with a | ⟨_,_,_,_,_,_,_,le⟩
  · exact tailLow sat lo a
  omega

lemma noBareTail (sat : G.Saturated) (mv : G.Maximal v) (hi : 3 ≤ G.deg v)
    (hu : G.Bare x) : ¬G.Tail x y := by
  rintro ⟨a,b,c,p,q,r,t,_⟩
  have C := hu c (G.sym r.1)
  have B := q.2.trans C
  apply lowSees sat mv hi B
  intro w h
  rcases either (G.sym p.1) q.1 t.ac B h with h | h
  · rw [h]; exact p.2.trans B
  · rw [h]; exact C

lemma bareUnique (sat : G.Saturated) (mv : G.Maximal v) (hi : 3 ≤ G.deg v)
    (hx : G.Bare x) (hy : G.Bare y) : x = y := by
  by_contra ne
  have Hx : 3 ≤ G.deg x := by by_contra l; exact lowSees sat mv hi (by omega) hx
  have Hy : 3 ≤ G.deg y := by by_contra l; exact lowSees sat mv hi (by omega) hy
  have miss : ¬ G.adj x y := by intro h; have := hx y h; omega
  exact (sinks sat ne miss (fun w h => (hx w h).trans (by omega))
    (fun w h => (hy w h).trans (by omega))).elim
      (noBareTail sat mv hi hx) (noBareTail sat mv hi hy)

/-- With a leaf, no four-term old prefix can end at degree three.
It would have to end at a sink, hence at the unique maximum. -/
lemma prefixThree (sat : G.Saturated) (mv : G.Maximal v) (hi : 3 ≤ G.deg v)
    (lu : G.deg u ≤ 1) (p : G.step a b) (q : G.step b c) (r : G.step c d)
    (t : Distinct a b c d e) (h : G.deg d = 3) : False := by
  have B := r.2
  have A := q.2
  have P := p.2
  have sd : G.Sink d := by
    intro w f
    by_contra ht
    have ne (x) (l : G.deg x ≤ G.deg d) : x ≠ w := by rintro rfl; omega
    exact sat.1 ⟨_,_,_,_,_,p,q,r,⟨f,by omega⟩,t.ab,t.ac,t.ad,ne a (by omega),t.bc,
      t.bd,ne b (by omega),t.cd,ne c B,ne_of f⟩
  have hd := only (leafSink sat lu (by omega) sd) (leafSink sat lu (by omega) mv.sink) lu
  subst v
  have small (x) (ne : x ≠ d) : G.deg x ≤ 2 := by
    by_contra l
    have m : G.Maximal x := fun w => (mv w).trans (by omega)
    exact ne (only (leafSink sat lu (by omega) m.sink) (leafSink sat lu (by omega) sd) lu)
  apply lowSees sat mv hi (small b t.bd)
  intro w f
  rcases either (G.sym p.1) q.1 t.ac (small b t.bd) f with eq | eq
  · rw [eq]; exact small a t.ad
  · rw [eq]; exact small c t.cd

/-- In fact the low vertices are independent if there is a leaf.
The last-step case is the reason for the preceding prefix lemma. -/
lemma noPair (sat : G.Saturated) (mv : G.Maximal v) (hi : 3 ≤ G.deg v)
    (lu : G.deg u ≤ 1) (lo : G.deg x ≤ 2) (lw : G.deg y ≤ 2)
    (xy : G.adj x y) : False := by
  have lv := leafSink sat lu (by omega) mv.sink
  have xv : x ≠ v := by rintro rfl; omega
  have yv : y ≠ v := by rintro rfl; omega
  have dx : G.deg x = 2 := by
    by_contra h
    exact yv (only xy (leafSink sat (by omega) (by omega) mv.sink) (by omega))
  have ne : u ≠ x := by rintro rfl; omega
  have miss : ¬G.adj u x := fun f => xv (only f lv lu)
  obtain ⟨a,b,c,d,e,p,q,r,s,t⟩ := sat.2 u x ne miss
  have ux : G.up u x x = 3 := by simp [up,dx]
  have uu : G.up u x u ≤ 2 := by simp [up]; omega
  have start {z w} (f : G.after u x z w) : w ≠ u := by
    rintro rfl
    have le := f.2.trans uu
    rcases f.1 with h | ⟨_,h⟩ | ⟨h,_⟩
    · have eq := only (G.sym h) lv lu
      have m := (G.up_ge _ _ _).trans le
      rw [eq] at m
      omega
    · exact ne h
    · rw [h] at le; omega
  have bu := start p
  have cu := start q
  have du := start r
  have eu := start s
  have adj {w z} (f : G.after u x w z) (i : w ≠ u) (j : z ≠ u) : G.adj w z := by
    rcases f.1 with h | ⟨h,_⟩ | ⟨_,h⟩
    · exact h
    · contradiction
    · contradiction
  have last {w z} (f : G.after u x w z) (i : z ≠ u) (j : z ≠ x) (h : w = x) :
      3 ≤ G.deg z := by
    have le := f.2
    rw [h,ux,up,ite_eq_right (not_or.mpr ⟨i,j⟩)] at le
    exact le
  by_cases au : a = u
  · have bx : b = x := by
      by_contra no
      have eq := only (G.sym (raw (rev p.1) (not_or.mpr ⟨bu,no⟩))) (au.symm ▸ lv : G.adj a v)
        (by rwa [au])
      have L := (G.up_ge _ _ _).trans q.2
      rw [eq] at L
      by_cases ct : c = x
      · rw [ct,ux] at L
        have d0 := last r du (fun h => t.cd (ct.trans h.symm)) ct
        have dz := mv d
        have md : G.Maximal d := fun w => (mv w).trans (by omega)
        exact t.bd (eq.trans (only lv (leafSink sat lu (by omega) md.sink) lu))
      rw [up,ite_eq_right (not_or.mpr ⟨cu,ct⟩)] at L
      have mc : G.Maximal c := fun w => (mv w).trans L
      exact t.bc (eq.trans (only lv (leafSink sat lu (by omega) mc.sink) lu))
    have cx : c ≠ x := fun h => t.bc (bx.trans h.symm)
    have nd : ¬Endpt u x d := not_or.mpr ⟨du, fun h => t.bd (bx.trans h.symm)⟩
    have ne' : ¬Endpt u x e := not_or.mpr ⟨eu, fun h => t.be (bx.trans h.symm)⟩
    have C := last q cu cx bx
    have R := down r nd
    have S := down s ne'
    have D := C.trans R.2
    have E := D.trans S.2
    have diff {w} (k : 3 ≤ G.deg w) : y ≠ w := by rintro rfl; omega
    exact sat.1 ⟨y,b,c,d,e,⟨by rw [bx]; exact G.sym xy,by rw [bx]; omega⟩,
      ⟨adj q bu cu, by rw [bx]; omega⟩,R,S,by rw [bx]; exact (ne_of xy).symm,
      diff C,diff D,diff E,t.bc,t.bd,t.be,t.cd,t.ce,t.de⟩
  have mid {w z k} (f : G.after u x w z) (g : G.after u x z k) (i : w ≠ u)
      (j : z ≠ u) (m : k ≠ u) (n : z ≠ k) (l : w ≠ k) : G.step w z := by
    by_cases zx : z = x
    · have high := last g m (fun h => n (zx.trans h.symm)) zx
      have h := adj f i j
      refine ⟨h,?_⟩
      rw [zx] at h ⊢
      have a1 := adj g j m
      rw [zx] at a1
      have ky : k ≠ y := by rintro rfl; omega
      have wy := (either a1 xy ky lo (G.sym h)).resolve_left l
      rw [wy]
      omega
    exact down f (not_or.mpr ⟨j,zx⟩)
  have P := mid p q au bu cu t.bc t.ac
  have Q := mid q r bu cu du t.cd t.bd
  have R := mid r s cu du eu t.de t.ce
  by_cases ex : e = x
  · have D := (G.up_ge _ _ _).trans s.2
    rw [ex,ux] at D
    by_cases de : G.deg d = 3
    · exact prefixThree sat mv hi lu P Q R t de
    exact sat.1 ⟨_,_,_,_,_,P,Q,R,⟨adj s du eu, by rw [ex]; omega⟩,t⟩
  exact sat.1 ⟨_,_,_,_,_,P,Q,R,down s (not_or.mpr ⟨eu,ex⟩),t⟩

section Counting
variable (G)

/-- The graph retaining just high-high edges, with all vertices kept. -/
def core : Graph V where
  adj x y := decide (3 ≤ G.deg x ∧ 3 ≤ G.deg y ∧ G.adj x y)
  sym := by
    intro x y h
    simp only [decide_eq_true_eq] at *
    exact ⟨h.2.1,h.1,G.sym h.2.2⟩
  irr := by intro x; simp [G.irr]

def high := univ.filter (fun x => 3 ≤ G.deg x)
def leaf := univ.filter (fun x => G.deg x ≤ 1)
def mass := ∑ x ∈ G.high, G.deg x

omit [DecidableEq V] in
lemma total (noZero : ∀ x, 1 ≤ G.deg x) :
    2 * G.edges + #G.leaf + 2 * #G.high = 2 * Fintype.card V + G.mass := by
  rw [← hand, mass, high, leaf, sum_filter, card_eq_sum_ones (s := univ.filter _),
    card_eq_sum_ones (s := univ.filter _), sum_filter, sum_filter, Finset.mul_sum,
    ← card_univ, card_eq_sum_ones (s := univ), Finset.mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have := noZero x
  split_ifs <;> omega

omit [DecidableEq V] in
lemma highMass : 3 * #G.high ≤ G.mass := by
  calc
    _ = ∑ _x ∈ G.high, 3 := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun _ h => (mem_filter.mp h).2

omit [DecidableEq V] in
lemma mass_eq : G.mass = ∑ x, ∑ y, if 3 ≤ G.deg y ∧ G.adj x y then 1 else 0 := by
  rw [mass, high, sum_filter, sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : 3 ≤ G.deg x
  · rw [ite_eq_left h,deg]
    simp only [deg, sum_boole, Nat.cast_id] at h
    apply sum_congr rfl
    intro y _
    simp [h, show G.adj y x ↔ G.adj x y from ⟨G.sym,G.sym⟩]
  simp [h]

omit [DecidableEq V] in
lemma independent_low (indep : ∀ {x y}, G.deg x ≤ 2 → G.deg y ≤ 2 → G.adj x y → False) :
    2 * G.edges + 2 * G.core.edges = G.mass + G.mass := by
  have eq := G.mass_eq
  conv_rhs => arg 2; rw [eq]
  rw [← hand, ← hand, mass, high, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : 3 ≤ G.deg x
  · rw [ite_eq_left h]
    congr 1
    rw [deg]
    simp only [core,decide_eq_true_eq,h,true_and]
  rw [ite_eq_right h]
  have zero : G.core.deg x = 0 := by rw [deg]; simp [core,h]
  rw [zero,Nat.add_zero,Nat.zero_add,deg]
  apply sum_congr rfl
  intro y _
  by_cases e : G.adj x y
  · have l : 3 ≤ G.deg y := by by_contra; exact indep (by omega) (by omega) e
    simp [l,e]
  simp [e]

omit [DecidableEq V] in
lemma incidence (seen : ∀ x, G.deg x ≤ 2 → ¬G.Bare x) :
    Fintype.card V + 2 * G.core.edges ≤ G.mass + #G.high := by
  have eq := G.mass_eq
  rw [eq, ← hand, high, card_eq_sum_ones (s := univ.filter _), sum_filter,
    ← card_univ, card_eq_sum_ones (s := univ), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases h : 3 ≤ G.deg x
  · rw [deg]
    simp [core,h,add_comm]
  have b := seen x (by omega)
  unfold Bare at b
  push Not at b
  obtain ⟨y,e,d⟩ := b
  have l : 1 ≤ ∑ y, if 3 ≤ G.deg y ∧ G.adj x y then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _,d,e⟩⟩
  rw [deg]
  simpa [core,h] using l

lemma core_bound (sat : G.Saturated) (mv : G.Maximal v) (hi : 3 ≤ G.deg v) :
    #G.high ≤ 2 * G.core.edges + 1 := by
  let B := G.high.filter (fun x => G.core.deg x = 0)
  have one : #B ≤ 1 := by
    have bare (x) (hx : x ∈ B) : G.Bare x := by
      obtain ⟨h,zero⟩ := mem_filter.mp hx
      have hh := (mem_filter.mp h).2
      intro y f
      by_contra lo
      have e : G.core.adj x y := by simp [core,hh,f,show 3 ≤ G.deg y by omega]
      have := pos e
      omega
    exact card_le_one.mpr fun x hx y hy => bareUnique sat mv hi (bare x hx) (bare y hy)
  calc
    #G.high ≤ (∑ x ∈ G.high, G.core.deg x) + #B := by
      unfold B
      rw [card_eq_sum_ones (s := G.high.filter _), sum_filter, ← sum_add_distrib,
        card_eq_sum_ones (s := G.high)]
      exact sum_le_sum fun x _ => by split <;> omega
    _ ≤ _ := by
      rw [← hand]
      exact Nat.add_le_add (sum_le_sum_of_subset (subset_univ _)) one

/-- Count edges to strictly higher neighbours. With a leaf, all
high vertices except its neighbour have one. -/
def climbs (x y : V) := if 3 ≤ G.deg x ∧ G.deg x < G.deg y ∧ G.adj x y then 1 else 0

omit [DecidableEq V] in
lemma climbs_le : ∑ x, ∑ y, G.climbs x y ≤ G.core.edges := by
  have h : (∑ x, ∑ y, G.climbs x y) + (∑ x, ∑ y, G.climbs y x) ≤ 2 * G.core.edges := by
    rw [← hand, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [deg, ← sum_add_distrib]
    apply sum_le_sum
    intro y _
    simp only [climbs,core,decide_eq_true_eq]
    have : G.adj y x ↔ G.adj x y := ⟨G.sym,G.sym⟩
    split_ifs <;> grind
  rw [sum_comm (f := fun x y => G.climbs y x)] at h
  omega

lemma with_leaf (sat : G.Saturated) (mv : G.Maximal v) (hi : 3 ≤ G.deg v)
    (lu : G.deg u ≤ 1) :
    #G.high ≤ G.core.edges + 1 ∧ (#G.high ≤ 1 ∨ 3 * #G.high < G.mass) := by
  have rises (x) (hx : x ∈ G.high) (ne : x ≠ v) : ∃ y, G.adj x y ∧ G.deg x < G.deg y := by
    have h : 3 ≤ G.deg x := (mem_filter.mp hx).2
    have s : ¬ G.Sink x := fun t => ne
      (only (leafSink sat lu (by omega) t) (leafSink sat lu (by omega) mv.sink) lu)
    unfold Sink at s
    push Not at s
    exact s
  constructor
  · have l : #(G.high.erase v) ≤ G.core.edges := by
      calc
        _ ≤ ∑ x ∈ G.high.erase v, ∑ y, G.climbs x y := by
          rw [card_eq_sum_ones]
          apply sum_le_sum
          intro x h
          obtain ⟨ne,hx⟩ := mem_erase.mp h
          obtain ⟨y,e,d⟩ := rises x hx ne
          unfold climbs
          rw [sum_boole, Nat.cast_id]
          exact card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2,d,e⟩⟩
        _ ≤ ∑ x, ∑ y, G.climbs x y := sum_le_sum_of_subset (subset_univ _)
        _ ≤ _ := G.climbs_le
    rw [card_erase_of_mem (by simp [high,hi])] at l
    omega
  by_cases h : #G.high ≤ 1
  · exact .inl h
  obtain ⟨x,hx,ne⟩ := exists_mem_ne (Nat.lt_of_not_ge h) v
  obtain ⟨y,_,lt⟩ := rises x hx ne
  have Hx : 3 ≤ G.deg x := (mem_filter.mp hx).2
  have := mv y
  right
  calc
    _ = ∑ _x ∈ G.high, 3 := by simp [mul_comm]
    _ < _ := sum_lt_sum (fun _ hw => (mem_filter.mp hw).2) ⟨v, by simp [high,hi], by omega⟩

/-- Lower half of the bound, allowing leaves, disconnected graphs, and
arbitrary maximum degree-monotone path order below five. -/
theorem lower (sat : G.Saturated) (n : 5 ≤ Fintype.card V) :
    7 * Fintype.card V ≤ 6 * G.edges := by
  obtain ⟨v,mv⟩ := G.maximum (by omega)
  have hi := maxHigh sat (by omega) mv
  have t := G.total (fun x => by
    by_cases h : G.deg x ≤ 1
    · exact pos (leafSink sat h (by omega) mv.sink)
    omega)
  have h := G.highMass
  have i := G.incidence (fun _ lo => lowSees sat mv hi lo)
  have b := G.core_bound sat mv hi
  by_cases L : #G.leaf = 0
  · by_cases eq : 3 * #G.high = G.mass
    · have h' : G.edges ≤ Fintype.card V + G.core.edges := by omega
      omega
    omega
  have l : #G.leaf ≤ 1 := card_le_one.mpr fun _ hx _ hy =>
    leaves sat mv hi (mem_filter.mp hx).2 (mem_filter.mp hy).2
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero L)
  have w := G.with_leaf sat mv hi (mem_filter.mp hu).2
  have j := G.independent_low (noPair sat mv hi (mem_filter.mp hu).2)
  omega

end Counting

/-- Small finite blocks are checked by searching strictly for five
distinct vertices and pruning at each failed step. -/
def scan (xs : List V) (r : V → V → Prop) [DecidableRel r] :=
  xs.any fun a => xs.any fun b => decide (r a b ∧ a ≠ b) &&
    xs.any fun c => decide (r b c ∧ a ≠ c ∧ b ≠ c) &&
    xs.any fun d => decide (r c d ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d) &&
    xs.any fun e => decide (r d e ∧ a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e)

omit [Fintype V] in
lemma scan_iff (xs : List V) (all : ∀ a, a ∈ xs) (r : V → V → Prop) [DecidableRel r] :
    scan xs r ↔ HasFive r := by
  simp only [scan,List.any_eq_true,all,true_and,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,⟨p,i⟩,c,⟨q,j,k⟩,d,⟨r',l,m,n⟩,e,s,o,u,v,w⟩
    exact ⟨a,b,c,d,e,p,q,r',s,i,j,l,o,k,m,u,n,v,w⟩
  rintro ⟨a,b,c,d,e,p,q,r',s,t⟩
  exact ⟨a,b,⟨p,t.ab⟩,c,⟨q,t.ac,t.bc⟩,d,⟨r',t.ad,t.bd,t.cd⟩,e,s,t.ae,t.be,t.ce,t.de⟩

instance (G : Graph V) : DecidableRel G.step := fun _ _ => by unfold step; infer_instance

instance (G : Graph V) (u v : V) : DecidableRel (G.after u v) :=
  fun _ _ => by unfold after link; infer_instance

def certify (G : Graph V) (xs : List V) (m : ℕ) :=
  decide (G.edges = m) && !scan xs G.step &&
    xs.all fun u => xs.all fun v =>
      decide (u = v) || G.adj u v || scan xs (G.after u v)

lemma certified (xs : List V) (all : ∀ a, a ∈ xs) (m : ℕ) (h : G.certify xs m) :
    G.edges = m ∧ G.Saturated := by
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true,
    all,true_implies,Bool.or_eq_true] at h
  refine ⟨h.1.1,fun t => ?_,fun u v ne miss => ?_⟩
  · have := (scan_iff xs all _).mpr t
    simp [this] at h
  · exact (scan_iff xs all _).mp ((h.2 u v).resolve_left (by simp [ne,miss]))

def block {n : ℕ} (a : Nat → List Nat)
    (ok : ∀ x y : Fin n, (y.val ∈ a x.val → x.val ∈ a y.val) ∧ x.val ∉ a x.val) :
    Graph (Fin n) where
  adj x y := decide (y.val ∈ a x.val)
  sym := by intro x y h; simpa using (ok x y).1 (by simpa using h)
  irr := by intro x; simpa using (ok x x).2

section Union
variable {W U : Type} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]

open Sum

def unionG (G : Graph V) (J : Graph W) : Graph (V ⊕ W) where
  adj
    | inl x, inl y => G.adj x y
    | inr x, inr y => J.adj x y
    | _, _ => false
  sym := by
    rintro (a|a) (b|b) h
    · exact G.sym h
    · contradiction
    · contradiction
    · exact J.sym h
  irr := by rintro (x|x); exact G.irr _; exact J.irr _

local infixr:65 " ⊞ " => unionG

omit [DecidableEq V] [DecidableEq W] in
@[simp] lemma leftDeg (G : Graph V) (J : Graph W) (x : V) :
    (G ⊞ J).deg (inl x) = G.deg x := by
  rw [deg,Fintype.sum_sum_type]
  simp only [unionG,Bool.false_eq_true,ite_false,sum_const_zero,Nat.add_zero]
  rfl

omit [DecidableEq V] [DecidableEq W] in
@[simp] lemma rightDeg (G : Graph V) (J : Graph W) (x : W) :
    (G ⊞ J).deg (inr x) = J.deg x := by
  rw [deg,Fintype.sum_sum_type]
  simp only [unionG,Bool.false_eq_true,ite_false,sum_const_zero,Nat.zero_add]
  rfl

omit [DecidableEq V] [DecidableEq W] in
lemma addEdges (G : Graph V) (J : Graph W) : (G ⊞ J).edges = G.edges + J.edges := by
  have h := (G ⊞ J).hand
  simp only [Fintype.sum_sum_type,leftDeg,rightDeg,G.hand,J.hand] at h
  omega

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
lemma send {p : V → V → Prop} {q : W → W → Prop}
    (f : V → W) (inj : Function.Injective f) (s : ∀ a b, p a b → q (f a) (f b))
    (h : HasFive p) : HasFive q := by
  obtain ⟨a,b,c,d,e,l,m,n,o,t⟩ := h
  exact ⟨_,_,_,_,_,s _ _ l,s _ _ m,s _ _ n,s _ _ o,
    inj.ne t.ab,inj.ne t.ac,inj.ne t.ad,inj.ne t.ae,inj.ne t.bc,inj.ne t.bd,inj.ne t.be,
    inj.ne t.cd,inj.ne t.ce,inj.ne t.de⟩

lemma transfer {J : Graph W} (f : V → W) (inj : Function.Injective f)
    (adj : ∀ a b, G.adj a b → J.adj (f a) (f b)) (dg : ∀ a, J.deg (f a) = G.deg a)
    (h : HasFive (G.after u v)) : HasFive (J.after (f u) (f v)) := by
  apply send f inj _ h
  intro a b hab
  simp only [after,link,up,inj.eq_iff,dg]
  exact ⟨hab.1.imp_left (adj _ _),hab.2⟩

lemma swapAfter (h : HasFive (G.after u v)) : HasFive (G.after v u) := by
  apply send id Function.injective_id _ h
  intro a b p
  simpa only [after,link,up,or_comm,id_eq] using p

def Cross (G : Graph V) (J : Graph W) :=
  ∀ u v, HasFive ((G ⊞ J).after (inl u) (inr v))

lemma combine {J : Graph W} (s : G.Saturated) (t : J.Saturated) (h : G.Cross J) :
    (G ⊞ J).Saturated := by
  constructor
  · rintro ⟨a,b,c,d,e,p,q,r,u,w⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
      simp only [step,leftDeg,rightDeg] at p q r u <;>
      simp only [unionG,Bool.false_eq_true,false_and] at p q r u
    · exact s.1 ⟨_,_,_,_,_,p,q,r,u,(fun i => w.ab (congrArg _ i)),(fun i => w.ac (congrArg _ i)),
        (fun i => w.ad (congrArg _ i)),(fun i => w.ae (congrArg _ i)),(fun i => w.bc (congrArg _ i)),(fun i => w.bd (congrArg _ i)),
        (fun i => w.be (congrArg _ i)),(fun i => w.cd (congrArg _ i)),(fun i => w.ce (congrArg _ i)),(fun i => w.de (congrArg _ i))⟩
    · exact t.1 ⟨_,_,_,_,_,p,q,r,u,(fun i => w.ab (congrArg _ i)),(fun i => w.ac (congrArg _ i)),
        (fun i => w.ad (congrArg _ i)),(fun i => w.ae (congrArg _ i)),(fun i => w.bc (congrArg _ i)),(fun i => w.bd (congrArg _ i)),
        (fun i => w.be (congrArg _ i)),(fun i => w.cd (congrArg _ i)),(fun i => w.ce (congrArg _ i)),(fun i => w.de (congrArg _ i))⟩
  rintro (a|a) (b|b) ne miss
  · exact transfer inl inl_injective (fun _ _ h => h) (leftDeg G J)
      (s.2 a b (fun h => ne (by rw [h])) miss)
  · exact h a b
  · exact swapAfter (h b a)
  · exact transfer inr inr_injective (fun _ _ h => h) (rightDeg G J)
      (t.2 a b (fun h => ne (by rw [h])) miss)

lemma crossUnion {J : Graph W} {K : Graph U} (h : G.Cross J) (k : G.Cross K) :
    G.Cross (J ⊞ K) := by
  rintro x (y|y)
  · exact transfer (Sum.map id (inl : W → W ⊕ U)) (by
        rintro (a|a) (b|b) <;> simp)
      (by rintro (a|a) (b|b) <;> exact fun e => e)
      (by rintro (a|a) <;> simp) (h x y)
  · exact transfer (Sum.map id (inr : U → W ⊕ U)) (by
        rintro (a|a) (b|b) <;> simp)
      (by rintro (a|a) (b|b) <;> exact fun e => e)
      (by rintro (a|a) <;> simp) (k x y)

def bridges (G : Graph V) (J : Graph W) (xs : List V) (ys : List W) :=
  xs.all fun x => ys.all fun y =>
    scan (xs.map inl ++ ys.map inr) ((G ⊞ J).after (inl x) (inr y))

lemma checkCross {J : Graph W} (xs : List V) (ys : List W) (l : ∀ x, x ∈ xs)
    (r : ∀ y, y ∈ ys) (h : G.bridges J xs ys) : G.Cross J := by
  intro u v
  apply (scan_iff (xs.map inl ++ ys.map inr) (by rintro (x|x) <;> simp [l,r]) _).mp
  exact List.all_eq_true.mp (List.all_eq_true.mp h _ (l u)) _ (r v)

end Union

set_option maxHeartbeats 1500000

def four : Graph (Fin 4) := block (fun x => match x with
  | 0 => [1,2,3]
  | 1 => [0,2,3]
  | 2 => [0,1,3]
  | 3 => [0,1,2]
  | _ => []) (by decide +kernel)

lemma four_sat : four.edges = 6 ∧ four.Saturated := by
  apply certified (List.finRange 4) (by decide +kernel)
  decide +kernel

def ladder : Graph (Fin 6) := block (fun x => match x with
  | 0 => [1,2,4]
  | 1 => [0,3,5]
  | 2 => [0,3]
  | 3 => [1,2]
  | 4 => [0,5]
  | 5 => [1,4]
  | _ => []) (by decide +kernel)

lemma ladder_sat : ladder.edges = 7 ∧ ladder.Saturated := by
  apply certified (List.finRange 6) (by decide +kernel)
  decide +kernel

def seven : Graph (Fin 7) := block (fun x => match x with
  | 0 => [1,2,3]
  | 1 => [0,4,5]
  | 2 => [0,4,6]
  | 3 => [0,5,6]
  | 4 => [1,2]
  | 5 => [1,3]
  | 6 => [2,3]
  | _ => []) (by decide +kernel)

lemma seven_sat : seven.edges = 9 ∧ seven.Saturated := by
  apply certified (List.finRange 7) (by decide +kernel)
  decide +kernel

def eight : Graph (Fin 8) := block (fun x => match x with
  | 0 => [1,2,3,4]
  | 1 => [0,2,5]
  | 2 => [0,1,6]
  | 3 => [0,5,7]
  | 4 => [0,6,7]
  | 5 => [1,3]
  | 6 => [2,4]
  | 7 => [3,4]
  | _ => []) (by decide +kernel)

lemma eight_sat : eight.edges = 11 ∧ eight.Saturated := by
  apply certified (List.finRange 8) (by decide +kernel)
  decide +kernel

def nine : Graph (Fin 9) := block (fun x => match x with
  | 0 => [1,2,6]
  | 1 => [0,2,7]
  | 2 => [0,1,8]
  | 3 => [4,5,6]
  | 4 => [3,5,7]
  | 5 => [3,4,8]
  | 6 => [0,3]
  | 7 => [1,4]
  | 8 => [2,5]
  | _ => []) (by decide +kernel)

lemma nine_sat : nine.edges = 12 ∧ nine.Saturated := by
  apply certified (List.finRange 9) (by decide +kernel)
  decide +kernel

def special : Graph (Fin 9) := block (fun x => match x with
  | 0 => [1,2,3,4]
  | 1 => [0,5,7]
  | 2 => [0,6,8]
  | 3 => [0,4]
  | 4 => [0,3]
  | 5 => [1,6]
  | 6 => [2,5]
  | 7 => [1,8]
  | 8 => [2,7]
  | _ => []) (by decide +kernel)

lemma special_sat : special.edges = 11 ∧ special.Saturated := by
  apply certified (List.finRange 9) (by decide +kernel)
  decide +kernel

def eleven : Graph (Fin 11) := block (fun x => match x with
  | 0 => [1,2,3,4]
  | 1 => [0,5,6]
  | 2 => [0,5,6]
  | 3 => [0,7,9]
  | 4 => [0,8,10]
  | 5 => [1,2]
  | 6 => [1,2]
  | 7 => [3,8]
  | 8 => [4,7]
  | 9 => [3,10]
  | 10 => [4,9]
  | _ => []) (by decide +kernel)

lemma eleven_sat : eleven.edges = 14 ∧ eleven.Saturated := by
  apply certified (List.finRange 11) (by decide +kernel)
  decide +kernel

lemma four_cross : ladder.Cross four := by
  apply checkCross (List.finRange 6) (List.finRange 4) (by decide +kernel) (by decide +kernel)
  decide +kernel

lemma ladder_cross : ladder.Cross ladder := by
  apply checkCross (List.finRange 6) (List.finRange 6) (by decide +kernel) (by decide +kernel)
  decide +kernel

lemma seven_cross : ladder.Cross seven := by
  apply checkCross (List.finRange 6) (List.finRange 7) (by decide +kernel) (by decide +kernel)
  decide +kernel

lemma eight_cross : ladder.Cross eight := by
  apply checkCross (List.finRange 6) (List.finRange 8) (by decide +kernel) (by decide +kernel)
  decide +kernel

lemma nine_cross : ladder.Cross nine := by
  apply checkCross (List.finRange 6) (List.finRange 9) (by decide +kernel) (by decide +kernel)
  decide +kernel

lemma eleven_cross : ladder.Cross eleven := by
  apply checkCross (List.finRange 6) (List.finRange 11) (by decide +kernel) (by decide +kernel)
  decide +kernel

/-- Size pairs over all finite vertex types. -/
def Feasible (n m : ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Graph V),
    Fintype.card V = n ∧ G.edges = m ∧ G.Saturated

/-- h(n,5) = m, including attainment. -/
def Minimum (n m : ℕ) := IsLeast {k | Feasible n k} m

/-- Repeatedly add the six-vertex ladder, with all internal and bridge
tests preserved by embeddings that preserve degrees. -/
lemma copies (G : Graph V) {n m : ℕ} (size : Fintype.card V = n)
    (sat : G.edges = m ∧ G.Saturated) (cross : ladder.Cross G) (j : ℕ) :
    Feasible (n + 6*j) (m + 7*j) := by
  induction j generalizing V n m with
  | zero => exact ⟨V,_,_,G,size,sat⟩
  | succ j ih =>
    have h := ih (unionG ladder G) (n := n+6) (m := m+7)
      (by simp [Fintype.card_sum,size,add_comm])
      ⟨by rw [addEdges,ladder_sat.1,sat.1,add_comm],combine ladder_sat.2 sat.2 cross⟩
      (crossUnion ladder_cross cross)
    rwa [show n + 6*(j+1) = n+6 + 6*j by omega, show m + 7*(j+1) = m+7 + 7*j by omega]

/-- The upper values for all n ≥ 6. The lower proof here establishes
optimality on the progressions specified below, not in every residue. -/
def target (n : ℕ) :=
  if n = 9 then 11 else n + n/6 + (if n%6 = 0 then 0 else if n%6 = 1 then 1 else 2)

theorem upper (n : ℕ) (hn : 6 ≤ n) : Feasible n (target n) := by
  by_cases eq : n = 9
  · subst n
    exact ⟨Fin 9,_,_,special,Fintype.card_fin _,special_sat⟩
  have split : n%6 = 0 ∨ n%6 = 1 ∨ n%6 = 2 ∨ n%6 = 3 ∨ n%6 = 4 ∨ n%6 = 5 := by omega
  unfold target
  rw [ite_eq_right eq]
  rcases split with h|h|h|h|h|h
  · have t := copies ladder (Fintype.card_fin _) ladder_sat ladder_cross (n/6-1)
    simp only [h,ite_true]
    convert t using 1 <;> omega
  · have t := copies seven (Fintype.card_fin _) seven_sat seven_cross (n/6-1)
    convert t using 1 <;> first | omega | split_ifs <;> omega
  · have t := copies eight (Fintype.card_fin _) eight_sat eight_cross (n/6-1)
    convert t using 1 <;> first | omega | split_ifs <;> omega
  · have t := copies nine (Fintype.card_fin _) nine_sat nine_cross (n/6-1)
    convert t using 1 <;> first | omega | split_ifs <;> omega
  · have t := copies four (Fintype.card_fin _) four_sat four_cross (n/6)
    convert t using 1 <;> first | omega | split_ifs <;> omega
  · have t := copies eleven (Fintype.card_fin _) eleven_sat eleven_cross (n/6-1)
    convert t using 1 <;> first | omega | split_ifs <;> omega

theorem bounds (n : ℕ) (hn : 6 ≤ n) :
    ∃ m, Minimum n m ∧ 7*n ≤ 6*m ∧ 6*m ≤ 7*n + 10 := by
  classical
  have h : ∃ m, Feasible n m := ⟨_,upper n (by omega)⟩
  refine ⟨Nat.find h, ⟨Nat.find_spec h, fun _ k => Nat.find_min' h k⟩, ?_, ?_⟩
  · obtain ⟨V,_,_,G,hv,he,s⟩ := Nat.find_spec h
    have := G.lower s (by omega)
    omega
  have := Nat.find_min' h (upper n (by omega))
  unfold target at this
  split_ifs at this <;> omega

theorem progressions (n : ℕ) (hn : 6 ≤ n) (r : n%6 = 0 ∨ n%6 = 1 ∨ n = 9) :
    Minimum n ((7*n + 5)/6) := by
  constructor
  · rw [show (7*n+5)/6 = target n by unfold target; split_ifs <;> omega]
    exact upper n (by omega)
  rintro m ⟨V,_,_,G,hv,he,s⟩
  have := G.lower s (by omega)
  omega

end Graph
end DegreeMonotoneSaturationFive
