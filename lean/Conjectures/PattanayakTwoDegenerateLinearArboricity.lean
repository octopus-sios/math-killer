import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Push

/-! The sharpness example for the *strong* dense-case bound (not a
counterexample to two linear forests). Edge indices 0,1,2 give the central
triangle, followed by the three triples of petal edges. Degrees and degeneracy
are computed on the finite simple undirected graph itself. -/

namespace PattanayakTwoDegenerateLinearArboricity

abbrev V := Fin 9
abbrev E := Fin 12

def ends (i : E) : V × V :=
  match i.val with
  | 0 => (0,1) | 1 => (1,2) | 2 => (2,0)
  | 3 => (0,3) | 4 => (0,4) | 5 => (3,4)
  | 6 => (1,5) | 7 => (1,6) | 8 => (5,6)
  | 9 => (2,7) | 10 => (2,8) | _ => (7,8)

/-- The adjacency-with-edge-index lists, audited against `ends` below. -/
def nbr (v : V) : List (V × E) :=
  match v.val with
  | 0 => [(1,0),(2,2),(3,3),(4,4)]
  | 1 => [(0,0),(2,1),(5,6),(6,7)]
  | 2 => [(1,1),(0,2),(7,9),(8,10)]
  | 3 => [(0,3),(4,5)] | 4 => [(0,4),(3,5)]
  | 5 => [(1,6),(6,8)] | 6 => [(1,7),(5,8)]
  | 7 => [(2,9),(8,11)] | _ => [(2,10),(7,11)]

theorem adjacency_checked : (∀ v : V, ((nbr v).map Prod.fst).Nodup) ∧
    (∀ v : V, ∀ w : V, ∀ e : E, (w,e) ∈ nbr v ↔ ends e = (v,w) ∨ ends e = (w,v)) ∧
    (∀ e : E, (ends e).1 ≠ (ends e).2) := by decide

def degIn (use : E → Bool) (S : Finset V) (v : V) : Nat :=
  (((nbr v).toFinset).filter fun p => use p.2 = true ∧ p.1 ∈ S).card

/-- Every nonempty induced subgraph has a vertex of degree at most k. -/
def Degenerate (use : E → Bool) (k : Nat) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, degIn use S v ≤ k

private theorem deg_le {f g : E → Bool} {S T : Finset V} (v : V)
    (hf : ∀ e, f e = true → g e = true) (hs : S ⊆ T) :
    degIn f S v ≤ degIn g T v := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hm, he, hn⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hm, hf _ he, hs hn⟩

private theorem of_rank (f : E → Bool) (r : V → Nat) (k : Nat)
    (h : ∀ v, degIn f (Finset.univ.filter fun w => r v ≤ r w) v ≤ k) :
    Degenerate f k := by
  intro S hS
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image r hS
  refine ⟨v, hv, (deg_le v (fun _ h' => h') ?_).trans (h v)⟩
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin w hw⟩

def colorsAt (c : E → Bool) (v : V) : List Bool := (nbr v).map fun p => c p.2

/-- A finite forest is exactly a 1-degenerate graph. In addition each
color has degree at most two; hence its components are paths. -/
def Linear (c : E → Bool) : Prop :=
  (∀ v b, (colorsAt c v).count b ≤ 2) ∧
    ∀ b, Degenerate (fun e => c e == b) 1

def mono (a b : Bool) : Nat := if a = b then 1 else 0

def defect (c : E → Bool) (v : V) : Nat :=
  match colorsAt c v with
  | [a,b] => mono a b
  | _ => 0

def defects (c : E → Bool) : Nat :=
  ([0,1,2,3,4,5,6,7,8] : List V).map (defect c) |>.sum

def triV (t : Fin 4) : Finset V :=
  match t.val with
  | 0 => {0,1,2} | 1 => {0,3,4} | 2 => {1,5,6} | _ => {2,7,8}

def triE (t : Fin 4) : List E :=
  match t.val with
  | 0 => [0,1,2] | 1 => [3,4,5] | 2 => [6,7,8] | _ => [9,10,11]

private theorem tri_not_constant (c : E → Bool) (hc : Linear c)
    (t : Fin 4) (b : Bool) : ¬ ∀ e ∈ triE t, c e = b := by
  intro h
  have nonempty : ∀ i, (triV i).Nonempty := by decide
  have degree : ∀ i v, v ∈ triV i →
      2 ≤ degIn (fun e => decide (e ∈ triE i)) (triV i) v := by decide
  obtain ⟨v, hv, hv'⟩ := hc.2 b (triV t) (nonempty t)
  have hle := deg_le (f := fun e => decide (e ∈ triE t))
      (g := fun e => c e == b) (S := triV t) (T := triV t) v
      (fun e he => by simpa using h e (of_decide_eq_true he)) (fun _ h' => h')
  exact (by decide : ¬ 2 ≤ 1) ((degree t v hv).trans (hle.trans hv'))

private def Tri (a b c : Bool) := ¬ (a = b ∧ b = c)

private theorem tri_of_list {a b d : E} (c : E → Bool)
    (h : ¬ ∀ e ∈ [a,b,d], c e = c b) : Tri (c a) (c b) (c d) := by
  intro ⟨hab, hbd⟩
  apply h
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact hab
  · rfl
  · exact hbd.symm

private theorem petal_table : ∀ a b x y z : Bool,
    (∀ i : Bool, [a,b,x,y].count i ≤ 2) →
    ¬ (x = y ∧ y = z) →
    mono x z + mono y z = (if a = b then 0 else 1) := by decide

private theorem center_table : ∀ a b c : Bool, ¬ (a = b ∧ b = c) →
    (if a = c then 0 else 1) + (if a = b then 0 else 1) +
    (if b = c then 0 else 1) = (2 : Nat) := by decide

theorem every_linear_coloring_has_two_defects (c : E → Bool) (hc : Linear c) :
    defects c = 2 := by
  have t0 := tri_of_list (a := 0) (b := 1) (d := 2) c (tri_not_constant c hc 0 (c 1))
  have t1 := tri_of_list (a := 3) (b := 4) (d := 5) c (tri_not_constant c hc 1 (c 4))
  have t2 := tri_of_list (a := 6) (b := 7) (d := 8) c (tri_not_constant c hc 2 (c 7))
  have t3 := tri_of_list (a := 9) (b := 10) (d := 11) c (tri_not_constant c hc 3 (c 10))
  have ha := petal_table (c 0) (c 2) (c 3) (c 4) (c 5) (hc.1 0) t1
  have hb := petal_table (c 0) (c 1) (c 6) (c 7) (c 8) (hc.1 1) t2
  have hd := petal_table (c 1) (c 2) (c 9) (c 10) (c 11) (hc.1 2) t3
  calc
    defects c =
        (mono (c 3) (c 5) + mono (c 4) (c 5)) +
        (mono (c 6) (c 8) + mono (c 7) (c 8)) +
        (mono (c 9) (c 11) + mono (c 10) (c 11)) := by
      change 0+(0+(0+(mono _ _+(mono _ _+(mono _ _+(mono _ _+(mono _ _+(mono _ _+0)))))))) = _
      simp [Nat.add_assoc]
    _ = 2 := by rw [ha,hb,hd]; exact center_table _ _ _ t0

def sample (e : E) : Bool := decide (e ∈ ([0,1,3,5,8,9,11] : List E))

private def ranks (xs : List Nat) (v : V) : Nat := xs[v.val]!

theorem flower_two_degenerate : Degenerate (fun _ => true) 2 := by
  apply of_rank _ (ranks [6,7,8,0,1,2,3,4,5])
  decide

theorem flower_size_degree : Fintype.card E = 2 * Fintype.card V - 6 ∧
    (∀ v, (nbr v).length ≤ 4) ∧ (nbr 0).length = 4 := by decide

theorem sample_linear : Linear sample := by
  constructor
  · decide
  · intro b
    cases b
    · apply of_rank _ (ranks [2,5,3,0,1,4,6,7,8])
      decide
    · apply of_rank _ (ranks [2,3,4,1,0,5,6,7,8])
      decide

end PattanayakTwoDegenerateLinearArboricity


set_option linter.unusedSectionVars false
/-! Finite simple graphs. Throughout the reductions the vertex type stays
fixed: deleting vertices means isolating them. -/
namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

structure Graph (α : Type*) where
  N : α → Finset α
  sym : ∀ {x y}, y ∈ N x → x ∈ N y
  irr : ∀ x, x ∉ N x

variable {G H : Graph α} {x y z u v w a b : α}

def Graph.d (G : Graph α) (x : α) := (G.N x).card
def Deg (G : Graph α) (k : ℕ) :=
  ∀ S : Finset α, S.Nonempty → ∃ x ∈ S, (G.N x ∩ S).card ≤ k
def Max (G : Graph α) (k : ℕ) := ∀ x, G.d x ≤ k
def Sub (H G : Graph α) := ∀ x, H.N x ⊆ G.N x

theorem Graph.ext (h : ∀ x y, y ∈ G.N x ↔ y ∈ H.N x) : G = H := by
  cases G; cases H
  congr
  exact funext fun x => Finset.ext (h x)

theorem Graph.ne (h : y ∈ G.N x) : x ≠ y := by rintro rfl; exact G.irr _ h
theorem Sub.le (h : Sub H G) (x) : H.d x ≤ G.d x := card_le_card (h x)
theorem Sub.max (h : Sub H G) {k} (m : Max G k) : Max H k :=
  fun x => (h.le x).trans (m x)
theorem Sub.deg (h : Sub H G) {k} (m : Deg G k) : Deg H k := by
  intro S hs
  obtain ⟨x,hx,hk⟩ := m S hs
  exact ⟨x,hx,(card_le_card (inter_subset_inter (h x) (Subset.refl S))).trans hk⟩
theorem Sub.eq (h : Sub H G) (e : H.d x = G.d x) : H.N x = G.N x :=
  eq_of_subset_of_card_le (h x) e.ge

def Graph.restrict (G : Graph α) (p : α → α → Prop) [DecidableRel p]
    (s : ∀ x y, p x y → p y x) : Graph α where
  N x := (G.N x).filter (p x)
  sym := by
    intro x y h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨G.sym h,s _ _ h'⟩
  irr := fun x h => G.irr x (mem_filter.mp h).1

def Graph.hide (G : Graph α) (s : Finset α) :=
  G.restrict (fun x y => x ∉ s ∧ y ∉ s) (fun _ _ h => h.symm)

def Edge (x y u v : α) : Prop := u = x ∧ v = y ∨ u = y ∧ v = x
instance (x y u v : α) : Decidable (Edge x y u v) := by unfold Edge; infer_instance

def Graph.del (G : Graph α) (x y : α) :=
  G.restrict (fun u v => ¬Edge x y u v) (by unfold Edge; grind)

def Graph.add (G : Graph α) (x y : α) : Graph α where
  N u := univ.filter fun v => v ∈ G.N u ∨ x ≠ y ∧ Edge x y u v
  sym := by
    intro u v h
    have h := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [Edge] at h ⊢
    rcases h with h | h
    · exact .inl (G.sym h)
    · right; grind
  irr := by intro u h; have h := (mem_filter.mp h).2; have := G.irr u; unfold Edge at h; grind

@[simp] theorem hideN {s} : y ∈ (G.hide s).N x ↔ y ∈ G.N x ∧ x ∉ s ∧ y ∉ s := mem_filter
@[simp] theorem delN : y ∈ (G.del a b).N x ↔ y ∈ G.N x ∧ ¬Edge a b x y := mem_filter
@[simp] theorem addN : y ∈ (G.add a b).N x ↔ y ∈ G.N x ∨ a ≠ b ∧ Edge a b x y := by
  simp [Graph.add]
theorem subHide (G : Graph α) (s) : Sub (G.hide s) G := fun _ _ h => (hideN.mp h).1
theorem subDel (G : Graph α) (x y) : Sub (G.del x y) G := fun _ _ h => (delN.mp h).1
theorem subAdd (G : Graph α) (x y) : Sub G (G.add x y) := fun _ _ h => addN.mpr (.inl h)
theorem addComm (G : Graph α) (x y) : G.add x y = G.add y x := by
  apply Graph.ext; intro u v; simp only [addN, Edge]; grind
theorem restore (h : y ∈ G.N x) : (G.del x y).add x y = G := by
  have := G.sym h
  have := Graph.ne h
  apply Graph.ext; intro u v; simp only [addN,delN,Edge]; grind
theorem addL (e : x ≠ y) (n : y ∉ G.N x) : (G.add x y).d x = G.d x + 1 := by
  have : (G.add x y).N x = insert y (G.N x) := by ext; simp [Edge,e,or_comm]
  unfold Graph.d; rw [this,card_insert_of_notMem n]
theorem addR (e : x ≠ y) (n : y ∉ G.N x) : (G.add x y).d y = G.d y + 1 := by
  rw [addComm]; exact addL e.symm (fun h => n (G.sym h))
theorem addO (l : z ≠ x) (r : z ≠ y) : (G.add x y).d z = G.d z := by
  unfold Graph.d; congr 1; ext; simp [Edge,l,r]
theorem delL (h : y ∈ G.N x) : G.d x = (G.del x y).d x + 1 :=
  (by simpa only [restore h] using addL (Graph.ne h) (G := G.del x y) (by simp [Edge]))
theorem delR (h : y ∈ G.N x) : G.d y = (G.del x y).d y + 1 := by
  simpa only [restore h] using addR (Graph.ne h) (G := G.del x y) (by simp [Edge])
theorem delO (l : z ≠ x) (r : z ≠ y) : (G.del x y).d z = G.d z := by
  unfold Graph.d; congr 1; ext; simp [Edge,l,r]

/-- At maximum degree two any cycle forms a closed component,
and conversely a nonempty closed two-regular set prevents peeling. -/
def Closed (G : Graph α) (S : Finset α) := ∀ ⦃x⦄, x ∈ S → G.N x ⊆ S
def Forest (G : Graph α) :=
  ∀ S : Finset α, S.Nonempty → Closed G S → (∀ x ∈ S, G.d x = 2) → False
theorem peel_iff (m : Max G 2) : Forest G ↔ Deg G 1 := by
  constructor
  · intro f S hs
    by_contra! h
    have e : ∀ x ∈ S, G.N x ⊆ S ∧ G.d x = 2 := by
      intro x hx
      have l := h x hx
      have r : (G.N x).card ≤ 2 := m x
      have s : G.N x ∩ S ⊆ G.N x := inter_subset_left
      have t := card_le_card s
      have w := eq_of_subset_of_card_le s (by omega)
      exact ⟨by rw [← w]; exact inter_subset_right, by unfold Graph.d; omega⟩
    exact f S hs (fun _ hx => (e _ hx).1) (fun _ hx => (e _ hx).2)
  · intro p S hs c d
    obtain ⟨x,hx,t⟩ := p S hs
    rw [inter_eq_left.mpr (c hx)] at t
    have : (G.N x).card = 2 := d _ hx
    omega
def Linked (G : Graph α) (x y : α) :=
  ∃ S : Finset α, x ∈ S ∧ y ∈ S ∧ Closed G S ∧ ∀ z ∈ S, z ≠ x → z ≠ y → G.d z = 2

def Graph.mass (G : Graph α) := ∑ x, G.d x
theorem lighter (h : Sub H G) (d : H.d x < G.d x) : H.mass < G.mass :=
  sum_lt_sum (fun i _ => h.le i) ⟨x,mem_univ _,d⟩

theorem handshake (G : Graph α) (S : Finset α) (c : Closed G S) :
    ∃ k : ℕ, ∑ x ∈ S, G.d x = k+k := by
  by_cases h : ∃ x ∈ S, (G.N x).Nonempty
  · obtain ⟨x,hx,y,hy⟩ := h
    have e := Graph.ne hy
    have hy' := c hx hy
    have l := delL hy
    have r := delR hy
    have : (G.del x y).mass < G.mass := lighter (subDel G x y) (x := x) (by omega)
    obtain ⟨k,hk⟩ := handshake (G.del x y) S (fun _ hz => Subset.trans (subDel G x y _) (c hz))
    refine ⟨k+1, ?_⟩
    have f : ∀ z, G.d z = (G.del x y).d z + (if x = z then 1 else 0) +
        (if y = z then 1 else 0) := by
      intro z
      by_cases a : z = x
      · subst z; simp [e.symm,l]
      by_cases b : z = y
      · subst z; simp [e,r]
      simp [Ne.symm a,Ne.symm b,delO a b]
    simp only [f, sum_add_distrib, sum_ite_eq, hx, hy', ite_true, hk]
    omega
  · refine ⟨0, sum_eq_zero ?_⟩
    intro x hx
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun t => h ⟨_,hx,t⟩))
termination_by G.mass

theorem unique_end (hx : G.d x = 1) (_hy : G.d y = 1) (_hz : G.d z = 1)
    (a : Linked G x y) (b : Linked G x z) : y = z := by
  by_contra ne
  obtain ⟨S,h,_,c,d⟩ := a
  obtain ⟨T,k,_,e,f⟩ := b
  have m : x ∈ S ∩ T := mem_inter.mpr ⟨h,k⟩
  obtain ⟨n,hn⟩ := handshake G (S ∩ T) fun _ hu _ hv =>
    mem_inter.mpr ⟨c (mem_inter.mp hu).1 hv,e (mem_inter.mp hu).2 hv⟩
  have eq : ∑ u ∈ (S ∩ T).erase x, G.d u = ∑ _u ∈ (S ∩ T).erase x, (2:ℕ) := by
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨ux,hu⟩ := mem_erase.mp hu
    by_cases t : u = y
    · exact f u (mem_inter.mp hu).2 ux (t ▸ ne : u ≠ z)
    exact d u (mem_inter.mp hu).1 ux t
  rw [← add_sum_erase _ _ m,eq,hx,sum_const] at hn
  change 1 + _ * 2 = n+n at hn
  omega

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}

abbrev Paint (α : Type*) := Bool → Graph α
def Covers (G : Graph α) (C : Paint α) :=
  ∀ x y, (y ∈ G.N x ↔ ∃ i, y ∈ (C i).N x) ∧ ∀ i, y ∈ (C i).N x → y ∉ (C (!i)).N x
structure Good (G : Graph α) (C : Paint α) : Prop where
  cov : Covers G C
  cap : ∀ i, Max (C i) 2
  ac : ∀ i, Forest (C i)

variable {C D : Paint α} {i j : Bool}
theorem Covers.sub (c : Covers G C) (i) : Sub (C i) G :=
  fun x y h => (c x y).1.mpr ⟨i,h⟩
theorem Covers.sum (c : Covers G C) (x i) : G.d x = (C i).d x + (C (!i)).d x := by
  have e : G.N x = (C i).N x ∪ (C (!i)).N x := by
    ext y; rw [(c x y).1,mem_union]
    cases i <;> simp [Bool.exists_bool, or_comm]
  have d : Disjoint ((C i).N x) ((C (!i)).N x) :=
    disjoint_left.mpr fun y h => (c x y).2 i h
  unfold Graph.d; rw [e, card_union_of_disjoint d]

def Def (C : Paint α) (x : α) := ∃ i, (C i).d x = 2 ∧ (C (!i)).d x = 0
theorem Def.two (h : Def C x) (c : Covers G C) : G.d x = 2 := by
  obtain ⟨i,l,r⟩ := h; rw [c.sum x i,l,r]
theorem free (c : Covers G C) (d : G.d x ≤ 2) (h : ¬ Def C x) (i) :
    (C i).d x ≤ 1 := by
  have := c.sum x i
  by_contra! e
  exact h ⟨i, by omega, by omega⟩
theorem spare (c : Covers G C) (d : G.d x ≤ 3) :
    ∃ i, (C i).d x ≤ 1 ∧ (G.d x = 1 → (C i).d x = 0) := by
  have := c.sum x true
  simp only [Bool.not_true] at this
  by_cases h : (C true).d x ≤ (C false).d x
  · exact ⟨true, by omega, by omega⟩
  exact ⟨false, by omega, by omega⟩

theorem ac_add (f : Forest G)
    (ok : G.d x = 0 ∨ G.d y = 0 ∨ ¬Linked G x y) (e : x ≠ y) (n : y ∉ G.N x) :
    Forest (G.add x y) := by
  intro S hs c d
  have co : Closed G S := fun _ h => Subset.trans (subAdd G x y _) (c h)
  by_cases h : x ∈ S
  · have k := c h (show y ∈ (G.add x y).N x by simp [e, Edge])
    have l := d x h; rw [addL e n] at l
    have r := d y k; rw [addR e n] at r
    rcases ok with a|a|a
    · omega
    · omega
    exact a ⟨S,h,k,co,fun z hz zx zy => (addO zx zy).symm.trans (d z hz)⟩
  · have k : y ∉ S := fun t => h (c t (by simp [Edge,e]))
    apply f S hs co
    intro z hz
    exact (addO (by grind : z ≠ x) (by grind : z ≠ y)).symm.trans (d z hz)

def put (C : Paint α) (x y : α) (i : Bool) : Paint α :=
  fun j => if i = j then (C j).add x y else C j
theorem Covers.put (h : Covers G C) (n : y ∉ G.N x) (i) :
    Covers (G.add x y) (put C x y i) := by
  intro u v
  have p := h u v
  have np : Edge x y u v → v ∉ G.N u := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) t
    · exact n t
    exact n (G.sym t)
  simp only [Bool.exists_bool,Bool.forall_bool,Bool.not_false,Bool.not_true] at p
  cases i <;> simp [General.put,Bool.exists_bool,Bool.forall_bool] <;> grind
theorem Good.step (h : Good G C) (e : x ≠ y) (n : y ∉ G.N x)
    (l : (C i).d x ≤ 1) (r : (C i).d y ≤ 1)
    (ok : (C i).d x = 0 ∨ (C i).d y = 0 ∨ ¬Linked (C i) x y) :
    Good (G.add x y) (put C x y i) := by
  have t : y ∉ (C i).N x := fun a => n (h.cov.sub i x a)
  refine ⟨h.cov.put n i,?_,?_⟩
  · intro j z; unfold put; split
    · subst j
      by_cases a : z = x
      · subst z; rw [addL e t]; omega
      by_cases b : z = y
      · subst z; rw [addR e t]; omega
      rw [addO a b]; exact h.cap i z
    exact h.cap j z
  · intro j; unfold put; split
    · subst j; exact ac_add (h.ac i) ok e t
    exact h.ac j

theorem zero (c : Covers G C) (d : G.d x = 0) (i) : (C i).d x = 0 :=
  Nat.eq_zero_of_le_zero ((c.sub i).le x |>.trans d.le)
theorem absent (d : G.d x = 0) (y) : y ∉ G.N x := by
  rw [card_eq_zero.mp d]; simp
theorem far (h : z ≠ x) (k : z ≠ y) :
    (put C x y i j).d z = (C j).d z := by
  unfold put; split
  · exact addO h k
  · rfl
theorem leftD (c : Covers G C) (e : x ≠ y) (n : y ∉ G.N x) (i j) :
    (put C x y i j).d x = (C j).d x + if i = j then 1 else 0 := by
  unfold put; split
  · exact addL e (fun h => n (c.sub j _ h))
  · simp
theorem rightD (c : Covers G C) (e : x ≠ y) (n : y ∉ G.N x) (i j) :
    (put C x y i j).d y = (C j).d y + if i = j then 1 else 0 := by
  unfold put; split
  · exact addR e (fun h => n (c.sub j _ h))
  · simp
theorem sync (h : ∀ i, (D i).d z = (C i).d z) : Def D z ↔ Def C z := by
  simp only [Def,h]
theorem away (h : z ≠ x) (k : z ≠ y) : Def (put C x y i) z ↔ Def C z :=
  sync (fun _ => far h k)

def trim (C : Paint α) (x y : α) : Paint α := fun i => (C i).del x y
theorem Good.trim (c : Good G C) (x y) : Good (G.del x y) (trim C x y) := by
  have m (i) := (subDel (C i) x y).max (c.cap i)
  refine ⟨?_,m,fun i => (peel_iff (m i)).mpr ((subDel (C i) x y).deg
    ((peel_iff (c.cap i)).mp (c.ac i)))⟩
  intro a b
  simp only [General.trim,delN,(c.cov a b).1]
  constructor
  · simp [exists_and_right]
  · exact fun i h t => (c.cov a b).2 i h.1 t.1

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

/-- Adjoining a leaf never introduces defects. -/
theorem leaf (h : Good G C) (e : x ≠ u) (dx : G.d x ≤ 3) (du : G.d u = 0) :
    ∃ D, Good (G.add x u) D ∧ (∀ z, Def D z → Def C z) ∧
      ∃ i, (D i).d u = 1 ∧ (D (!i)).d u = 0 := by
  obtain ⟨i,p,q⟩ := spare h.cov dx
  have n : u ∉ G.N x := fun t => absent du _ (G.sym t)
  have f := h.step e n p (by simp [zero h.cov du]) (.inr (.inl (zero h.cov du i)))
  have l := leftD h.cov e n i i
  simp at l
  have r := rightD h.cov e n i
  refine ⟨_,f,?_,i,by simp [r,zero h.cov du],by simp [r,zero h.cov du]⟩
  intro z d
  have t := d.two f.cov
  by_cases a : z = x
  · subst z; rw [addL e n] at t
    have := q (by omega)
    obtain ⟨j,l',r'⟩ := d
    cases i <;> cases j <;> simp at * <;> omega
  by_cases b : z = u
  · subst z; rw [addR e n] at t; omega
  exact (away a b).mp d

theorem bool_alt (i j : Bool) : i = j ∨ i = !j := by cases i <;> cases j <;> decide
theorem noDef (h : (C i).d x = 1) : ¬ Def C x := by
  rintro ⟨j,l,r⟩
  rcases bool_alt i j with rfl|rfl <;> omega

/-- At the degree-three pivot a new defect requires the old one at v. -/
theorem pivot3 (h : Good G C) (e : x ≠ u) (a : v ≠ u) (b : v ≠ x)
    (dx : G.d x ≤ 3) (du : G.d u = 0) (dv : G.d v = 2) :
    ∃ D, Good ((G.add x u).add v u) D ∧
      (∀ z, Def D z → z ≠ v ∧ (if z = u then Def C v else Def C z)) := by
  obtain ⟨B,hb,s,i,l,r⟩ := leaf h e dx du
  have d : (G.add x u).d v = 2 := by rw [addO b a,dv]
  have n : u ∉ (G.add x u).N v := by
    have t : u ∉ G.N v := fun f => absent du _ (G.sym f)
    simp [Edge,t,b,a]
  have get : ∃ j, (B j).d v ≤ 1 ∧ ((B j).d v = 0 ∨ j = !i) ∧ (j = i → Def C v) := by
    have t := hb.cov.sum v i
    by_cases k : (B (!i)).d v ≤ 1
    · exact ⟨!i,k,.inr rfl,by simp⟩
    exact ⟨i,by omega,.inl (by omega),fun _ => s v ⟨!i, by omega, by simp; omega⟩⟩
  obtain ⟨j,f,g,k⟩ := get
  have h' := hb.step a n f (by rcases bool_alt j i with rfl|rfl <;> omega)
    (by rcases g with t|t; exact .inl t; exact .inr (.inl (t.symm ▸ r)))
  refine ⟨_,h',?_⟩
  intro z t
  have zv : z ≠ v := by
    rintro rfl; have := t.two h'.cov; rw [addL a n] at this; omega
  refine ⟨zv,?_⟩
  split
  · subst z; apply k; by_contra ne
    exact noDef (i := i) (by rw [rightD hb.cov a n,l,ite_eq_right ne]) t
  · exact s _ ((away zv (by assumption)).mp t)

def Arms (G : Graph α) (v u w : α) := (G.add v u).add v w
theorem armSwap (G : Graph α) (v u w : α) : Arms G v u w = Arms G v w u := by
  apply Graph.ext; intro z t; simp only [Arms,addN]; grind
structure Ready (G : Graph α) (v u w : α) : Prop where
  vu : v ≠ u
  vw : v ≠ w
  uw : u ≠ w
  nu : u ∉ G.N v
  nw : w ∉ G.N v
theorem Ready.rev (r : Ready G v u w) : Ready G v w u :=
  ⟨r.vw,r.vu,r.uw.symm,r.nw,r.nu⟩

/-- A tip's old edge has color i. -/
def Tip (C : Paint α) (u : α) (i : Bool) := (C i).d u = 1 ∧ (C (!i)).d u = 0
theorem Tip.le (t : Tip C u i) (j) : (C j).d u ≤ 1 := by
  rcases bool_alt j i with rfl|rfl
  · exact t.1.le
  exact t.2.le.trans (by decide)
theorem Tip.eq (t : Tip C u i) (h : Covers G C) : G.d u = 1 := by
  rw [h.sum _ i,t.1,t.2]

def Lift (C D : Paint α) (v u w : α) :=
  ∀ z, Def D z → z ≠ u → z ≠ w → Def C z ∧ z ≠ v

theorem arms_step {p q : Bool} (h : Good G C) (r : Ready G v u w)
    (l : Tip C u i) (m : Tip C w j)
    (cp : (C p).d v ≤ 1) (cq : (C q).d v + (if p = q then 1 else 0) ≤ 1)
    (ok : (C p).d v = 0 ∨ p = !i ∨ ¬Linked (C p) v u)
    (bal : G.d v = 2 ∨ p ≠ q) (stop : q = !j) :
    ∃ D, Good (Arms G v u w) D ∧ Lift C D v u w ∧
      ¬Def D w ∧ (Def D u → p = i) := by
  have f := h.step r.vu r.nu cp (l.le p) (by
    rcases ok with t|t|t
    · exact .inl t
    · subst p; exact .inr (.inl l.2)
    exact .inr (.inr t))
  have n : w ∉ (G.add v u).N v := by simp [Edge,r.nw,r.uw.symm,r.vu]
  have z : (put C v u p q).d w = 0 := by rw [far r.vw.symm r.uw.symm,stop,m.2]
  have g := f.step r.vw n (show (put C v u p q).d v ≤ 1 by rw [leftD h.cov r.vu r.nu]; exact cq)
    (by omega) (.inr (.inl z))
  refine ⟨_,g,?_,
    noDef (i := q) (by rw [rightD f.cov r.vw n,z,ite_eq_left rfl]),?_⟩
  · intro y d a b
    have yv : y ≠ v := by
      rintro rfl
      have t := d.two g.cov
      rw [addL r.vw n,addL r.vu r.nu] at t
      have o : G.d y = 0 := by omega
      have ne := bal.resolve_left (by omega)
      exact noDef (i := p) (by rw [leftD f.cov r.vw n,leftD h.cov r.vu r.nu,zero h.cov o]; simp [ne.symm]) d
    exact ⟨(away yv a).mp ((away yv b).mp d),yv⟩
  intro d
  have t := (away r.vu.symm r.uw).mp d
  by_contra ne
  exact noDef (i := i) (by rw [rightD h.cov r.vu r.nu,l.1,ite_eq_right ne]) t

theorem arms_split (h : Good G C) (r : Ready G v u w) (l : Tip C u i) (m : Tip C w j)
    (dv : G.d v ≤ 2) (t : i ≠ j) :
    ∃ D, Good (Arms G v u w) D ∧ Lift C D v u w ∧
      (Def D u ∨ Def D w → Def C v) ∧ ¬(Def D u ∧ Def D w) := by
  by_cases d : Def C v
  · obtain ⟨k,p,q⟩ := d
    have d : Def C v := ⟨_,p,q⟩
    by_cases e : k = j
    · subst k
      obtain ⟨D,g,a,b,_⟩ := arms_step (p := !j) h r l m (by omega)
        (by simp [q]) (.inl q) (.inl (d.two h.cov)) (q := !j) rfl
      exact ⟨D,g,a,fun _ => d,fun t => b t.2⟩
    have : k = i := by cases k <;> cases i <;> cases j <;> grind
    subst k
    obtain ⟨D,g,a,b,_⟩ := arms_step (p := !i) h r.rev m l (by omega)
      (by simp [q]) (.inl q) (.inl (d.two h.cov)) (q := !i) rfl
    rw [armSwap] at g
    exact ⟨D,g,fun _ f y z => a _ f z y,fun _ => d,fun t => b t.1⟩
  have ne : (!i) ≠ (!j) := by simp [t]
  obtain ⟨D,g,a,b,c⟩ := arms_step (p := !i) h r l m (free h.cov dv d _)
    (by rw [ite_eq_right ne,add_zero]; exact free h.cov dv d _) (.inr (.inl rfl)) (.inr ne) (q := !j) rfl
  exact ⟨D,g,a,by rintro (f|f); simpa using c f; exact (b f).elim,fun t => b t.2⟩


theorem arm_same (h : Good G C) (r : Ready G v u w) (l : Tip C u i) (m : Tip C w i)
    (dv : G.d v ≤ 2) (t : ¬Def C v) (stop : ¬Linked (C i) v u) :
    ∃ D, Good (Arms G v u w) D ∧ Lift C D v u w ∧ ¬Def D w := by
  have ne : i ≠ !i := by simp
  obtain ⟨D,g,a,b,_⟩ := arms_step (p := i) h r l m (free h.cov dv t i)
    (by rw [ite_eq_right ne,add_zero]; exact free h.cov dv t _) (.inr (.inr stop))
    (.inr ne) (q := !i) rfl
  exact ⟨D,g,a,b⟩

/-- Two arms of the same color after un-fusing a defect.
Their two ends cannot both be linked to v. -/
theorem arms_same (h : Good G C) (r : Ready G v u w) (l : Tip C u i) (m : Tip C w i)
    (dv : G.d v ≤ 2) (t : ¬Def C v) :
    ∃ D, Good (Arms G v u w) D ∧ Lift C D v u w ∧ ¬(Def D u ∧ Def D w) := by
  by_cases a : Linked (C i) v u
  · have z : (C i).d v = 1 ∨ (C i).d v = 0 := by have := free h.cov dv t i; omega
    rcases z with z|z
    · have b : ¬Linked (C i) v w := fun b => r.uw (unique_end z l.1 m.1 a b)
      obtain ⟨D,g,f,p⟩ := arm_same h r.rev m l dv t b
      rw [armSwap] at g
      exact ⟨D,g,fun _ f' x y => f _ f' y x,fun s => p s.1⟩
    have ne : i ≠ !i := by simp
    obtain ⟨D,g,f,b,_⟩ := arms_step (p := i) h r l m (by omega)
      (by rw [ite_eq_right ne,add_zero]; exact free h.cov dv t _) (.inl z)
      (.inr ne) (q := !i) rfl
    exact ⟨D,g,f,fun s => b s.2⟩
  obtain ⟨D,g,f,b⟩ := arm_same h r l m dv t a
  exact ⟨D,g,f,fun s => b s.2⟩

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

theorem raw (h : Good G C) (r : Ready G v u w) (a : G.d u = 0) (b : G.d w = 0)
    (l : (C i).d v ≤ 1) (m : (C j).d v + (if i = j then 1 else 0) ≤ 1) :
    ∃ B, Good (Arms G v u w) B ∧ (i ≠ j → ¬Def B v) ∧ Tip B u i ∧ Tip B w j ∧
      (∀ z, z ≠ v → z ≠ u → z ≠ w → ∀ k, (B k).d z = (C k).d z) ∧
      (i = j → v ∈ (B i).N u ∧ w ∈ (B i).N v) := by
  have f := h.step r.vu r.nu l (by simp [zero h.cov a]) (.inr (.inl (zero h.cov a i)))
  have n : w ∉ (G.add v u).N v := by simp [Edge,r.nw,r.uw.symm,r.vu]
  have z (k) : (put C v u i k).d w = 0 := by rw [far r.vw.symm r.uw.symm,zero h.cov b]
  have g := f.step r.vw n (show (put C v u i j).d v ≤ 1 by rw [leftD h.cov r.vu r.nu]; exact m)
    (by simp [z]) (.inr (.inl (z j)))
  refine ⟨_,g,?_,?_,?_,?_,?_⟩
  · intro ne t
    have e := t.two g.cov
    rw [addL r.vw n,addL r.vu r.nu] at e
    have o : G.d v = 0 := by omega
    exact noDef (i := i) (by rw [leftD f.cov r.vw n,leftD h.cov r.vu r.nu,zero h.cov o]; simp [ne.symm]) t
  · simp [Tip,far r.vu.symm r.uw,rightD h.cov r.vu r.nu,zero h.cov a]
  · simp [Tip,rightD f.cov r.vw n,z]
  · intro y p q t k; rw [far p t,far p q]
  · rintro rfl; simp [put,Edge,r.vu,r.vw]

theorem ready (vu : v ≠ u) (vw : v ≠ w) (uw : u ≠ w)
    (a : G.d u = 0) (b : G.d w = 0) : Ready G v u w :=
  ⟨vu,vw,uw,fun t => absent a _ (G.sym t),fun t => absent b _ (G.sym t)⟩

/-- Attach a triangle; protect w. -/
theorem triangle (h : Good G C) (vu : v ≠ u) (vw : v ≠ w) (uw : u ≠ w)
    (a : G.d u = 0) (b : G.d w = 0) (dv : G.d v ≤ 2) :
    ∃ D, Good (Arms (G.add u w) v u w) D ∧ Lift C D v u w ∧ ¬Def D w := by
  obtain ⟨i,p⟩ : ∃ i, (C i).d v ≤ 1 ∧ ((C (!i)).d v ≤ 1 ∨ (C i).d v = 0 ∧ G.d v = 2) := by
    have := h.cov.sum v true
    simp at this
    by_cases t : (C true).d v ≤ 1
    · exact ⟨true,t,by simp; omega⟩
    exact ⟨false,by omega,.inr ⟨by omega,by omega⟩⟩
  have n := absent a w
  have z := zero h.cov a (!i)
  have f := h.step uw n (by omega) (by simp [zero h.cov b]) (.inl z)
  have r : Ready (G.add u w) v u w := by
    have r := ready vu vw uw a b
    exact ⟨vu,vw,uw,by simp [Edge,vu,vw,r.nu],by simp [Edge,vu,vw,r.nw]⟩
  have l : Tip (put C u w (!i)) u (!i) := by
    simp [Tip,leftD h.cov uw n,zero h.cov a]
  have m : Tip (put C u w (!i)) w (!i) := by
    simp [Tip,rightD h.cov uw n,zero h.cov b]
  obtain ⟨k,d,e,t⟩ : ∃ k, (C k).d v ≤ 1 ∧ (C i).d v + (if k = i then 1 else 0) ≤ 1 ∧
      ((C k).d v = 0 ∨ ¬Linked (put C u w (!i) k) v u) ∧ ((G.add u w).d v = 2 ∨ k ≠ i) := by
    rcases p.2 with q|⟨q,o⟩
    · refine ⟨!i,q,by simpa using p.1,.inr ?_,.inr (by simp)⟩
      rintro ⟨S,_,hu,c,s⟩
      have hw := c hu (show w ∈ (put C u w (!i) (!i)).N u by simp [put,Edge,uw])
      have := s w hw vw.symm uw.symm
      exact absurd (this.symm.trans m.1) (by decide)
    exact ⟨i,p.1,by simp [q],.inl q,.inl (by rw [addO vu vw,o])⟩
  obtain ⟨D,g,A,B,_⟩ := arms_step (p := k) (q := i) f r l m
    (by rw [far vu vw]; exact d) (by rw [far vu vw]; exact e)
    (by rw [far vu vw]; exact t.1.imp_right Or.inr) t.2 (by simp)
  exact ⟨D,g,fun y hy yu yw => ⟨(away yu yw).mp (A _ hy yu yw).1,(A _ hy yu yw).2⟩,B⟩

def Twins (G : Graph α) (v x u w : α) := Arms (Arms G x u w) v u w

theorem twin (h : Good G C) (vu : v ≠ u) (vw : v ≠ w) (uw : u ≠ w)
    (xu : x ≠ u) (xw : x ≠ w) (vx : v ≠ x)
    (a : G.d u = 0) (b : G.d w = 0) (dv : G.d v ≤ 2) (dx : G.d x ≤ 2)
    (t : ¬(Def C v ∧ Def C x)) :
    ∃ D, Good (Twins G v x u w) D ∧ Lift C D v u w ∧ ¬Def D w ∧
      ¬Def D x ∧ (Def D u → Def C v ∨ Def C x) := by
  have r := ready xu xw uw a b
  have R : Ready (Arms G x u w) v u w := by
    have q := ready vu vw uw a b
    exact ⟨vu,vw,uw,by simp [Arms,Edge,vu,vw,vx,q.nu],by simp [Arms,Edge,vu,vw,vx,q.nw]⟩
  have nx : w ∉ (G.add x u).N x := by simp [Edge,xu,uw.symm,r.nw]
  have nv : w ∉ ((Arms G x u w).add v u).N v := by simp [Edge,vu,uw.symm,R.nw]
  have d : (Arms G x u w).d v ≤ 2 := by rw [Arms,addO vx vw,addO vx vu]; exact dv
  have make (B D : Paint α) (f : ∀ z, z ≠ x → z ≠ u → z ≠ w → ∀ k, (B k).d z = (C k).d z)
      (A : Lift B D v u w) (e : ¬Def B x) : Lift C D v u w ∧ ¬Def D x := by
    have o : ¬Def D x := fun hx => e (A _ hx xu xw).1
    refine ⟨?_,o⟩
    intro z hz zu zw
    have ne : z ≠ x := by rintro rfl; exact o hz
    exact ⟨(sync (f z ne zu zw)).mp (A _ hz zu zw).1,(A _ hz zu zw).2⟩
  by_cases s : Def C x
  · obtain ⟨k,p,q⟩ := s
    have s : Def C x := ⟨_,p,q⟩
    obtain ⟨B,hb,_,l,m,f,o⟩ := raw (i := !k) (j := !k) h r a b (by omega) (by simp [q])
    have e : ¬Def B x := by
      intro hx
      have := hx.two hb.cov
      rw [Arms,addL xw nx,addL xu r.nu,s.two h.cov] at this; omega
    obtain ⟨D,g,A,P⟩ := arm_same hb R l m d (fun y => t ⟨(sync (f _ vx vu vw)).mp y,s⟩) (by
      rintro ⟨S,_,hu,c,hS⟩
      have hw := c (c hu (o rfl).1) (o rfl).2
      exact absurd ((hS _ hw vw.symm uw.symm).symm.trans m.1) (by decide))
    exact ⟨D,g,(make B D f A e).1,P,(make B D f A e).2,fun _ => .inr s⟩
  obtain ⟨k,p⟩ : ∃ k, ¬Def C v ∨ (C k).d v = 0 ∧ Def C v := by
    by_cases y : Def C v
    · obtain ⟨k,p,q⟩ := y; exact ⟨!k,.inr ⟨q,k,p,q⟩⟩
    exact ⟨true,.inl y⟩
  obtain ⟨B,hb,E,l,m,f,_⟩ := raw (i := k) (j := !k) h r a b (free h.cov dx s _)
    (by simpa using free h.cov dx s (!k))
  have e := E (by simp)
  rcases p with p|⟨p,q⟩
  · obtain ⟨D,g,A,P,_⟩ := arms_split hb R l m d (by simp)
    have z : ¬(Def D u ∨ Def D w) := fun t => p ((sync (f _ vx vu vw)).mp (P t))
    exact ⟨D,g,(make B D f A e).1,fun t => z (.inr t),(make B D f A e).2,
      fun t => (z (.inl t)).elim⟩
  have z : (B k).d v = 0 := (f _ vx vu vw k).trans p
  obtain ⟨D,g,A,P,_⟩ := arms_step (p := k) (q := k) hb R l m (by omega)
    (by simp [z]) (.inl z) (.inl (by rw [Arms,addO vx vw,addO vx vu,q.two h.cov])) (by simp)
  exact ⟨D,g,(make B D f A e).1,P,(make B D f A e).2,fun _ => .inl q⟩

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

def Light (G : Graph α) (v u x : α) := u ∈ G.N v ∧ x ∈ G.N u ∧ v ≠ x ∧ G.d u = 2
theorem light {v u} (h : u ∈ G.N v) (d : G.d u = 2) : ∃ x, Light G v u x := by
  obtain ⟨x,y,t,p⟩ := card_eq_two.mp d
  have e := G.sym h
  rw [p,mem_insert,mem_singleton] at e
  rcases e with rfl|rfl
  · exact ⟨y,h,by simp [p],t,d⟩
  exact ⟨x,h,by simp [p],t.symm,d⟩

theorem Light.N (l : Light G v u x) (t) : t ∈ G.N u ↔ t = v ∨ t = x := by
  have e : ({v,x} : Finset α) ⊆ G.N u := by
    intro y h
    simp at h
    rcases h with rfl|rfl; exact G.sym l.1; exact l.2.1
  have p := eq_of_subset_of_card_le e (by rw [show (G.N u).card = 2 from l.2.2.2]; simp [l.2.2.1])
  simp [← p]

theorem Light.restore (l : Light G v u x) : ((G.hide {u}).add x u).add v u = G := by
  have h := l.1
  have q := l.2.1
  have a := G.sym h; have b := G.sym q
  have e := Graph.ne h; have f := Graph.ne q
  have s (y) : u ∈ G.N y → y = v ∨ y = x := fun t => (l.N y).mp (G.sym t)
  apply Graph.ext; intro z t
  simp only [addN,hideN,mem_singleton,Edge]
  have := l.N t; have := s z
  grind

theorem isolate (s : Finset α) (t : x ∈ s) (G : Graph α) : (G.hide s).d x = 0 := by
  unfold Graph.d; simp [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem,t]
theorem hideD {s : Finset α} (e : x ∉ s) : (G.hide s).d x = (G.N x \ s).card := by
  unfold Graph.d; congr 1; ext; simp [e]
theorem hide1 (h : u ∈ G.N v) : G.d v = (G.hide {u}).d v + 1 := by
  rw [hideD (by simp [Graph.ne h]),sdiff_singleton_eq_erase, card_erase_add_one h]
  rfl
theorem hide2 (h : u ∈ G.N v) (k : w ∈ G.N v) (ne : u ≠ w) :
    G.d v = (G.hide {u,w}).d v + 2 := by
  rw [hideD (by simp [Graph.ne h,Graph.ne k])]
  have t : G.N v \ {u,w} = ((G.N v).erase u).erase w := by ext; simp; grind
  rw [t,show 2 = 1+1 from rfl,← Nat.add_assoc,card_erase_add_one (mem_erase.mpr ⟨ne.symm,k⟩),card_erase_add_one h]
  rfl

theorem restore1 (h : u ∈ G.N x) (d : G.d u = 1) : (G.hide {u}).add x u = G := by
  have e := Graph.ne h; have f := G.sym h
  have p (z) (t : z ∈ G.N u) : z = x := card_le_one.mp d.le z t x f
  have q (z) (t : u ∈ G.N z) : z = x := p z (G.sym t)
  apply Graph.ext; intro a b; simp only [addN,hideN,mem_singleton,Edge]
  have := p b; have := q a; grind

theorem restore2 (l : Light G v u x) (m : Light G v w y) (_uw : u ≠ w) :
    Arms (((G.hide {u,w}).add x u).add y w) v u w = G := by
  have h := l.1; have h' := m.1
  have k := l.2.1; have k' := m.2.1
  have := G.sym h; have := G.sym h'
  have := G.sym k; have := G.sym k'
  have := Graph.ne h; have := Graph.ne h'
  have := Graph.ne k; have := Graph.ne k'
  apply Graph.ext; intro a b
  simp only [Arms,addN,hideN,mem_insert,mem_singleton,Edge]
  have := l.N b; have := m.N b
  have f : u ∈ G.N a → a = v ∨ a = x := fun t => (l.N a).mp (G.sym t)
  have f' : w ∈ G.N a → a = v ∨ a = y := fun t => (m.N a).mp (G.sym t)
  grind

theorem restoreTri (l : Light G v u w) (m : Light G v w u) :
    Arms ((G.hide {u,w}).add u w) v u w = G := by
  refine Eq.trans ?_ (restore2 l m (Graph.ne l.2.1))
  apply Graph.ext; intro z t; simp only [Arms,addN,Edge]; grind

theorem emptyGood (h : ∀ x, G.d x = 0) : Good G (fun _ => G) := by
  refine ⟨fun x y => ?_,fun _ x => by simp [h],?_⟩
  · simp [absent (h x) y]
  intro i S hs c d
  obtain ⟨x,hx⟩ := hs
  have q : G.d x = 2 := d x hx
  rw [h] at q; omega

def Core (G : Graph α) :=
  ∃ v, G.d v = 4 ∧ ∀ a b c, a ∈ G.N v → b ∈ G.N v → c ∈ G.N v →
    3 ≤ G.d a → 3 ≤ G.d b → 3 ≤ G.d c → a = b ∨ a = c ∨ b = c

theorem core (m : Max G 4) (p : Deg G 2) (l : ∀ x, G.d x ≠ 1)
    (t : ¬∃ v u x, Light G v u x ∧ G.d v = 3) : Max G 2 ∨ Core G := by
  by_cases e : Max G 2
  · exact .inl e
  unfold Max at e
  push Not at e
  let S := univ.filter fun x => 3 ≤ G.d x
  have s (x) : x ∈ S ↔ 3 ≤ G.d x := by simp [S]
  obtain ⟨x,hx⟩ := e
  obtain ⟨v,hv,d⟩ := p S ⟨x,(s x).mpr hx⟩
  have a := (s v).mp hv; have b := m v
  right
  refine ⟨v,?_,?_⟩
  · by_contra z
    have eq : G.d v = 3 := by omega
    have f : G.N v ⊆ S := by
      intro u hu; rw [s]
      have q := l u; have r := hide1 (G.sym hu)
      by_contra k
      obtain ⟨x,o⟩ := light hu (by omega)
      exact t ⟨v,u,x,o,eq⟩
    rw [inter_eq_left.mpr f] at d
    exact absurd d (show ¬ G.d v ≤ 2 by omega)
  intro x y z hx hy hz i j k
  by_contra! h
  have f : ({x,y,z} : Finset α) ⊆ G.N v ∩ S := by
    intro u hu; simp at hu; rcases hu with rfl|rfl|rfl
    · exact mem_inter.mpr ⟨hx,(s _).mpr i⟩
    · exact mem_inter.mpr ⟨hy,(s _).mpr j⟩
    · exact mem_inter.mpr ⟨hz,(s _).mpr k⟩
  have o := (card_le_card f).trans d
  rw [card_eq_three.mpr ⟨x,y,z,h.1,h.2.1,h.2.2,rfl⟩] at o
  omega

theorem twoLow (l : ∀ x, G.d x ≠ 1) (m : Max G 2 ∨ Core G) (z : ¬∀ x, G.d x = 0) :
    ∃ v u w, u ∈ G.N v ∧ w ∈ G.N v ∧ u ≠ w ∧ G.d u = 2 ∧ G.d w = 2 := by
  rcases m with m|⟨v,h,p⟩
  · push Not at z
    obtain ⟨v,h⟩ := z
    have f : G.d v = 2 := by have := l v; have := m v; omega
    obtain ⟨u,w,ne,e⟩ := card_eq_two.mp f
    have a : u ∈ G.N v := by simp [e]
    have b : w ∈ G.N v := by simp [e]
    have k (y) (hy : y ∈ G.N v) : G.d y = 2 := by
      have := hide1 (G.sym hy); have := l y; have := m y; omega
    exact ⟨v,u,w,a,b,ne,k _ a,k _ b⟩
  let T := (G.N v).filter fun u => 3 ≤ G.d u
  have ht : T.card ≤ 2 := by
    by_contra! y
    obtain ⟨S,hs,ce⟩ := exists_subset_card_eq (show 3 ≤ T.card from y)
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp ce
    have i := mem_filter.mp (hs (show a ∈ ({a,b,c} : Finset α) by simp))
    have j := mem_filter.mp (hs (show b ∈ ({a,b,c} : Finset α) by simp))
    have k := mem_filter.mp (hs (show c ∈ ({a,b,c} : Finset α) by simp))
    have := p a b c i.1 j.1 k.1 i.2 j.2 k.2
    grind
  have n := card_filter_add_card_filter_not (s := G.N v) (fun u => 3 ≤ G.d u)
  unfold T at ht; unfold Graph.d at h
  obtain ⟨u,hu,w,hw,e⟩ := one_lt_card.mp
    (show 1 < ((G.N v).filter fun u => ¬3 ≤ G.d u).card by omega)
  obtain ⟨a,i⟩ := mem_filter.mp hu; obtain ⟨b,j⟩ := mem_filter.mp hw
  have := hide1 (G.sym a); have := l u
  have := hide1 (G.sym b); have := l w
  exact ⟨v,u,w,a,b,e,by omega,by omega⟩

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

/-- Vertex two-colorability. -/
def Bip (G : Graph α) := ∃ c : α → Bool, ∀ x y, y ∈ G.N x → c x ≠ c y
def Apart (G H : Graph α) := ∀ x y, y ∈ G.N x → y ∉ H.N x
/-- No two edge-disjoint odd cycles, in the equivalent bipartiteness
form: of any two edge-disjoint subgraphs at least one is bipartite.
Indeed every non-bipartite graph contains an odd cycle and vice versa. -/
def Packing (G : Graph α) :=
  ∀ A B, Sub A G → Sub B G → Apart A B → Bip A ∨ Bip B
theorem Sub.bip (s : Sub H G) (h : Bip G) : Bip H := by
  obtain ⟨c,f⟩ := h; exact ⟨c,fun a b e => f a b (s a e)⟩
theorem Sub.pack (s : Sub H G) (h : Packing G) : Packing H := fun A B a b =>
  h A B (fun t => Subset.trans (a t) (s t)) (fun t => Subset.trans (b t) (s t))
def minus (G H : Graph α) := G.restrict (fun x y => y ∉ H.N x)
  (fun _ _ h t => h (H.sym t))
theorem mn : y ∈ (minus G H).N x ↔ y ∈ G.N x ∧ y ∉ H.N x := mem_filter
theorem splitPack (p : Packing G) (s : Sub H G) : Bip H ∨ Bip (minus G H) :=
  p _ _ s (fun _ _ h => (mn.mp h).1) (fun _ _ h k => (mn.mp k).2 h)
theorem twoBool {a b c : Bool} (h : a ≠ b) (k : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> grind
theorem triOdd (h : u ∈ G.N v) (k : w ∈ G.N v) (e : w ∈ G.N u) : ¬Bip G := by
  rintro ⟨c,f⟩; exact f _ _ k (twoBool (f _ _ h) (f _ _ e))

def Fused (G : Graph α) (u w x y : α) := ((G.hide {u,w}).add x u).add y u
theorem fused_sub {A : Graph α} (s : Sub A (Fused G u w x y)) :
    Sub (A.hide {u}) (G.hide {u,w}) := by
  intro z t ht
  obtain ⟨h,n,m⟩ := hideN.mp ht
  have := s z h
  simp only [Fused,addN,Edge] at this
  simp only [mem_singleton] at n m
  grind

theorem fused_full {A B : Graph α} (l : Light G v u x) (m : Light G v w y)
    (aw : ∀ a, a ∉ A.N w) (s : Sub B (Fused G u w x y)) (d : Apart A B)
    (t : Bip (minus G (A.hide {u}))) : Bip B := by
  obtain ⟨c,f⟩ := t
  have n (a b) (h : b ∈ G.N a) (k : b ∉ (A.hide {u}).N a) :=
    f a b (mn.mpr ⟨h,k⟩)
  have e := n v u l.1 (by simp)
  have ex := n u x l.2.1 (by simp)
  have g := n v w m.1 (fun h => aw v (A.sym (hideN.mp h).1))
  have gy := n w y m.2.1 (fun h => aw y (hideN.mp h).1)
  have cy : c u ≠ c y := by rw [twoBool e.symm g]; exact gy
  refine ⟨c,?_⟩
  intro a b h
  have r := s a h
  have p : b ∉ (A.hide {u}).N a := fun k => d a b (hideN.mp k).1 h
  simp only [Fused,addN,hideN,Edge] at r
  rcases r with ((q | ⟨_,q⟩) | ⟨_,q⟩)
  · exact n a b q.1 p
  · grind
  grind

theorem fused_light {A : Graph α} (s : Sub A (Fused G u w x y))
    (h : x ∉ A.N u) (t : Bip (A.hide {u})) : Bip A := by
  obtain ⟨c,f⟩ := t
  have r (z) (e : z ∈ A.N u) : z = y := by
    have := s u e
    simp only [Fused,addN,hideN,mem_insert,Edge] at this
    grind
  refine ⟨fun z => if z = u then !c y else c z,?_⟩
  intro a b e
  have := Graph.ne e
  by_cases p : a = u
  · subst a; simp [r b e,show y ≠ u by grind]
  by_cases q : b = u
  · subst b; simp [r a (A.sym e),show y ≠ u by have := r a (A.sym e); grind]
  simpa [p,q] using f a b (hideN.mpr ⟨e,by simp [p],by simp [q]⟩)

theorem fused_pack (p : Packing G) (l : Light G v u x) (m : Light G v w y)
    (uw : u ≠ w) (xw : x ≠ w) :
    Packing (Fused G u w x y) ∧ (Bip G → Bip (Fused G u w x y)) := by
  have r {A} (s : Sub A (Fused G u w x y)) (a) : a ∉ A.N w := by
    intro e
    have := s w e
    simp [Fused,Edge,uw.symm,xw.symm,(Graph.ne m.2.1)] at this
  have q {A B} (a : Sub A (Fused G u w x y)) (b : Sub B (Fused G u w x y))
      (d : Apart A B) (h : x ∉ A.N u) : Bip A ∨ Bip B := by
    rcases splitPack p (H := A.hide {u}) (fun z => Subset.trans (fused_sub a z)
        (subHide G _ z)) with t|t
    · exact .inl (fused_light a h t)
    exact .inr (fused_full l m (r a) b d t)
  constructor
  · intro A B a b d
    by_cases h : x ∈ A.N u
    · exact (q b a (fun z t i j => d z t j i) (d _ _ h)).symm
    exact q a b d h
  intro t
  let A := G.hide univ
  exact fused_full (A := A) l m (by simp [A]) (fun _ => Subset.refl _)
    (by intro a b; simp [A]) (Sub.bip (fun _ _ h => (mn.mp h).1) t)

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

/-- At most one defect; a defect certifies non-bipartiteness. -/
def One (G : Graph α) (C : Paint α) :=
  ∀ x, Def C x → ¬Bip G ∧ ∀ y, Def C y → x = y
theorem pay {R : α → Prop} (o : One H C) (b : Bip G → Bip H)
    (keep : ∀ z, Def D z → z ≠ u → z ≠ w → Def C z ∧ ¬R z)
    (cost : Def D u ∨ Def D w → ∃ z, Def C z ∧ R z)
    (bound : ¬(Def D u ∧ Def D w)) : One G D := by
  have f (x) (dx : Def D x) :
      ∃ z, Def C z ∧ ((x = u ∨ x = w) ∧ R z ∨ x = z ∧ ¬R z) := by
    by_cases h : x = u ∨ x = w
    · obtain ⟨z,t,r⟩ := cost (by grind)
      exact ⟨z,t,.inl ⟨h,r⟩⟩
    obtain ⟨t,r⟩ := keep _ dx (by grind) (by grind)
    exact ⟨x,t,.inr ⟨rfl,r⟩⟩
  intro x dx
  obtain ⟨z,t,r⟩ := f x dx
  refine ⟨fun h => (o z t).1 (b h),?_⟩
  intro y dy
  obtain ⟨a,p,q⟩ := f y dy
  have := (o z t).2 a p
  grind

theorem unFuse (h : Good ((H.add x u).add y u) C)
    (xu : x ≠ u) (xw : x ≠ w) (yu : y ≠ u) (yw : y ≠ w)
    (xy : x ≠ y) (uw : u ≠ w) (a : H.d u = 0) (b : H.d w = 0) :
    ∃ B i j, Good ((H.add x u).add y w) B ∧ Tip B u i ∧ Tip B w j ∧
      (∀ z, z ≠ u → z ≠ w → ∀ k, (B k).d z = (C k).d z) ∧ (Def C u ↔ i = j) := by
  have n : u ∉ H.N x := fun t => absent a _ (H.sym t)
  have f : u ∉ (H.add x u).N y := by
    have e : u ∉ H.N y := fun t => absent a _ (H.sym t)
    simp [Edge,e,xy.symm,yu]
  have dw : (H.add x u).d w = 0 := by rw [addO xw.symm uw.symm,b]
  have g : w ∉ (H.add x u).N y := fun t => absent dw _ ((H.add x u).sym t)
  obtain ⟨j,r⟩ := (h.cov y u).1.mp (by simp [Edge,yu])
  have k := h.trim y u
  have restore : ((H.add x u).add y u).del y u = H.add x u := by
    have o : y ∉ (H.add x u).N u := fun t => f ((H.add x u).sym t)
    apply Graph.ext; intro z t; simp only [delN,addN,Edge] -- keep the old graph opaque
    simp only [addN,Edge] at f o
    grind
  rw [restore] at k
  let T := trim C y u
  have l : (C j).d y = (T j).d y + 1 := delL r
  have p := h.cap j y
  have m := k.step yw g (show (T j).d y ≤ 1 by omega)
    (by simp [zero k.cov dw]) (.inr (.inl (zero k.cov dw _)))
  have out : u ∉ (C (!j)).N y := (h.cov y u).2 j r
  have e : T (!j) = C (!j) := by
    have o : y ∉ (C (!j)).N u := fun t => out ((C (!j)).sym t)
    apply Graph.ext; intro z t; simp only [T,trim,delN,Edge]; grind
  have tu := k.cov.sum u j
  rw [addR xu n,a] at tu
  have tq : ∃ i, Tip T u i := by
    change 0+1 = (T j).d u + (T (!j)).d u at tu
    by_cases t : (T j).d u = 1
    · exact ⟨j,t,by omega⟩
    exact ⟨!j,by omega,by rw [Bool.not_not]; omega⟩
  obtain ⟨i,t⟩ := tq
  refine ⟨_,i,j,m,?_,?_,?_,?_⟩
  · simp only [Tip,far yu.symm uw]; exact t
  · simp [Tip,rightD k.cov yw g,zero k.cov dw]
  · intro z zu zw b
    by_cases o : z = y
    · subst z; rw [leftD k.cov yw g]
      change (T b).d y + _ = _
      rcases bool_alt b j with rfl|rfl
      · simpa using l.symm
      simp [e]
    rw [far o zw]; exact delO o zu
  have l' : (C j).d u = (T j).d u + 1 := delR r
  rcases bool_alt i j with eq|eq
  · subst i
    exact iff_of_true ⟨j,by rw [l',t.1],by rw [← e,t.2]⟩ rfl
  subst i
  exact iff_of_false (noDef (i := !j) (e ▸ t.1 : (C (!j)).d u = 1)) (by simp)

theorem fuseLift (l : Light G v u x) (m : Light G v w y)
    (uw : u ≠ w) (xw : x ≠ w) (yu : y ≠ u) (xy : x ≠ y) (M : Max G 4)
    (b : Bip G → Bip (Fused G u w x y))
    (h : Good (Fused G u w x y) C) (o : One (Fused G u w x y) C) :
    ∃ D, Good G D ∧ One G D := by
  have vu := Graph.ne l.1; have vw := Graph.ne m.1
  have xu := (Graph.ne l.2.1).symm; have yw := (Graph.ne m.2.1).symm
  have vx := l.2.2.1; have vy := m.2.2.1
  let H := G.hide {u,w}
  have a : H.d u = 0 := isolate _ (by simp) G
  have d : H.d w = 0 := isolate _ (by simp) G
  obtain ⟨B,i,j,g,p,q,f,t⟩ := unFuse (H := H) h xu xw yu yw xy uw a d
  have r : Ready ((H.add x u).add y w) v u w := by
    have R := ready vu vw uw a d
    exact ⟨vu,vw,uw,by simp [Edge,vu,vw,vx,vy,R.nu],by simp [Edge,vu,vw,vx,vy,R.nw]⟩
  have dv : ((H.add x u).add y w).d v ≤ 2 := by
    rw [addO vy vw,addO vx vu]
    have eq : G.d v = H.d v + 2 := hide2 l.1 m.1 uw
    have := M v; omega
  have e := sync (f _ vu vw)
  have step : ∃ D, Good (Arms ((H.add x u).add y w) v u w) D ∧ Lift B D v u w ∧
      (Def D u ∨ Def D w → Def C v ∨ Def C u) ∧ ¬(Def D u ∧ Def D w) := by
    by_cases z : i = j
    · subst j
      have k := t.mpr rfl
      obtain ⟨D,s,L,P⟩ := arms_same g r p q dv (fun a => vu ((o _ (e.mp a)).2 _ k))
      exact ⟨D,s,L,fun _ => .inr k,P⟩
    obtain ⟨D,s,L,W,P⟩ := arms_split g r p q dv z
    exact ⟨D,s,L,fun r => .inl (e.mp (W r)),P⟩
  obtain ⟨D,s,L,W,P⟩ := step
  unfold H at s
  rw [restore2 l m uw] at s
  refine ⟨D,s,pay (R := fun z => z = v ∨ z = u) o b ?_ ?_ P⟩
  · intro z hz a b
    obtain ⟨h,k⟩ := L z hz a b
    exact ⟨(sync (f z a b)).mp h,by simp [k,a]⟩
  intro h; rcases W h with k|k
  · exact ⟨v,k,.inl rfl⟩
  exact ⟨u,k,.inr rfl⟩

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

theorem fused_valid (l : Light G v u x) (m : Light G v w y)
    (uw : u ≠ w) (xw : x ≠ w) (yu : y ≠ u) (xy : x ≠ y)
    (M : Max G 4) (T : Deg G 2) :
    Max (Fused G u w x y) 4 ∧ Deg (Fused G u w x y) 2 ∧
    (Fused G u w x y).mass < G.mass := by
  let H := G.hide {u,w}
  let K := Fused G u w x y
  have xu := (Graph.ne l.2.1).symm; have yw := (Graph.ne m.2.1).symm
  have a : H.d u = 0 := isolate _ (by simp) G
  have n : u ∉ H.N x := fun t => absent a _ (H.sym t)
  have f : u ∉ (H.add x u).N y := by
    have e : u ∉ H.N y := fun t => absent a _ (H.sym t)
    simp [Edge,e,xy.symm,yu]
  have ku : K.d u = 2 := by rw [show K = (H.add x u).add y u from rfl,addR yu f,addR xu n,a]
  have kw : K.d w = 0 := by
    rw [show K = (H.add x u).add y u from rfl,addO yw.symm uw.symm,addO xw.symm uw.symm]
    exact isolate _ (by simp) G
  have le (z) : K.d z ≤ G.d z := by
    by_cases t : z = u
    · subst z; rw [ku,l.2.2.2]
    rw [show K = (H.add x u).add y u from rfl]
    by_cases b : z = y
    · subst z; rw [addL yu f,addO xy.symm yu,hide1 (G.sym m.2.1)]
      exact Nat.add_le_add_right (card_le_card (by intro a h; simp [H] at h ⊢; grind)) _
    rw [addO b t]
    by_cases c : z = x
    · subst z; rw [addL xu n,hide1 (G.sym l.2.1)]
      exact Nat.add_le_add_right (card_le_card (by intro a h; simp [H] at h ⊢; grind)) _
    rw [addO c t]; exact (subHide G _).le _
  refine ⟨fun z => (le z).trans (M z),?_,sum_lt_sum (fun z _ => le z)
    ⟨w,mem_univ _,by rw [kw,m.2.2.2]; decide⟩⟩
  intro S hs
  by_cases t : u ∈ S
  · exact ⟨u,t,(card_le_card inter_subset_left).trans ku.le⟩
  obtain ⟨z,hz,d⟩ := T S hs
  refine ⟨z,hz,(card_le_card ?_).trans d⟩
  intro b hb
  obtain ⟨p,q⟩ := mem_inter.mp hb
  simp only [Fused,addN,hideN,Edge] at p
  exact mem_inter.mpr ⟨by grind,q⟩

theorem small {s : Finset α} (e : u ∈ s) (h : G.d u = 2) :
    (G.hide s).mass < G.mass :=
  lighter (subHide G s) (x := u) (by rw [isolate s e,h]; decide)

/-- Basavaraju et al., Conjecture 2 under the odd-cycle packing
hypothesis; includes zero defects on bipartite input. -/
theorem odd_packing (G : Graph α) (M : Max G 4) (T : Deg G 2) (P : Packing G) :
    ∃ C, Good G C ∧ One G C := by
  have recHide (s : Finset α) (h : (G.hide s).mass < G.mass) :=
    odd_packing (G.hide s) ((subHide G s).max M) ((subHide G s).deg T) ((subHide G s).pack P)
  by_cases z : ∀ x, G.d x = 0
  · have g := emptyGood z
    exact ⟨_,g,fun x d => by have := d.two g.cov; rw [z] at this; omega⟩
  by_cases e : ∃ u, G.d u = 1
  · obtain ⟨u,d⟩ := e
    obtain ⟨x,hx⟩ := card_eq_one.mp d
    have h : u ∈ G.N x := G.sym (by simp [hx])
    have q := hide1 h
    obtain ⟨C,g,o⟩ := recHide {u} (lighter (subHide G _) (x := x) (by omega))
    obtain ⟨D,s,f,_⟩ := leaf g (Graph.ne h) (by have := M x; omega) (isolate _ (by simp) _)
    rw [restore1 h d] at s
    exact ⟨D,s,fun a p => ⟨fun t => (o _ (f _ p)).1 ((subHide G _).bip t),
      fun b r => (o _ (f _ p)).2 _ (f _ r)⟩⟩
  push Not at e
  by_cases k : ∃ v u x, Light G v u x ∧ G.d v = 3
  · obtain ⟨v,u,x,l,d⟩ := k
    obtain ⟨C,g,o⟩ := recHide {u} (small (by simp : u ∈ ({u} : Finset α)) l.2.2.2)
    obtain ⟨D,s,f⟩ := pivot3 g (Graph.ne l.2.1).symm (Graph.ne l.1) l.2.2.1
      (by have := hide1 (G.sym l.2.1); have := M x; omega) (isolate _ (by simp) _)
      (by have := hide1 l.1; omega)
    rw [l.restore] at s
    have r (y) (dy : Def D y) := f y dy
    refine ⟨D,s,pay (u := u) (w := v) (R := fun z => z = v) o (subHide G _).bip ?_ ?_
      (fun h => (r _ h.2).1 rfl)⟩
    · intro y dy a b; exact ⟨by simpa [a] using (r y dy).2,b⟩
    rintro (t|t)
    · exact ⟨v,by simpa using (r _ t).2,rfl⟩
    exact ((r v t).1 rfl).elim
  obtain ⟨v,u,w,h,i,uw,du,dw⟩ := twoLow e (core M T e k) z
  have vu := Graph.ne h; have vw := Graph.ne i
  have a := isolate {u,w} (by simp : u ∈ ({u,w} : Finset α)) G
  have b := isolate {u,w} (by simp : w ∈ ({u,w} : Finset α)) G
  have dv : (G.hide {u,w}).d v ≤ 2 := by have := hide2 h i uw; have := M v; omega
  by_cases j : w ∈ G.N u
  · obtain ⟨C,g,o⟩ := recHide {u,w} (small (by simp : u ∈ ({u,w} : Finset α)) du)
    have t : Bip (G.hide {u,w}) := by
      refine (splitPack P (subHide G {u,w})).resolve_right (triOdd (v := v) (u := u) (w := w)
        (mn.mpr ⟨h,by simp⟩) (mn.mpr ⟨i,by simp⟩) (mn.mpr ⟨j,by simp⟩))
    obtain ⟨D,f,L,n⟩ := triangle g vu vw uw a b dv
    rw [restoreTri (G := G) (v := v) (u := u) (w := w) ⟨h,j,vw,du⟩ ⟨i,G.sym j,vu,dw⟩] at f
    have only (x) (dx : Def D x) : x = u := by
      by_contra q
      have r : x ≠ w := by rintro rfl; exact n dx
      exact (o x (L x dx q r).1).1 t
    exact ⟨D,f,fun x dx => ⟨triOdd h i j,fun y dy => (only x dx).trans (only y dy).symm⟩⟩
  obtain ⟨x,l⟩ := light h du
  obtain ⟨y,m⟩ := light i dw
  have xw : x ≠ w := by rintro rfl; exact j l.2.1
  have yu : y ≠ u := by rintro rfl; exact j (G.sym m.2.1)
  by_cases xy : x = y
  · subst y
    obtain ⟨C,g,o⟩ := recHide {u,w} (small (by simp : u ∈ ({u,w} : Finset α)) du)
    have vx := l.2.2.1
    have dx : (G.hide {u,w}).d x ≤ 2 := by
      have := hide2 (G.sym l.2.1) (G.sym m.2.1) uw; have := M x; omega
    obtain ⟨D,f,L,n,q,c⟩ := twin g vu vw uw yu xw vx a b dv dx
      (fun p => vx ((o _ p.1).2 _ p.2))
    unfold Twins Arms at f
    change Good (Arms (((G.hide {u,w}).add x u).add x w) v u w) D at f
    rw [restore2 l m uw] at f
    refine ⟨D,f,pay (u := u) (w := w) (R := fun z => z = v ∨ z = x) o (subHide G _).bip
      ?_ ?_ (fun p => n p.2)⟩
    · intro y t a b; exact ⟨(L y t a b).1,fun p => p.elim (L y t a b).2
        (fun e => q (e ▸ t))⟩
    intro t; rcases c (t.resolve_right n) with k|k
    · exact ⟨v,k,.inl rfl⟩
    exact ⟨x,k,.inr rfl⟩
  obtain ⟨M',T',lt⟩ := fused_valid l m uw xw yu xy M T
  obtain ⟨P',f⟩ := fused_pack P l m uw xw
  obtain ⟨C,g,o⟩ := odd_packing _ M' T' P'
  exact fuseLift l m uw xw yu xy M f g o
termination_by G.mass

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

/-- A symmetric irreflexive partial matching. We allow pairs involving
other vertices too: these are satisfied automatically. -/
structure Pairs (P : α → α → Prop) : Prop where
  sym : ∀ {x y}, P x y → P y x
  ne : ∀ {x y}, P x y → x ≠ y
  uniq : ∀ {x y z}, P x y → P x z → y = z

def Sat (P : α → α → Prop) (C : Paint α) :=
  ∀ x y, P x y → Def C x → Def C y → False
def Flexible (G : Graph α) :=
  ∀ P, Pairs P → ∃ C, Good G C ∧ Sat P C
theorem odd_flex (m : Max G 4) (t : Deg G 2) (p : Packing G) : Flexible G := by
  obtain ⟨C,g,o⟩ := odd_packing G m t p
  exact fun _ a => ⟨C,g,fun x y h e f => a.ne h ((o x e).2 y f)⟩

theorem transfer (h : Flexible G) (f : α → α) (j : ∀ z, f (f z) = z)
    (lift : ∀ C, Good G C → ∃ D, Good H D ∧ ∀ z, Def D z → Def C (f z)) :
    Flexible H := by
  intro P p
  have q : Pairs (fun x y => P (f x) (f y)) := by
    refine ⟨fun h => p.sym h,?_,?_⟩
    · intro a b t e; subst b; exact p.ne t rfl
    intro a b c t u
    simpa [j] using congrArg f (p.uniq t u)
  obtain ⟨C,g,s⟩ := h _ q
  obtain ⟨D,k,l⟩ := lift C g
  exact ⟨D,k,fun x y t a b => s _ _ (by simpa [j] using t : P (f (f x)) (f (f y))) (l x a) (l y b)⟩

def splice (P : α → α → Prop) (u w : α) (X : α → Prop) (x y : α) :=
  X x ∧ X y ∧ x ≠ u ∧ x ≠ w ∧ y ≠ u ∧ y ≠ w ∧
  (P x y ∨ P u x ∧ P w y ∨ P w x ∧ P u y)
variable {P : α → α → Prop} {X : α → Prop}
theorem Pairs.splice (p : Pairs P) (uw : u ≠ w) (X : α → Prop) :
    Pairs (splice P u w X) := by
  have s (a b) := @p.sym a b
  have e (a b) := @p.ne a b
  have q (a b c) := @p.uniq a b c
  constructor
  · intro x y; unfold General.splice; grind
  · intro x y; unfold General.splice; grind
  intro x y z; unfold General.splice
  have ux : P u x → P x u := p.sym
  have wx : P w x → P x w := p.sym
  have a := q x y u; have b := q x y w; have c := q x z u; have d := q x z w
  have l := q x u w; have m := q u y z; have n := q w y z; have k := q x y z
  grind

/-- Two alternatives for spending one defect. All other defects survive
from the exterior and avoid any ports removed from the pairing. -/
def Choice (C : Paint α) (H : Graph α) (u w : α) (X : α → Prop) :=
  ∃ D, Good H D ∧ ¬Def D w ∧
    ∀ z, Def D z → z ≠ u → Def C z ∧ X z

theorem choose_tip (p : Pairs P) (s : Sat (splice P u w X) C)
    (a : Choice C H u w X) (b : Choice C H w u X) :
    ∃ D, Good H D ∧ Sat P D := by
  have safe {u w : α} (k : Sat (splice P u w X) C) (t : Choice C H u w X)
      (n : ¬∃ z, P u z ∧ Def C z ∧ X z ∧ z ≠ u ∧ z ≠ w) :
      ∃ D, Good H D ∧ Sat P D := by
    obtain ⟨D,g,o,f⟩ := t
    refine ⟨D,g,?_⟩
    intro x y e l r
    have xw : x ≠ w := fun h => o (h ▸ l)
    have yw : y ≠ w := fun h => o (h ▸ r)
    by_cases q : x = u
    · subst x; exact n ⟨y,e,(f y r (p.ne e).symm).1,(f y r (p.ne e).symm).2,(p.ne e).symm,yw⟩
    by_cases d : y = u
    · subst y; exact n ⟨x,p.sym e,(f x l q).1,(f x l q).2,q,xw⟩
    exact k x y ⟨(f x l q).2,(f y r d).2,q,xw,d,yw,.inl e⟩ (f x l q).1 (f y r d).1
  by_cases q : ∃ z, P u z ∧ Def C z ∧ X z ∧ z ≠ u ∧ z ≠ w
  · obtain ⟨z,t,d,k,l,m⟩ := q
    apply safe (u := w) (w := u) _ b
    · rintro ⟨y,t',d',k',l',m'⟩
      exact s z y ⟨k,k',l,m,m',l',.inr (.inl ⟨t,t'⟩)⟩ d d'
    intro x y h; exact s x y (by unfold splice at *; grind)
  exact safe s a q

theorem pendantChoice (g : Good G C) (vu : v ≠ u) (vw : v ≠ w) (uw : u ≠ w)
    (a : G.d u = 0) (b : G.d w = 0) (d : G.d v ≤ 2) :
    Choice C (Arms (G.add u w) v u w) u w (fun _ => True) := by
  obtain ⟨D,t,f,n⟩ := triangle g vu vw uw a b d
  exact ⟨D,t,n,fun z e q => ⟨(f z e q (fun h => n (h ▸ e))).1,trivial⟩⟩

theorem pendant (h : Flexible G) (vu : v ≠ u) (vw : v ≠ w) (uw : u ≠ w)
    (a : G.d u = 0) (b : G.d w = 0) (d : G.d v ≤ 2) :
    Flexible (Arms (G.add u w) v u w) := by
  intro P p
  obtain ⟨C,g,s⟩ := h _ (p.splice uw (fun _ => True))
  apply choose_tip p s (pendantChoice g vu vw uw a b d)
  rw [armSwap,addComm]
  exact pendantChoice g vw vu uw.symm b a d

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

theorem twin_cap (h : Flexible G) (vu : v ≠ u) (vw : v ≠ w) (uw : u ≠ w)
    (xu : x ≠ u) (xw : x ≠ w) (vx : v ≠ x)
    (a : G.d u = 0) (b : G.d w = 0) (dv : G.d v ≤ 2) (dx : G.d x ≤ 2) :
    Flexible (Twins G v x u w) := by
  intro P p
  let X := fun z => z ≠ v ∧ z ≠ x
  let Q := splice P u w X
  have q : Pairs Q := p.splice uw X
  have r : Pairs (fun y z => Q y z ∨ Edge v x y z) := by
    have e {y z} (t : Q y z) : (y ≠ v ∧ y ≠ x) ∧ (z ≠ v ∧ z ≠ x) := ⟨t.1,t.2.1⟩
    constructor
    · rintro y z (t|t)
      · exact .inl (q.sym t)
      right; unfold Edge at *; grind
    · rintro y z (t|t)
      · exact q.ne t
      unfold Edge at *; grind
    intro y z t j k
    rcases j with j|j <;> rcases k with k|k
    · exact q.uniq j k
    · have := e j; unfold Edge at k; grind
    · have := e k; unfold Edge at j; grind
    unfold Edge at j k; grind
  obtain ⟨C,g,s⟩ := h _ r
  have t : ¬(Def C v ∧ Def C x) := fun d => s v x (.inr (.inl ⟨rfl,rfl⟩)) d.1 d.2
  have choice {u w : α} (vu : v ≠ u) (vw : v ≠ w) (uw : u ≠ w) (xu : x ≠ u)
      (xw : x ≠ w) (a : G.d u = 0) (b : G.d w = 0) :
      Choice C (Twins G v x u w) u w X := by
    obtain ⟨D,k,f,n,o,_⟩ := twin g vu vw uw xu xw vx a b dv dx t
    refine ⟨D,k,n,?_⟩
    intro z d e
    have y := f z d e (fun h => n (h ▸ d))
    exact ⟨y.1,y.2,fun h => o (h ▸ d)⟩
  apply choose_tip p (show Sat Q C from fun z y e => s z y (.inl e))
    (choice vu vw uw xu xw a b)
  rw [Twins,armSwap,armSwap G]
  exact choice vw vu uw.symm xw xu b a

theorem leafFlex (h : Flexible G) (e : x ≠ u) (dx : G.d x ≤ 3) (du : G.d u = 0) :
    Flexible (G.add x u) := by
  apply transfer h id (fun _ => rfl)
  intro C g
  obtain ⟨D,t,f,_⟩ := leaf g e dx du
  exact ⟨D,t,f⟩

def Ear3 (G : Graph α) (x y u w : α) := ((G.add x u).add y w).add u w

theorem earChoose (g : Good G C) (xu : x ≠ u) (xw : x ≠ w) (yu : y ≠ u) (yw : y ≠ w)
    (xy : x ≠ y) (uw : u ≠ w) (a : G.d u = 0) (b : G.d w = 0)
    (dx : G.d x ≤ 3) (dy : G.d y ≤ 3) :
    Choice C (Ear3 G x y u w) u w (fun _ => True) := by
  obtain ⟨A,k,f,i,l⟩ := leaf g xu dx a
  obtain ⟨B,h,p,j,m⟩ := leaf k yw (by rw [addO xy.symm yu]; exact dy)
    (by rw [addO xw.symm uw.symm,b])
  have n : w ∉ ((G.add x u).add y w).N u := by simp [Edge,yu.symm,uw,xu.symm,xw.symm,absent a]
  have z : (B (!j)).d w = 0 := m.2
  have o : ((G.add x u).add y w).d u = 1 := by rw [addO yu.symm uw,addR xu
    (fun t => absent a _ (G.sym t)),a]
  have r := (h.cov.sub (!j)).le u
  have t := h.step uw n (show (B (!j)).d u ≤ 1 by omega) (by omega) (.inr (.inl z))
  have nw : ¬Def (put B u w (!j)) w :=
    noDef (i := !j) (by rw [rightD h.cov uw n,z,ite_eq_left rfl])
  exact ⟨_,t,nw,fun z d e => ⟨f _ (p _ ((away e (fun h : z = w => nw (h ▸ d))).mp d)),trivial⟩⟩

theorem ear3 (h : Flexible G) (xu : x ≠ u) (xw : x ≠ w) (yu : y ≠ u) (yw : y ≠ w)
    (xy : x ≠ y) (uw : u ≠ w) (a : G.d u = 0) (b : G.d w = 0)
    (dx : G.d x ≤ 3) (dy : G.d y ≤ 3) :
    Flexible (Ear3 G x y u w) := by
  intro P p
  obtain ⟨C,g,s⟩ := h _ (p.splice uw (fun _ => True))
  apply choose_tip p s (earChoose g xu xw yu yw xy uw a b dx dy)
  have e : Ear3 G x y u w = Ear3 G y x w u := by
    apply Graph.ext; intro z t; simp only [Ear3,addN,Edge]; grind
  rw [e]
  exact earChoose g yw yu xw xu xy.symm uw.symm b a dy dx

/-- Long ear: reserve two internal vertices, or grow the path from x
by one fresh vertex before adjoining the remaining ear. -/
inductive Ear : Graph α → α → α → Graph α → Prop
  | three {G : Graph α} {x y u w : α} :
    x ≠ u → x ≠ w → y ≠ u → y ≠ w → x ≠ y → u ≠ w →
    G.d u = 0 → G.d w = 0 → Ear G x y (Ear3 G x y u w)
  | more {G H : Graph α} {x y u : α} :
    x ≠ u → x ≠ y → y ≠ u → G.d u = 0 → Ear (G.add x u) u y H → Ear G x y H

theorem long_ear (h : Flexible G) (e : Ear G x y H)
    (dx : G.d x ≤ 3) (dy : G.d y ≤ 3) : Flexible H := by
  induction e with
  | three a b c d t f i j => exact ear3 h a b c d t f i j dx dy
  | more a b c d _ ih =>
    apply ih (leafFlex h a dx d)
    · rw [addR a (fun t => absent d _ (Graph.sym _ t)),d]; decide
    rw [addO b.symm c]; exact dy

theorem double_subdivision (h : Flexible G) (e : y ∈ G.N x)
    (uw : u ≠ w) (a : G.d u = 0) (b : G.d w = 0) :
    Flexible (Ear3 (G.del x y) x y u w) := by
  have xy := Graph.ne e
  have xu : x ≠ u := by rintro rfl; exact absent a _ e
  have xw : x ≠ w := by rintro rfl; exact absent b _ e
  have yu : y ≠ u := by rintro rfl; exact absent a _ (G.sym e)
  have yw : y ≠ w := by rintro rfl; exact absent b _ (G.sym e)
  apply transfer h id (fun _ => rfl)
  intro C g
  obtain ⟨i,t⟩ := (g.cov x y).1.mp e
  let A := trim C x y
  have k := g.trim x y
  have au : (G.del x y).d u = 0 := by rw [delO xu.symm yu.symm,a]
  have aw : (G.del x y).d w = 0 := by rw [delO xw.symm yw.symm,b]
  have n : u ∉ (G.del x y).N x := fun t => absent au _ ((G.del x y).sym t)
  have l : (C i).d x = (A i).d x + 1 := delL t
  have r : (C i).d y = (A i).d y + 1 := delR t
  have p := g.cap i x; have q := g.cap i y
  have f := k.step xu n (show (A i).d x ≤ 1 by omega)
    (by simp [zero k.cov au]) (.inr (.inl (zero k.cov au _)))
  have d : ((G.del x y).add x u).d w = 0 := by rw [addO xw.symm uw.symm,aw]
  have m : w ∉ ((G.del x y).add x u).N y := fun t => absent d _ (Graph.sym _ t)
  have s := f.step yw m (show (put A x u i i).d y ≤ 1 by rw [far xy.symm yu]; omega)
    (by simp [zero f.cov d]) (.inr (.inl (zero f.cov d _)))
  have o : w ∉ (((G.del x y).add x u).add y w).N u := by
    simp [Edge,yu.symm,uw,xu.symm,xw.symm,absent au]
  let B := put (put A x u i) y w i
  have j : (B (!i)).d u = 0 := by
    simp [B,far yu.symm uw,rightD k.cov xu n,zero k.cov au,A]
  have j' : (B (!i)).d w = 0 := by simp [B,rightD f.cov yw m,zero f.cov d,A]
  have z := s.step uw o (show (B (!i)).d u ≤ 1 by omega) (show (B (!i)).d w ≤ 1 by omega) (.inl j)
  refine ⟨_,z,?_⟩
  intro v hv
  have vu : v ≠ u := by
    rintro rfl
    exact noDef (i := !i) (by rw [leftD s.cov uw o,ite_eq_left rfl]; exact congrArg (· + 1) j) hv
  have vw : v ≠ w := by
    rintro rfl
    exact noDef (i := !i) (by rw [rightD s.cov uw o,ite_eq_left rfl]; exact congrArg (· + 1) j') hv
  have eq : A (!i) = C (!i) := by
    have no := (g.cov x y).2 i t
    have no' : x ∉ (C (!i)).N y := fun a => no ((C (!i)).sym a)
    apply Graph.ext; intro z t; simp only [A,trim,delN,Edge]; grind
  apply (sync (C := C) (D := B) (z := v) ?_).mp ((away vu vw).mp hv)
  intro c
  unfold B A
  by_cases vx : v = x
  · subst v; rw [far xy xw,leftD k.cov xu n]
    change (A c).d x + _ = _
    rcases bool_alt c i with rfl|rfl
    · simpa using l.symm
    simp [eq]
  by_cases vy : v = y
  · subst v; rw [leftD f.cov yw m,far xy.symm yu]
    change (A c).d y + _ = _
    rcases bool_alt c i with rfl|rfl
    · simpa using r.symm
    simp [eq]
  rw [far vy vw,far vx vu]; exact delO vx vy

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

def Side (G : Graph α) (a v u : α) := ((G.add a v).add a u).add v u
def Fan (G : Graph α) (a b v u w : α) := Side (Side G a v u) b v w

def bump (i j k : Bool) : ℕ := (if i = k then 1 else 0) + (if j = k then 1 else 0)

structure Rules (A V : Bool → ℕ) (i j k : Bool) : Prop where
  l : A i ≤ 1
  r : V i ≤ 1
  ok : A i = 0 ∨ V i = 0
  l' : A j + (if i = j then 1 else 0) ≤ 1
  r' : V k + (if i = k then 1 else 0) ≤ 1
  ok' : V k + (if i = k then 1 else 0) = 0 ∨ j ≠ k

theorem side {k : Bool} (g : Good G C) (av : a ≠ v) (au : a ≠ u) (vu : v ≠ u)
    (n : v ∉ G.N a) (d : G.d u = 0) (da : 1 ≤ G.d a)
    (p : Rules (fun t => (C t).d a) (fun t => (C t).d v) i j k) :
    ∃ B, Good (Side G a v u) B ∧ ¬Def B a ∧ (Def B u → j = k) ∧
      (∀ t, (B t).d v = (C t).d v + bump i k t) ∧
      (∀ z, z ≠ a → z ≠ v → z ≠ u → ∀ t, (B t).d z = (C t).d z) := by
  have f := g.step av n p.l p.r (p.ok.imp_right Or.inl)
  have z : (G.add a v).d u = 0 := by rw [addO au.symm vu.symm,d]
  have no (x) : u ∉ (G.add a v).N x := fun t => absent z _ ((G.add a v).sym t)
  have h := f.step au (no a) (show (put C a v i j).d a ≤ 1 by rw [leftD g.cov av n]; exact p.l')
    (by simp [zero f.cov z]) (.inr (.inl (zero f.cov z _)))
  have o : u ∉ ((G.add a v).add a u).N v := by simp [Edge,no,av.symm,vu]
  have l (t) : (put (put C a v i) a u j t).d v = (C t).d v + if i = t then 1 else 0 := by
    rw [far av.symm vu,rightD g.cov av n]
  have r (t) : (put (put C a v i) a u j t).d u = if j = t then 1 else 0 := by
    rw [rightD f.cov au (no a),zero f.cov z,zero_add]
  have s := h.step vu o (show (put (put C a v i) a u j k).d v ≤ 1 by rw [l]; exact p.r')
    (by rw [r]; split <;> decide) (by
      rcases p.ok' with q|q
      · exact .inl ((l k).trans q)
      exact .inr (.inl (by rw [r,ite_eq_right q])))
  refine ⟨_,s,?_,?_,?_,?_⟩
  · intro e; have t := e.two s.cov
    rw [addO av au,addL au (no a),addL av n] at t; omega
  · intro e; by_contra q
    exact noDef (i := k) (by rw [rightD h.cov vu o,r]; simp [q]) e
  · intro t; rw [leftD h.cov vu o,l,bump,Nat.add_assoc]
  intro y ya yv yu t; rw [far yv yu,far ya yu,far ya yv]

def Plan (C : Paint α) (a b : α) :=
  ∃ i j k p q r,
    Rules (fun t => (C t).d a) (fun _ => 0) i j k ∧
    Rules (fun t => (C t).d b) (bump i k) p q r ∧
    (∀ t, bump i k t + bump p r t = 2) ∧
    (j = k → Def C b) ∧ (q = r → Def C a)

theorem plan (g : Good G C) (da : G.d a ≤ 2) (db : G.d b ≤ 2) (order : Def C a → Def C b) : Plan C a b := by
  by_cases l : Def C a
  · obtain ⟨i,x,y⟩ := l
    have e (t) : bump (!i) i t = 1 := by cases i <;> cases t <;> decide
    have h := order ⟨i,x,y⟩
    · obtain ⟨j,p,q⟩ := h
      refine ⟨!i,!i,i,!j,!j,j,?_,?_,?_,by simp,by simp⟩
      · constructor <;> simp [y]
      · constructor <;> simp [e,q]
      intro t; rw [e]; cases j <;> cases t <;> decide
  have f := free g.cov da l
  by_cases h : Def C b
  · obtain ⟨i,x,y⟩ := h
    have e (t) : bump i (!i) t = 1 := by cases i <;> cases t <;> decide
    refine ⟨i,!i,!i,!i,!i,i,?_,?_,?_,fun _ => ⟨i,x,y⟩,by simp⟩
    · constructor <;> simp [f]
    · constructor <;> simp [e,y]
    intro t; rw [e]; cases i <;> cases t <;> decide
  have q := free g.cov db h
  refine ⟨true,false,true,false,true,false,?_,?_,?_,by simp,by simp⟩
  · constructor <;> simp [f]
  · constructor <;> simp [bump,q]
  intro t; cases t <;> decide

structure Frame (G : Graph α) (a b v u w : α) : Prop where
  ab : a ≠ b
  av : a ≠ v
  au : a ≠ u
  aw : a ≠ w
  bv : b ≠ v
  bu : b ≠ u
  bw : b ≠ w
  vu : v ≠ u
  vw : v ≠ w
  uw : u ≠ w
  dv : G.d v = 0
  du : G.d u = 0
  dw : G.d w = 0
  da : 1 ≤ G.d a ∧ G.d a ≤ 2
  db : 1 ≤ G.d b ∧ G.d b ≤ 2

def Shift (C D : Paint α) (a b v u w : α) :=
  ¬Def D a ∧ ¬Def D b ∧ ¬Def D v ∧ (Def D u → Def C b) ∧ (Def D w → Def C a) ∧
    (∀ z, Def D z → z ≠ u → z ≠ w → Def C z)

theorem orderedFan (g : Good G C) (s : Frame G a b v u w) (order : Def C a → Def C b) :
    ∃ D, Good (Fan G a b v u w) D ∧ Shift C D a b v u w := by
  obtain ⟨i,j,k,p,q,r,h,l,e,m,n⟩ := plan g s.da.2 s.db.2 order
  have no : v ∉ G.N a := fun t => absent s.dv _ (G.sym t)
  obtain ⟨B,hb,A,U,V,O⟩ := side (i := i) (j := j) (k := k) g s.av s.au s.vu no s.du s.da.1
    (by simpa only [zero g.cov s.dv] using h)
  have no' : v ∉ (Side G a v u).N b := by
    have t : v ∉ G.N b := fun t => absent s.dv _ (G.sym t)
    simp [Side,Edge,t,s.ab.symm,s.bv,s.bu]
  have o : (Side G a v u).d w = 0 := by
    rw [Side,addO s.vw.symm s.uw.symm,addO s.aw.symm s.uw.symm,addO s.aw.symm s.vw.symm,s.dw]
  have a' : 1 ≤ (Side G a v u).d b := by
    rw [Side,addO s.bv s.bu,addO s.ab.symm s.bu,addO s.ab.symm s.bv]; exact s.db.1
  obtain ⟨D,d,Y,W,Z,T⟩ := side (i := p) (j := q) (k := r) hb s.bv s.bw s.vw no' o a' (by
    simp only [O b s.ab.symm s.bv s.bu,V,zero g.cov s.dv,zero_add]; exact l)
  have A' : ¬Def D a := fun t => A ((sync (T a s.ab s.av s.aw)).mp t)
  have V' : ¬Def D v := by
    have c (t) : (D t).d v = 2 := by rw [Z,V,zero g.cov s.dv,zero_add,e]
    simp [Def,c]
  refine ⟨D,d,A',Y,V',fun t => m (U ((sync (T u s.bu.symm s.vu.symm s.uw)).mp t)),
    fun t => n (W t),?_⟩
  intro z t zu zw
  have za : z ≠ a := fun h => A' (h ▸ t)
  have zb : z ≠ b := fun h => Y (h ▸ t)
  have zv : z ≠ v := fun h => V' (h ▸ t)
  exact (sync (O z za zv zu)).mp ((sync (T z zb zv zw)).mp t)

theorem fan (h : Flexible G) (s : Frame G a b v u w) : Flexible (Fan G a b v u w) := by
  let f := fun z => if z = u then b else if z = w then a else
    if z = a then w else if z = b then u else z
  have ab := s.ab; have au := s.au; have aw := s.aw
  have bu := s.bu; have bw := s.bw; have uw := s.uw
  apply transfer h f (by intro z; unfold f; grind)
  intro C g
  have get : ∃ D, Good (Fan G a b v u w) D ∧ Shift C D a b v u w := by
    by_cases q : Def C a → Def C b
    · exact orderedFan g s q
    have r : Frame G b a v w u := ⟨ab.symm,s.bv,bw,bu,s.av,aw,au,s.vw,s.vu,
      uw.symm,s.dv,s.dw,s.du,s.db,s.da⟩
    obtain ⟨D,d,t⟩ := orderedFan g r (by grind)
    have e : Fan G a b v u w = Fan G b a v w u := by
      apply Graph.ext; intro z x; simp only [Fan,Side,addN]; grind
    rw [e]; exact ⟨D,d,by unfold Shift at *; grind⟩
  obtain ⟨D,d,t⟩ := get
  refine ⟨D,d,?_⟩
  intro z dz
  unfold f; unfold Shift at t; grind

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

structure Matched (G : Graph α) (v u a w b : α) : Prop where
  nu : u ∈ G.N v
  na : a ∈ G.N v
  nw : w ∈ G.N v
  nb : b ∈ G.N v
  left : a ∈ G.N u
  right : b ∈ G.N w
  uw : u ≠ w
  ub : u ≠ b
  aw : a ≠ w
  ab : a ≠ b
def Paired (G : Graph α) := ∀ v, G.d v = 4 → ∃ u a w b, Matched G v u a w b
theorem Matched.flipL (h : Matched G v u a w b) : Matched G v a u w b :=
  ⟨h.na,h.nu,h.nw,h.nb,G.sym h.left,h.right,h.aw,h.ab,h.uw,h.ub⟩
theorem Matched.flipR (h : Matched G v u a w b) : Matched G v u a b w :=
  ⟨h.nu,h.na,h.nb,h.nw,h.left,G.sym h.right,h.ub,h.uw,h.ab,h.aw⟩
theorem Matched.all (h : Matched G v u a w b) (d : G.d v = 4) :
    G.N v = {u,a,w,b} := by
  apply Eq.symm; apply eq_of_subset_of_card_le
  · intro z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl
    · exact h.nu
    · exact h.na
    · exact h.nw
    exact h.nb
  · exact d.le.trans (card_eq_four.mpr ⟨u,a,w,b,Graph.ne h.left,h.uw,h.ub,h.aw,h.ab,
      Graph.ne h.right,rfl⟩).ge

theorem Paired.hide (h : Paired G) (m : Max G 4) (s) : Paired (G.hide s) := by
  intro v d
  have t := (subHide G s).le v
  have q : G.d v = 4 := by have := m v; omega
  have e := (subHide G s).eq (d.trans q.symm)
  obtain ⟨u,a,w,b,f⟩ := h v q
  have r (x) (k : x ∈ G.N v) : x ∈ (G.hide s).N v := by rw [e]; exact k
  have p (x) (k : x ∈ G.N v) := (hideN.mp (r x k)).2.2
  exact ⟨u,a,w,b,r _ f.nu,r _ f.na,r _ f.nw,r _ f.nb,
    hideN.mpr ⟨f.left,p _ f.nu,p _ f.na⟩,hideN.mpr ⟨f.right,p _ f.nw,p _ f.nb⟩,
    f.uw,f.ub,f.aw,f.ab⟩

theorem fanCase (h : Matched G v u a w b) (d : G.d v = 4)
    (du : G.d u = 2) (dw : G.d w = 2) (da : 3 ≤ G.d a) (db : 3 ≤ G.d b)
    (m : Max G 4) (f : Flexible (G.hide {v,u,w})) : Flexible G := by
  have vu := Graph.ne h.nu; have vw := Graph.ne h.nw
  have va := Graph.ne h.na; have vb := Graph.ne h.nb
  have ua := Graph.ne h.left; have wb := Graph.ne h.right
  have a' : Light G v u a := ⟨h.nu,h.left,va,du⟩
  have b' : Light G v w b := ⟨h.nw,h.right,vb,dw⟩
  have nz : w ∉ G.N a := fun e => by
    have := (b'.N a).mp (G.sym e); exact this.elim va.symm h.ab
  have nz' : u ∉ G.N b := fun e => by
    have := (a'.N b).mp (G.sym e); exact this.elim vb.symm h.ab.symm
  have r : G.d a = (G.hide {v,u,w}).d a + 2 := by
    have t : (G.hide {v,u,w}).N a = (G.hide {v,u}).N a := by
      ext z; simp; grind
    unfold Graph.d; rw [t]
    exact hide2 (G.sym h.na) (G.sym h.left) vu
  have s : G.d b = (G.hide {v,u,w}).d b + 2 := by
    have t : (G.hide {v,u,w}).N b = (G.hide {v,w}).N b := by
      ext z; simp; grind
    unfold Graph.d; rw [t]
    exact hide2 (G.sym h.nb) (G.sym h.right) vw
  have fr : Frame (G.hide {v,u,w}) a b v u w :=
    ⟨h.ab,va.symm,ua.symm,h.aw,vb.symm,h.ub.symm,wb.symm,vu,vw,h.uw,
      isolate _ (by simp) G,isolate _ (by simp) G,isolate _ (by simp) G,
      by have := m a; omega,by have := m b; omega⟩
  have eq : Fan (G.hide {v,u,w}) a b v u w = G := by
    have t : ((G.hide {v,u,w}).add a v).add b v = G.hide {u,w} := by
      have p := h.all d
      have := G.sym h.na; have := G.sym h.nb
      have := h.aw; have := h.ub; have := h.uw
      apply Graph.ext; intro z y
      have q : v ∈ G.N z ↔ z ∈ G.N v := ⟨fun e => G.sym e, fun e => G.sym e⟩
      simp only [addN,hideN,mem_insert,mem_singleton,Edge]
      rw [p] at q; simp only [mem_insert,mem_singleton] at q
      have y' : y ∈ G.N v ↔ y = u ∨ y = a ∨ y = w ∨ y = b := by simp [p]
      grind
    refine Eq.trans ?_ (restore2 a' b' h.uw)
    rw [← t]
    apply Graph.ext; intro x y; simp only [Fan,Side,Arms,addN]; grind
  exact eq ▸ fan f fr

theorem lowPair (l : Light G v u x) (m : Light G u v y)
    (M : Max G 4) (f : Flexible (G.hide {u,v})) : Flexible G := by
  have uv := Graph.ne m.1
  have xu := (Graph.ne l.2.1).symm; have yv := (Graph.ne m.2.1).symm
  have xv := l.2.2.1.symm; have yu := m.2.2.1.symm
  have a := isolate {u,v} (by simp : u ∈ ({u,v} : Finset α)) G
  have b := isolate {u,v} (by simp : v ∈ ({u,v} : Finset α)) G
  by_cases e : x = y
  · subst y
    have t : Light G x u v := ⟨G.sym l.2.1,l.1 |> G.sym,xv,l.2.2.2⟩
    have p : Light G x v u := ⟨G.sym m.2.1,l.1,xu,m.2.2.2⟩
    rw [← restoreTri t p]
    exact pendant f xu xv uv a b (by have := hide2 t.1 p.1 uv; have := M x; omega)
  have get {x u v : α} (e : u ∈ G.N x) : (G.hide {u,v}).d x ≤ 3 := by
    have s : Sub (G.hide {u,v}) (G.hide {u}) := by
      intro z y h; simp at h ⊢; grind
    have := s.le x; have := M x; have := hide1 e; omega
  have dy : (G.hide {u,v}).d y ≤ 3 := by rw [show ({u,v} : Finset α) = {v,u} by ext; simp [or_comm]]; exact get (G.sym m.2.1)
  have t := ear3 f xu xv yu yv e uv a b (get (G.sym l.2.1)) dy
  have eq : Ear3 (G.hide {u,v}) x y u v = G := by
    have := G.sym l.2.1; have := G.sym m.2.1
    have := l.1; have := m.1
    apply Graph.ext; intro z t
    have := l.N t; have := m.N t
    have s : u ∈ G.N z → z = v ∨ z = x := fun h => (l.N z).mp (G.sym h)
    have r : v ∈ G.N z → z = u ∨ z = y := fun h => (m.N z).mp (G.sym h)
    simp only [Ear3,addN,hideN,mem_insert,mem_singleton,Edge]
    have := l.2.1; have := m.2.1
    grind
  rwa [eq] at t

/-- Prescribed disjoint pairs, with a matching inside every four-neighborhood. -/
theorem paired_neighborhoods (G : Graph α) (M : Max G 4) (T : Deg G 2) (P : Paired G) :
    Flexible G := by
  have ih (s) (lt : (G.hide s).mass < G.mass) :=
    paired_neighborhoods (G.hide s) ((subHide G _).max M) ((subHide G _).deg T) (P.hide M s)
  by_cases z : ∀ x, G.d x = 0
  · have g := emptyGood z
    exact fun _ _ => ⟨_,g,fun x _ _ d _ => by have := d.two g.cov; rw [z] at this; omega⟩
  by_cases e : ∃ u, G.d u = 1
  · obtain ⟨u,d⟩ := e
    obtain ⟨x,hx⟩ := card_eq_one.mp d
    have h : u ∈ G.N x := G.sym (by simp [hx])
    have q := hide1 h
    have f := ih {u} (lighter (subHide G _) (x := x) (by omega))
    rw [← restore1 h d]
    exact leafFlex f (Graph.ne h) (by have := M x; omega) (isolate _ (by simp) _)
  push Not at e
  by_cases k : ∃ v u x, Light G v u x ∧ G.d v = 3
  · obtain ⟨v,u,x,l,d⟩ := k
    have f := ih {u} (small (by simp : u ∈ ({u} : Finset α)) l.2.2.2)
    apply transfer f (fun z => if z = u then v else if z = v then u else z) (by intro z; grind)
    intro C g
    obtain ⟨D,s,r⟩ := pivot3 g (Graph.ne l.2.1).symm (Graph.ne l.1) l.2.2.1
      (by have := hide1 (G.sym l.2.1); have := M x; omega) (isolate _ (by simp) _)
      (by have := hide1 l.1; omega)
    rw [l.restore] at s
    exact ⟨D,s,fun z dz => by have := r z dz; grind⟩
  have r (x y) (hy : y ∈ G.N x) (dx : G.d x = 2) (dy : G.d y = 2) : Flexible G := by
    obtain ⟨a,l⟩ := light hy dy
    obtain ⟨b,m⟩ := light (G.sym hy) dx
    exact lowPair l m M (ih _ (small (by simp : y ∈ ({y,x} : Finset α)) dy))
  rcases core M T e k with m|⟨v,d,q⟩
  · obtain ⟨v,u,w,h,i,_,du,_⟩ := twoLow e (.inl m) z
    exact r v u h (by have := hide1 h; have := m v; have := e v; omega) du
  obtain ⟨u,a,w,b,h⟩ := P v d
  have l (y) (t : y ∈ G.N v) : G.d y = 2 ∨ 3 ≤ G.d y := by
    have := hide1 (G.sym t); have := e y; omega
  have run {u a w b} (h : Matched G v u a w b) (du : G.d u = 2) (dw : G.d w = 2)
      (da : 3 ≤ G.d a) (db : 3 ≤ G.d b) :=
    fanCase h d du dw da db M (ih {v,u,w} (small (u := u) (by simp) du))
  have no3 {x y z} (hx : x ∈ G.N v) (hy : y ∈ G.N v) (hz : z ∈ G.N v)
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
      ¬(3 ≤ G.d x ∧ 3 ≤ G.d y ∧ 3 ≤ G.d z) := by
    rintro ⟨i,j,k⟩; have := q x y z hx hy hz i j k; grind
  have := no3 h.nu h.na h.nw (Graph.ne h.left) h.uw h.aw
  have := no3 h.nu h.na h.nb (Graph.ne h.left) h.ub h.ab
  have := no3 h.nu h.nw h.nb h.uw h.ub (Graph.ne h.right)
  have := no3 h.na h.nw h.nb h.aw h.ab (Graph.ne h.right)
  have := r u a h.left; have := r w b h.right
  have := run h; have := run h.flipL; have := run h.flipR; have := run h.flipL.flipR
  have := l _ h.nu; have := l _ h.na; have := l _ h.nw; have := l _ h.nb
  grind
termination_by G.mass


def ClawFree (G : Graph α) := ∀ v x y z, x ∈ G.N v → y ∈ G.N v → z ∈ G.N v →
  x ≠ y → x ≠ z → y ≠ z → y ∈ G.N x ∨ z ∈ G.N x ∨ z ∈ G.N y

theorem noClique (d : Deg G 2) (xv : x ∈ G.N v) (yv : y ∈ G.N v) (zv : z ∈ G.N v)
    (xy : y ∈ G.N x) (xz : z ∈ G.N x) (yz : z ∈ G.N y) : False := by
  let S : Finset α := {v,x,y,z}
  obtain ⟨t,h,p⟩ := d S (by simp [S])
  have k {a b c} (i : a ∈ S) (j : b ∈ S) (l : c ∈ S)
      (u : a ∈ G.N t) (w : b ∈ G.N t) (q : c ∈ G.N t)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
    have e : ({a,b,c} : Finset α) ⊆ G.N t ∩ S := by
      intro r hr; simp at hr
      rcases hr with rfl|rfl|rfl
      · exact mem_inter.mpr ⟨u,i⟩
      · exact mem_inter.mpr ⟨w,j⟩
      exact mem_inter.mpr ⟨q,l⟩
    have := (card_le_card e).trans p
    rw [card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩] at this; omega
  simp [S] at h; rcases h with rfl|rfl|rfl|rfl
  · exact k (by simp [S]) (by simp [S]) (by simp [S]) xv yv zv (Graph.ne xy) (Graph.ne xz) (Graph.ne yz)
  · exact k (by simp [S]) (by simp [S]) (by simp [S]) (G.sym xv) xy xz (Graph.ne yv) (Graph.ne zv) (Graph.ne yz)
  · exact k (by simp [S]) (by simp [S]) (by simp [S]) (G.sym yv) (G.sym xy) yz (Graph.ne xv) (Graph.ne zv) (Graph.ne xz)
  exact k (by simp [S]) (by simp [S]) (by simp [S]) (G.sym zv) (G.sym xz) (G.sym yz)
    (Graph.ne xv) (Graph.ne yv) (Graph.ne xy)

theorem claw_neighbors (d : Deg G 2) (h : ClawFree G) (dv : 4 ≤ G.d v) :
    G.d v = 4 ∧ ∃ x y z a, Matched G v x y z a := by
  let S := insert v (G.N v)
  obtain ⟨x,hx,p⟩ := d S (by simp [S])
  have xv : x ∈ G.N v := by
    rcases mem_insert.mp hx with e|e
    · subst x
      have := (card_le_card (show G.N v ⊆ G.N v ∩ S from
        fun t ht => mem_inter.mpr ⟨ht,mem_insert_of_mem ht⟩)).trans p
      exact absurd this (show ¬ G.d v ≤ 2 by omega)
    exact e
  let R := (G.N v).erase x
  let T := R \ G.N x
  have t : T.card ≤ 2 := by
    by_contra! q
    obtain ⟨A,s,ce⟩ := exists_subset_card_eq (show 3 ≤ T.card from q)
    obtain ⟨a,b,c,i,j,k,rfl⟩ := card_eq_three.mp ce
    have z {y} (e : y ∈ ({a,b,c} : Finset α)) := mem_sdiff.mp (s e)
    have l := z (show a ∈ ({a,b,c} : Finset α) by simp)
    have m := z (show b ∈ ({a,b,c} : Finset α) by simp)
    have n := z (show c ∈ ({a,b,c} : Finset α) by simp)
    have pair {y z} (r : y ∈ R ∧ y ∉ G.N x) (s : z ∈ R ∧ z ∉ G.N x) (e : y ≠ z) :
        z ∈ G.N y :=
      ((h v x y z xv (mem_erase.mp r.1).2 (mem_erase.mp s.1).2
        (mem_erase.mp r.1).1.symm (mem_erase.mp s.1).1.symm e).resolve_left r.2).resolve_left s.2
    exact noClique d (mem_erase.mp l.1).2 (mem_erase.mp m.1).2 (mem_erase.mp n.1).2
      (pair l m i) (pair l n j) (pair m n k)
  have f : R ∩ G.N x ⊆ (G.N x ∩ S).erase v := by
    intro y hy
    obtain ⟨r,l⟩ := mem_inter.mp hy
    have o := (mem_erase.mp r).2
    exact mem_erase.mpr ⟨(Graph.ne o).symm,mem_inter.mpr ⟨l,mem_insert_of_mem o⟩⟩
  have := card_le_card f
  have := card_erase_add_one (mem_inter.mpr ⟨G.sym xv,mem_insert_self v (G.N v)⟩)
  have r : R.card + 1 = G.d v := card_erase_add_one xv
  have k : T.card + (R ∩ G.N x).card = R.card := card_sdiff_add_card_inter _ _
  have lt : ((G.N x ∩ S).erase v).card ≤ 1 := by unfold S at *; omega
  obtain ⟨a,b,ab,e⟩ := card_eq_two.mp (show T.card = 2 by omega)
  obtain ⟨y,l⟩ := card_eq_one.mp (show (R ∩ G.N x).card = 1 by omega)
  obtain ⟨ay,ny⟩ := mem_inter.mp (show y ∈ R ∩ G.N x by simp [l])
  have ma : a ∈ T := by simp [e]
  have mb : b ∈ T := by simp [e]
  obtain ⟨ra,na⟩ := mem_sdiff.mp ma; obtain ⟨rb,nb⟩ := mem_sdiff.mp mb
  obtain ⟨ax,av⟩ := mem_erase.mp ra; obtain ⟨bx,bv⟩ := mem_erase.mp rb
  have o := ((h v x a b xv av bv ax.symm bx.symm ab).resolve_left na).resolve_left nb
  exact ⟨by omega,x,y,a,b,xv,(mem_erase.mp ay).2,av,bv,ny,o,ax.symm,bx.symm,
    fun eq => na (eq ▸ ny),fun eq => nb (eq ▸ ny)⟩

theorem claw_free (d : Deg G 2) (h : ClawFree G) : Flexible G := by
  apply paired_neighborhoods G _ d
  · exact fun _ e => (claw_neighbors d h e.ge).2
  intro v
  by_cases t : 4 ≤ G.d v
  · exact (claw_neighbors d h t).1.le
  omega

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

/-- Flip colors on a union of components, without affecting path structure. -/
theorem flip (h : Good G C) {S : Finset α} (s : Closed G S) :
    ∃ B, Good G B ∧ (∀ x ∈ S, ∀ i, (B i).d x = (C (!i)).d x) ∧
      (∀ x ∉ S, ∀ i, (B i).d x = (C i).d x) ∧ (∀ x, Def B x ↔ Def C x) := by
  let f := fun (x : α) (i : Bool) => if x ∈ S then !i else i
  have t {x y} (e : y ∈ G.N x) : f x = f y := by
    have q : x ∈ S ↔ y ∈ S := ⟨fun a => s a e,fun a => s a (G.sym e)⟩
    simp [f,q]
  let B : Paint α := fun i =>
    { N := fun x => (C (f x i)).N x
      sym := by
        intro x y e
        have a := h.cov.sub _ _ e
        rw [← t a]
        exact (C _).sym e
      irr := fun x => (C _).irr x }
  have eq (x i) : (B i).d x = (C (f x i)).d x := rfl
  have b : Covers G B := by
    intro x y
    change (y ∈ G.N x ↔ ∃ i, y ∈ (C (f x i)).N x) ∧ ∀ i,
      y ∈ (C (f x i)).N x → y ∉ (C (f x (!i))).N x
    have p := h.cov x y
    by_cases q : x ∈ S
    · simp [f,q,Bool.exists_bool,Bool.forall_bool] at *; grind
    simpa [f,q] using p
  refine ⟨B,⟨b,fun i x => h.cap (f x i) x,?_⟩,fun x a i => by simp [eq,f,a],
    fun x a i => by simp [eq,f,a],?_⟩
  · intro i T ht c d
    obtain ⟨x,hx⟩ := ht
    let U := T.filter fun y => f y i = f x i
    apply h.ac (f x i) U ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    · intro y hy z e
      obtain ⟨a,p⟩ := mem_filter.mp hy
      rw [← p] at e
      exact mem_filter.mpr ⟨c a e, (congrFun (t (h.cov.sub _ _ e)) i).symm.trans p⟩
    intro y hy
    obtain ⟨a,p⟩ := mem_filter.mp hy
    rw [← p]; exact d y a
  intro x
  by_cases a : x ∈ S <;> simp [Def,eq,f,a,Bool.exists_bool,or_comm]

/-- Every monochromatic degree-two vertex in the subcubic kernel
comes with a private 2-regular region. -/
def Private (G : Graph α) (C : Paint α) :=
  ∀ x, Def C x → ∃ U : Finset α, x ∈ U ∧ Closed G U ∧
    ∀ y ∈ U, G.d y = 2 ∧ (Def C y → y = x)

def Reserve (G : Graph α) (S : Finset α) :=
  ∀ T : Finset α, T.Nonempty → Closed G T → (∀ x ∈ T, G.d x = 2) → T ⊆ S → False

def SubGoal (G : Graph α) :=
  ∀ S, Reserve G S → ∃ C, Good G C ∧ (∀ x ∈ S, ¬Def C x) ∧ Private G C

theorem maximize (h : ∀ S, Reserve G S → ∃ C, Good G C ∧ ∀ x ∈ S, ¬Def C x) :
    SubGoal G := by
  classical
  intro S s
  let F := (univ : Finset α).powerset.filter fun T => S ⊆ T ∧ Reserve G T
  have m (T) : T ∈ F ↔ S ⊆ T ∧ Reserve G T := by simp [F]
  obtain ⟨A,a,p⟩ := F.exists_max_image Finset.card ⟨S,(m S).mpr ⟨Subset.refl _,s⟩⟩
  obtain ⟨l,r⟩ := (m A).mp a
  obtain ⟨C,g,f⟩ := h A r
  refine ⟨C,g,fun x hx => f x (l hx),?_⟩
  intro x dx
  have n : x ∉ A := fun t => f x t dx
  have q : ¬Reserve G (insert x A) := by
    intro o
    have := p _ ((m _).mpr ⟨Subset.trans l (subset_insert _ _),o⟩)
    rw [card_insert_of_notMem n] at this; omega
  unfold Reserve at q; push Not at q
  obtain ⟨U,u,c,d,w,_⟩ := q
  have k : x ∈ U := by
    by_contra e
    exact r U u c d (fun y hy => (mem_insert.mp (w hy)).resolve_left (fun eq => e (eq ▸ hy)))
  exact ⟨U,k,c,fun y hy => ⟨d _ hy,fun dy => (mem_insert.mp (w hy)).resolve_right
    (fun p => f y p dy)⟩⟩


theorem held {S : Finset α} (r : Reserve G S) (x y : α) :
    Reserve (G.del x y) ((S.erase x).erase y) := by
  intro T t c d f
  have b (z) (h : z ∈ T) := mem_erase.mp (f h)
  have a (z) (h : z ∈ T) := mem_erase.mp (b z h).2
  apply r T t
  · intro z hz w hw
    exact c hz (delN.mpr ⟨hw,by simp [Edge,(a z hz).1,(b z hz).1]⟩)
  · intro z hz; rw [← delO (a z hz).1 (b z hz).1]; exact d z hz
  exact fun z hz => (a z hz).2

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

def Done (G : Graph α) (S : Finset α) :=
  ∃ C, Good G C ∧ ∀ x ∈ S, ¬Def C x

theorem near_low {S : Finset α} (e : y ∈ G.N x)
    (dx : G.d x ≤ 3) (a : x ∈ S → G.d x ≠ 2) (dy : G.d y = 2)
    (s : Reserve G S) (ih : SubGoal (G.del x y)) : Done G S := by
  let H := G.del x y
  have n : y ∉ H.N x := by simp [H,Edge]
  have hx : H.d x ≤ 2 := by have := delL e; unfold H; omega
  have hy : H.d y = 1 := by have := delR e; unfold H; omega
  obtain ⟨C,g,f,p⟩ := ih _ (held s x y)
  obtain ⟨i,_,t⟩ := spare g.cov (x := y) (by change H.d y ≤ 3; omega)
  have z := t hy
  have get : ∃ B, Good H B ∧ (B i).d y = 0 ∧ (B i).d x ≤ 1 ∧ ∀ v, Def B v ↔ Def C v := by
    by_cases q : (C i).d x ≤ 1
    · exact ⟨C,g,z,q,fun _ => Iff.rfl⟩
    have h : Def C x := by
      by_contra o
      exact q (free g.cov hx o i)
    obtain ⟨U,u,c,d⟩ := p _ h
    obtain ⟨B,hb,l,r,k⟩ := flip g c
    have o : y ∉ U := by intro m; have : H.d y = 2 := (d _ m).1; omega
    refine ⟨B,hb,(r y o i).trans z,?_,k⟩
    have j : H.d x = _ := g.cov.sum x i
    rw [l x u i]; omega
  obtain ⟨B,b,r,k,o⟩ := get
  have l := b.step (Graph.ne e) n k (by omega) (.inr (.inl r))
  have no : ¬Def (put B x y i) y :=
    noDef (i := i) (by rw [rightD b.cov (Graph.ne e) n,r,ite_eq_left rfl])
  unfold H at l
  rw [restore e] at l
  refine ⟨_,l,?_⟩
  intro v hv d
  have vx : v ≠ x := by rintro rfl; exact a hv (d.two l.cov)
  have vy : v ≠ y := by rintro rfl; exact no d
  exact f _ (mem_erase.mpr ⟨vy,mem_erase.mpr ⟨vx,hv⟩⟩) ((o v).mp ((away vx vy).mp d))

/-- If both colors would close paths between x and y, recolor the
first edge of the red path blue. Its far end is internal to that
red path and cannot be the far end of the blue path too. -/
theorem cubic_repair (h : Good G C) (e : x ≠ y) (n : y ∉ G.N x)
    (l : ∀ i, (C i).d x = 1) (r : ∀ i, (C i).d y = 1)
    (t : ∀ z ∈ G.N x, G.d z = 3) : ∃ D, Good (G.add x y) D := by
  by_cases a : ∀ i, Linked (C i) x y
  · obtain ⟨z,hz⟩ := card_eq_one.mp (l true)
    have k : z ∈ (C true).N x := by simp [hz]
    have xz := Graph.ne k
    have g := h.cov.sub true x k
    have yz : y ≠ z := by rintro rfl; exact n g
    obtain ⟨U,u,_,c,d⟩ := a true
    have red := d z (c u k) xz.symm yz.symm
    have blue : (C false).d z = 1 := by
      have := t z g; have q := h.cov.sum z true; simp at q; omega
    have b : ¬Linked (C false) x z := fun j => yz (unique_end (l false) (r false) blue (a false) j)
    have q := h.trim x z
    have o : trim C x z false = C false := by
      have ne : z ∉ (C false).N x := (h.cov x z).2 true k
      have ne' : x ∉ (C false).N z := fun t => ne ((C false).sym t)
      apply Graph.ext; intro u v; simp only [trim,delN,Edge]; grind
    have f := q.step xz (by simp [Edge]) (i := false) (by rw [o,l]) (by rw [o,blue])
      (.inr (.inr (by rw [o]; exact b)))
    rw [restore g] at f
    let B := put (trim C x z) x z false
    have eq : B true = (C true).del x z := rfl
    have zero : (B true).d x = 0 := by
      rw [eq]; have := delL k; rw [l] at this; omega
    have one : (B true).d y = 1 := by rw [eq,delO e.symm yz,r]
    exact ⟨_,f.step e n (show (B true).d x ≤ 1 by omega)
      (show (B true).d y ≤ 1 by omega) (.inl zero)⟩
  push Not at a
  obtain ⟨i,p⟩ := a
  exact ⟨_,h.step e n (l i).le (r i).le (.inr (.inr p))⟩

theorem subcubic (G : Graph α) (m : Max G 3) : SubGoal G := by
  apply maximize
  intro S s
  change Done G S
  have ih (x y) (e : y ∈ G.N x) : SubGoal (G.del x y) := by
    have lt : (G.del x y).mass < G.mass :=
      lighter (subDel G x y) (x := x) (by have := delL e; omega)
    exact subcubic _ ((subDel G x y).max m)
  by_cases u : ∃ y, G.d y = 1
  · obtain ⟨y,d⟩ := u
    obtain ⟨x,p⟩ := card_eq_one.mp d
    have e : y ∈ G.N x := G.sym (by simp [p])
    obtain ⟨C,h,f,_⟩ := ih _ _ e _ (held s x y)
    have x' := delL e; have y' := delR e; have q := m x
    obtain ⟨D,g,k,_⟩ := leaf h (Graph.ne e) (by omega) (by omega)
    rw [restore e] at g
    refine ⟨D,g,?_⟩
    intro z hz t
    have o := (k _ t).two h.cov
    have a := t.two g.cov
    have zx : z ≠ x := by rintro rfl; omega
    have zy : z ≠ y := by rintro rfl; omega
    exact f _ (mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,hz⟩⟩) (k _ t)
  push Not at u
  by_cases q : ∃ x y, y ∈ G.N x ∧ G.d y = 2 ∧ (x ∈ S → G.d x ≠ 2)
  · obtain ⟨x,y,e,d,f⟩ := q
    exact near_low e (m _) f d s (ih x y e)
  have same {y x} (d : G.d y = 2) (e : x ∈ G.N y) : x ∈ S ∧ G.d x = 2 := by
    by_contra t; exact q ⟨x,y,G.sym e,d,fun a b => t ⟨a,b⟩⟩
  have no2 (y) : G.d y ≠ 2 := by
    intro d
    let T := univ.filter fun z => G.d z = 2
    have a (z) : z ∈ T ↔ G.d z = 2 := by simp [T]
    apply s T ⟨y,(a y).mpr d⟩ (fun z hz x h => (a x).mpr (same ((a z).mp hz) h).2)
      (fun z hz => (a z).mp hz)
    intro z hz
    have l := (a z).mp hz
    obtain ⟨x,r⟩ := card_pos.mp (show 0 < G.d z by omega)
    exact (same (same l r).2 (G.sym r)).1
  have three (x y) (e : y ∈ G.N x) : G.d x = 3 := by
    have := m x; have := u x; have := no2 x; have := delL e; omega
  by_cases z : ∀ x, G.d x = 0
  · exact ⟨_,emptyGood z,fun x _ d => by have := d.two (emptyGood z).cov; rw [z] at this; omega⟩
  push Not at z
  obtain ⟨x,k⟩ := z
  obtain ⟨y,e⟩ := card_pos.mp (Nat.pos_of_ne_zero k)
  have dx := three x y e; have dy := three y x (G.sym e)
  have a : Reserve (G.del x y) univ := by
    intro U p c d _
    obtain ⟨v,hv⟩ := p
    have all (v) (hv : v ∈ U) : v = x ∨ v = y := by
      by_contra! h
      have := d v hv; rw [delO h.1 h.2] at this; exact no2 v this
    obtain ⟨a,b,ab,f⟩ := card_eq_two.mp (d v hv)
    have l : a ∈ (G.del x y).N v := by simp [f]
    have r : b ∈ (G.del x y).N v := by simp [f]
    have := all v hv; have := all a (c hv l); have := all b (c hv r)
    have := Graph.ne l; have := Graph.ne r; grind
  obtain ⟨C,h,f,_⟩ := ih _ _ e _ a
  have both (v) (d : (G.del x y).d v = 2) (i) : (C i).d v = 1 := by
    have := h.cov.sum v i
    have := free h.cov d.le (f v (mem_univ _)) i
    have := free h.cov d.le (f v (mem_univ _)) (!i)
    omega
  obtain ⟨D,g⟩ := cubic_repair h (Graph.ne e) (by simp [Edge])
    (both x (by have := delL e; omega)) (both y (by have := delR e; omega)) (by
      intro z hz
      have p := delN.mp hz
      have yz : z ≠ y := by intro t; exact p.2 (.inl ⟨rfl,t⟩)
      rw [delO (Graph.ne p.1).symm yz]; exact three z x (G.sym p.1))
  rw [restore e] at g
  exact ⟨D,g,fun x _ d => no2 x (d.two g.cov)⟩
termination_by G.mass

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

def Colorable (G : Graph α) := ∃ C, Good G C

theorem tipOne (c : Covers G C) (h : G.d u = 1) : ∃ i, Tip C u i := by
  have t := c.sum u true
  simp at t
  by_cases k : (C true).d u = 1
  · exact ⟨true,k,by simp; omega⟩
  exact ⟨false,by omega,by simp; omega⟩

theorem splitTwo (c : Good G C) (r : Ready G v u w) (a : G.d u ≤ 1) (b : G.d w ≤ 1)
    (d : G.d v = 2) (t : ¬Def C v) :
    ∃ B, Good (Arms G v u w) B ∧
      ∀ z, z ≠ v → z ≠ u → z ≠ w → (Def B z → Def C z) := by
  have simple {u w : α} (r : Ready G v u w) (a : G.d u ≤ 1) (b : G.d w ≤ 1)
      (z : G.d w = 0) :
      ∃ B, Good (Arms G v u w) B ∧ ∀ x, x ≠ v → x ≠ u → x ≠ w → (Def B x ↔ Def C x) := by
    obtain ⟨i,p,q⟩ := spare c.cov (show G.d u ≤ 3 by omega)
    have o : (C i).d u = 0 := by
      by_cases k : G.d u = 1
      · exact q k
      exact zero c.cov (by omega : G.d u = 0) _
    have f := c.step r.vu r.nu (free c.cov d.le t i) p (.inr (.inl o))
    have n : w ∉ (G.add v u).N v := by simp [Edge,r.nw,r.uw.symm,r.vu]
    have e : (put C v u i (!i)).d w = 0 := by rw [far r.vw.symm r.uw.symm,zero c.cov z]
    have h := f.step r.vw n (show (put C v u i (!i)).d v ≤ 1 by
      rw [leftD c.cov r.vu r.nu]; simpa using free c.cov d.le t (!i)) (by omega) (.inr (.inl e))
    exact ⟨_,h,fun _ l m n => (away l n).trans (away l m)⟩
  by_cases h : G.d w = 0
  · obtain ⟨B,hb,o⟩ := simple r a b h
    exact ⟨B,hb,fun _ l m n => (o _ l m n).mp⟩
  by_cases k : G.d u = 0
  · obtain ⟨B,hb,o⟩ := simple r.rev b a k
    rw [armSwap] at hb
    exact ⟨B,hb,fun _ l m n => (o _ l n m).mp⟩
  obtain ⟨i,l⟩ := tipOne c.cov (by omega : G.d u = 1)
  obtain ⟨j,m⟩ := tipOne c.cov (by omega : G.d w = 1)
  by_cases e : i = j
  · subst j
    obtain ⟨B,g,f,_⟩ := arms_same c r l m d.le t
    exact ⟨B,g,fun _ _ a b h => (f _ h a b).1⟩
  obtain ⟨B,g,f,_⟩ := arms_split c r l m d.le e
  exact ⟨B,g,fun _ _ a b h => (f _ h a b).1⟩

theorem markedTwo (c : Good G C) (r : Ready G v u w) (a : G.d u ≤ 1) (b : G.d w ≤ 1)
    (t : Def C v) {S : Finset α} (hv : v ∈ S) (s : Closed G S) (nw : w ∉ S) :
    ∃ B, Good (Arms G v u w) B ∧
      ∀ z, z ≠ v → z ≠ u → z ≠ w → (Def B z ↔ Def C z) := by
  obtain ⟨i,p,q⟩ := spare c.cov (show G.d w ≤ 3 by omega)
  obtain ⟨D,g,o,f,keep⟩ : ∃ D, Good G D ∧ (D i).d v = 0 ∧ (∀ z, Def D z ↔ Def C z) ∧ (D i).d w = (C i).d w := by
    obtain ⟨k,x,y⟩ := t
    rcases bool_alt i k with e|e
    · obtain ⟨B,h,l,m,r⟩ := flip c s
      exact ⟨B,h,by rw [e,l v hv,y],r,m w nw i⟩
    exact ⟨C,c,by rw [e,y],fun _ => Iff.rfl,rfl⟩
  have z : (D i).d w = 0 := by
    rw [keep]; by_cases k : G.d w = 1
    · exact q k
    exact zero c.cov (by omega : G.d w = 0) _
  have h := g.step r.vu r.nu (show (D i).d v ≤ 1 by omega)
    (((g.cov.sub i).le u).trans a) (.inl o)
  have no : w ∉ (G.add v u).N v := by simp [Edge,r.nw,r.uw.symm,r.vu]
  have z' : (put D v u i i).d w = 0 := by rw [far r.vw.symm r.uw.symm,z]
  have H := h.step r.vw no (show (put D v u i i).d v ≤ 1 by
    rw [leftD g.cov r.vu r.nu,o]; simp) (by omega) (.inr (.inl z'))
  exact ⟨_,H,fun _ l m n => (away l n).trans ((away l m).trans (f _))⟩

/-- In a three-arm move, first create a split center by one safe
attachment. Then the two-arm lift applies with no assumptions about
how the remaining two tips are connected. -/
theorem three (c : Good G C) (r : Ready G v u w) (e : v ≠ x) (xu : x ≠ u)
    (xw : x ≠ w) (n : x ∉ G.N v) (a : G.d u = 1) (b : G.d w = 1)
    (d : G.d x = 1) (p : G.d v = 1) :
    Colorable (Arms (G.add v x) v u w) := by
  obtain ⟨i,l,q⟩ := tipOne c.cov p
  have h := c.step e n (show (C (!i)).d v ≤ 1 by omega)
    (((c.cov.sub (!i)).le x).trans d.le) (.inl q)
  have o : Ready (G.add v x) v u w :=
    ⟨r.vu,r.vw,r.uw,by simp [Edge,r.nu,r.vu.symm,xu.symm],by simp [Edge,r.nw,r.vw.symm,xw.symm]⟩
  obtain ⟨D,g,_⟩ := splitTwo h o (by rw [addO r.vu.symm xu.symm,a])
    (by rw [addO r.vw.symm xw.symm,b]) (by rw [addL e n,p])
    (noDef (i := !i) (by rw [leftD c.cov e n,q,ite_eq_left rfl]))
  exact ⟨D,g⟩

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

def lows (G : Graph α) (v : α) := (G.N v).filter fun u => G.d u = 2
def highs (G : Graph α) := univ.filter fun v => G.d v = 4

structure Local (G : Graph α) : Prop where
  bound : Max G 4
  neighbors : ∀ {u v}, G.d u = 2 → v ∈ G.N u → G.d v = 4
  arms : ∀ v, G.d v = 4 → 1 ≤ (lows G v).card ∧ (lows G v).card ≤ 2
  ends : ∀ {v x u}, G.d v = 4 → G.d x = 4 → lows G v = {u} → lows G x = {u} → v = x

def part (G : Graph α) (S : Finset α) :=
  G.restrict (fun x y => (x ∉ S ∨ G.d y ≠ 2) ∧ (y ∉ S ∨ G.d x ≠ 2))
    (fun _ _ h => h.symm)

variable {S : Finset α}
@[simp] theorem high : x ∈ highs G ↔ G.d x = 4 := by simp [highs]
@[simp] theorem low : y ∈ lows G x ↔ y ∈ G.N x ∧ G.d y = 2 := mem_filter
@[simp] theorem partN : y ∈ (part G S).N x ↔ y ∈ G.N x ∧
    (x ∉ S ∨ G.d y ≠ 2) ∧ (y ∉ S ∨ G.d x ≠ 2) := mem_filter
theorem partD (s : S ⊆ highs G) (a : v ∈ S) :
    (part G S).d v + (lows G v).card = 4 := by
  have t := high.mp (s a)
  have e : (part G S).N v = (G.N v).filter fun z => ¬G.d z = 2 := by
    ext z; simp [a,t]
  unfold Graph.d lows
  rw [e,Nat.add_comm,card_filter_add_card_filter_not]; exact t
theorem partLow (a : v ∈ S) (e : u ∈ lows G v) :
    (part G S).d u ≤ 1 ∧ u ∉ (part G S).N v := by
  obtain ⟨i,j⟩ := low.mp e
  have s : (part G S).N u ⊆ (G.N u).erase v := by
    intro x h
    obtain ⟨t,_,p⟩ := partN.mp h
    exact mem_erase.mpr ⟨by grind,t⟩
  have := card_erase_add_one (G.sym i)
  unfold Graph.d at *
  exact ⟨(card_le_card s).trans (by omega),by simp [a,Graph.d,j]⟩
theorem partAway (_s : S ⊆ highs G) (xv : x ≠ v) (dx : G.d x = 4) :
    (part G (S.erase v)).N x = (part G S).N x := by
  ext; simp [xv,dx]
theorem partErase (_a : v ∈ S) (dx : G.d v = 4) (x y) :
    y ∈ (part G (S.erase v)).N x ↔ y ∈ (part G S).N x ∨
      x = v ∧ y ∈ lows G v ∨ y = v ∧ x ∈ lows G v := by
  have t : y ∈ G.N x ↔ x ∈ G.N y := ⟨fun h => G.sym h,fun h => G.sym h⟩
  simp only [partN,mem_erase,low]; grind

def Still (G : Graph α) (S : Finset α) (C : Paint α) :=
  ∀ x ∈ S, Def C x → ∃ U : Finset α, x ∈ U ∧ Closed (part G S) U ∧
    ∀ z ∈ U, z ∈ S ∧ (part G S).d z = 2 ∧ (Def C z → z = x)

theorem partNext (s : S ⊆ highs G) (p : Still G S C)
    (keep : ∀ x ∈ S, x ≠ v → Def D x → Def C x)
    (order : (part G S).d v ≠ 2 ∨ Def C v ∨ ∀ z ∈ S, ¬Def C z) :
    Still G (S.erase v) D := by
  intro x hx dx
  obtain ⟨xv,t⟩ := mem_erase.mp hx
  have e := keep x t xv dx
  obtain ⟨U,u,c,d⟩ := p _ t e
  have n (z) (hz : z ∈ U) : z ≠ v := by
    rintro rfl
    obtain ⟨y,h,f⟩ := d z hz
    rcases order with k|k|k
    · exact k h
    · exact xv (f k).symm
    exact k x t e
  have eq (z) (hz : z ∈ U) := partAway s (n z hz) (high.mp (s (d z hz).1))
  refine ⟨U,u,?_,?_⟩
  · intro z hz; rw [eq z hz]; exact c hz
  intro z hz
  obtain ⟨y,h,f⟩ := d z hz
  exact ⟨mem_erase.mpr ⟨n z hz,y⟩,by unfold Graph.d; rw [eq z hz]; exact h,
    fun k => f (keep z y (n z hz) k)⟩

theorem overlay (L : Local G) (S : Finset α) (s : S ⊆ highs G)
    {C : Paint α} (k : ∀ x ∈ S, (lows G x).card = 1 → ∀ y, G.d y = 4 → (lows G y).card = 2 → y ∈ S)
    (c : Good (part G S) C) (p : Still G S C) : Colorable G := by
  by_cases z : S.Nonempty
  · have pick : ∃ v ∈ S, ((lows G v).card = 1 ∨
        (∀ x ∈ S, (lows G x).card ≠ 1) ∧ (Def C v ∨ ∀ x ∈ S, ¬Def C x)) := by
      by_cases h : ∃ v ∈ S, (lows G v).card = 1
      · obtain ⟨v,e,q⟩ := h; exact ⟨v,e,.inl q⟩
      push Not at h
      by_cases d : ∃ v ∈ S, Def C v
      · obtain ⟨v,e,q⟩ := d; exact ⟨v,e,.inr ⟨h,.inl q⟩⟩
      push Not at d
      obtain ⟨v,e⟩ := z
      exact ⟨v,e,.inr ⟨h,.inr d⟩⟩
    obtain ⟨v,hv,o⟩ := pick
    have d := high.mp (s hv)
    have m := L.arms v d
    have r := partD s hv
    have K : ∀ x ∈ S.erase v, (lows G x).card = 1 →
        ∀ y, G.d y = 4 → (lows G y).card = 2 → y ∈ S.erase v := by
      intro x hx a y dy b
      have xt := (mem_erase.mp hx).2
      have e : y ≠ v := by
        intro q; subst y
        rcases o with l|⟨l,_⟩
        · omega
        exact l _ xt a
      exact mem_erase.mpr ⟨e,k _ xt a y dy b⟩
    have lt := card_erase_lt_of_mem hv
    have step : ∃ D, Good (part G (S.erase v)) D ∧
        ∀ x ∈ S, x ≠ v → Def D x → Def C x := by
      rcases o with one|⟨t,first⟩
      · obtain ⟨u,q⟩ := card_eq_one.mp one
        have a := low.mp (show u ∈ lows G v by simp [q])
        have e := Graph.ne a.1
        have i : (part G S).d u = 0 := by
          apply card_eq_zero.mpr; rw [eq_empty_iff_forall_notMem]
          intro x hx
          obtain ⟨y,_,b⟩ := partN.mp hx
          have dx := L.neighbors a.2 y
          have n : x ∉ S := b.resolve_right (not_not.mpr a.2)
          have t := L.arms x dx
          have tx : (lows G x).card = 1 := by have := mt (k v hv one x dx) n; omega
          obtain ⟨w,r⟩ := card_eq_one.mp tx
          have uw : u = w := by
            have := low.mpr ⟨G.sym y,a.2⟩; simpa [r] using this
          subst w
          exact n (L.ends d dx q r ▸ hv)
        obtain ⟨B,h,f,_⟩ := leaf c e (by omega) i
        have eq : (part G S).add v u = part G (S.erase v) := by
          apply Graph.ext; intro x y; rw [addN,partErase hv d,q]; simp [Edge,e]; grind
        rw [eq] at h
        exact ⟨B,h,fun x _ _ => f x⟩
      have l := t v hv
      have two : (lows G v).card = 2 := by omega
      obtain ⟨u,w,uw,q⟩ := card_eq_two.mp two
      have a : u ∈ lows G v := by simp [q]
      have b : w ∈ lows G v := by simp [q]
      have e := low.mp a; have f := low.mp b
      have vu := Graph.ne e.1; have vw := Graph.ne f.1
      have A := partLow hv a; have B := partLow hv b
      have R : Ready (part G S) v u w := ⟨vu,vw,uw,A.2,B.2⟩
      have eq : Arms (part G S) v u w = part G (S.erase v) := by
        apply Graph.ext; intro x y; rw [Arms,addN,addN,partErase hv d,q]
        simp only [mem_insert,mem_singleton,Edge]; grind
      have get : ∃ D, Good (Arms (part G S) v u w) D ∧
          ∀ z, z ≠ v → z ≠ u → z ≠ w → Def D z → Def C z := by
        rcases first with y|y
        · obtain ⟨U,h,c',p'⟩ := p _ hv y
          have nw : w ∉ U := by
            intro i; have := high.mp (s (p' _ i).1); have := f.2; omega
          obtain ⟨D,g,o⟩ := markedTwo c R A.1 B.1 y h c' nw
          exact ⟨D,g,fun z i j k => (o z i j k).mp⟩
        exact splitTwo c R A.1 B.1 (by omega) (y v hv)
      obtain ⟨D,g,o⟩ := get
      rw [eq] at g
      refine ⟨D,g,?_⟩
      intro x hx xv
      have := high.mp (s hx); have := e.2; have := f.2
      exact o x xv (by grind) (by grind)
    obtain ⟨D,g,q⟩ := step
    have pp := partNext s p q (v := v) (by
      rcases o with i|i
      · exact .inl (by omega)
      exact .inr i.2)
    exact overlay L (S.erase v) (Subset.trans (erase_subset _ _) s) K g pp
  have a : S = ∅ := not_nonempty_iff_eq_empty.mp z
  have eq : part G S = G := by apply Graph.ext; intro x y; simp [a]
  rw [eq] at c
  exact ⟨C,c⟩
termination_by S.card

theorem local_condition (L : Local G) : Colorable G := by
  let S := highs G
  let J := part G S
  have eq (z) (e : z ∉ S) : J.d z = 0 ∨ J.d z = G.d z ∧ G.d z ≠ 2 := by
    by_cases h : G.d z = 2
    · left; apply card_eq_zero.mpr; rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨k,_,t⟩ := partN.mp hx
      exact (t.resolve_right (not_not.mpr h)) (high.mpr (L.neighbors h k))
    have p : J.N z = G.N z := by ext; simp [J,e,h]
    exact .inr ⟨congrArg Finset.card p,h⟩
  have m : Max J 3 := by
    intro z; by_cases e : z ∈ S
    · have h : J.d z + (lows G z).card = 4 := partD (Subset.refl _) e
      have := L.arms _ (high.mp e); omega
    have t : G.d z ≠ 4 := fun p => e (high.mpr p)
    have := eq z e; have := L.bound z; omega
  obtain ⟨C,c,_,p⟩ := subcubic J m ∅ (by
    intro T h _ _ s; obtain ⟨z,e⟩ := h; exact notMem_empty _ (s e))
  apply overlay L S (Subset.refl _) (by intro x hx r y dy _; exact high.mpr dy) c
  intro x _ d
  obtain ⟨U,u,f,r⟩ := p _ d
  refine ⟨U,u,f,?_⟩
  intro z hz
  have y := r _ hz
  exact ⟨by by_contra e; have := eq z e; omega,y⟩

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

def Minimal (G : Graph α) :=
  ¬Colorable G ∧ ∀ H, Sub H G → H.mass < G.mass → Colorable H

theorem Minimal.noLeaf (m : Minimal G) (M : Max G 4) (v) : G.d v ≠ 1 := by
  intro d
  obtain ⟨x,hx⟩ := card_eq_one.mp d
  have e : v ∈ G.N x := G.sym (by simp [hx])
  have q := hide1 e
  obtain ⟨C,c⟩ := m.2 _ (subHide G {v}) (lighter (subHide G _) (x := x) (by omega))
  obtain ⟨D,s,_⟩ := leaf c (Graph.ne e) (by have := M x; omega) (isolate _ (by simp) _)
  rw [restore1 e d] at s
  exact m.1 ⟨D,s⟩

theorem Minimal.neighbors (m : Minimal G) (M : Max G 4) (d : G.d u = 2)
    (e : v ∈ G.N u) : G.d v = 4 := by
  by_cases t : G.d v = 3
  · obtain ⟨x,l⟩ := light (G.sym e) d
    obtain ⟨C,g⟩ := m.2 _ (subHide G {u}) (small (u := u) (by simp) d)
    obtain ⟨D,s,_⟩ := pivot3 g (Graph.ne l.2.1).symm (Graph.ne l.1) l.2.2.1
      (by have := hide1 (G.sym l.2.1); have := M x; omega) (isolate _ (by simp) _)
      (by have := hide1 l.1; omega)
    rw [l.restore] at s
    exact (m.1 ⟨D,s⟩).elim
  have a := delL e; have b := delR e
  have dv := M v; have := m.noLeaf M v
  by_contra q
  obtain ⟨C,c⟩ := m.2 _ (subDel G u v) (lighter (subDel G _ _) (x := u) (by omega))
  obtain ⟨i,p,z⟩ := spare c.cov (x := u) (by omega)
  have f := c.step (Graph.ne e) (by simp [Edge]) p
    (((c.cov.sub i).le v).trans (by omega)) (.inl (z (by omega)))
  rw [restore e] at f
  exact m.1 ⟨_,f⟩

theorem Minimal.few (m : Minimal G) (d : G.d v = 4) : (lows G v).card ≤ 2 := by
  by_contra! h
  obtain ⟨S,s,ce⟩ := exists_subset_card_eq (show 3 ≤ (lows G v).card from h)
  obtain ⟨u,w,x,uw,ux,wx,rfl⟩ := card_eq_three.mp ce
  obtain ⟨a,du⟩ := low.mp (s (show u ∈ ({u,w,x} : Finset α) by simp))
  obtain ⟨b,dw⟩ := low.mp (s (show w ∈ ({u,w,x} : Finset α) by simp))
  obtain ⟨e,dx⟩ := low.mp (s (show x ∈ ({u,w,x} : Finset α) by simp))
  have vu := Graph.ne a; have vw := Graph.ne b; have vx := Graph.ne e
  have A : u ∈ (G.del v w).N v := by simp [a,Edge,uw,vw]
  have E : x ∈ ((G.del v w).del v u).N v := by simp [e,Edge,wx.symm,ux.symm,vw,vu]
  let H := ((G.del v w).del v u).del v x
  have sub : Sub H G := fun z => Subset.trans (subDel _ v x z)
    (Subset.trans (subDel _ v u z) (subDel _ v w z))
  have dv : H.d v = 1 := by
    have := delL b; have := delL A; have := delL E; unfold H; omega
  obtain ⟨C,g⟩ := m.2 H sub (lighter sub (x := v) (by omega))
  have u' : H.d u = 1 := by
    rw [show H = ((G.del v w).del v u).del v x from rfl,delO vu.symm ux]
    have := delR A; rw [delO vu.symm uw] at this; omega
  have w' : H.d w = 1 := by
    unfold H; rw [delO vw.symm wx,delO vw.symm uw.symm]; have := delR b; omega
  have x' : H.d x = 1 := by
    have := delR E; rw [delO vx.symm ux.symm,delO vx.symm wx.symm] at this
    unfold H; omega
  have r : Ready H v u w :=
    ⟨vu,vw,uw,by simp [H,Edge],by simp [H,Edge]⟩
  have f := three g r vx ux.symm wx.symm (by simp [H,Edge]) u' w' x' dv
  unfold H Arms at f
  rw [restore E,restore A,restore b] at f
  exact m.1 f

/-- Either there are no low neighbors at some four, or there is a
common sole low neighbor of two fours. -/
theorem obstruction (m : Minimal G) (M : Max G 4) :
    (∃ x, G.d x = 4 ∧ lows G x = ∅) ∨
    ∃ v x u, G.d v = 4 ∧ G.d x = 4 ∧ lows G v = {u} ∧ lows G x = {u} ∧ v ≠ x := by
  by_contra! t
  apply m.1; apply local_condition
  refine ⟨M,fun d e => m.neighbors M d e,?_,?_⟩
  · intro v d
    exact ⟨card_pos.mpr (t.1 v d),m.few d⟩
  intro v x u a b c e
  exact t.2 v x u a b c e

theorem lowCount (G : Graph α) :
    (∑ x, (lows G x).card) = ∑ x, if G.d x = 2 then G.d x else 0 := by
  have a (x) : (lows G x).card =
      ∑ y, if y ∈ G.N x ∧ G.d y = 2 then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]; congr 1; ext; simp
  simp_rw [a]; rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_boole,Nat.cast_id]
  by_cases t : G.d y = 2
  · rw [ite_eq_left t]; unfold Graph.d; congr 1; ext x
    have : y ∈ G.N x ↔ x ∈ G.N y := ⟨fun h => G.sym h,fun h => G.sym h⟩
    simp [this,show (G.N y).card = 2 from t]
  simp [t]

/-- Every subgraph has average degree at most three. Isolated
vertices are omitted in the denominator (one may always drop them).
The empty sum for an edgeless subgraph causes no exception. -/
def MadThree (G : Graph α) :=
  ∀ H, Sub H G → H.mass ≤ ∑ v, if H.d v = 0 then 0 else 3

theorem density (m : Minimal G) (M : Max G 4) :
    (∑ v, if G.d v = 0 then 0 else 3) < G.mass := by
  let L := fun v => 2 * (if G.d v = 0 then 0 else 3) + (lows G v).card
  let R := fun v => 2 * G.d v + (if G.d v = 2 then G.d v else 0)
  have le (v) : L v ≤ R v := by
    have z := m.noLeaf M v; have := M v
    unfold L R
    by_cases q : G.d v = 4
    · have := m.few q; simp [q]; omega
    have e : lows G v = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro u h
      obtain ⟨t,d⟩ := low.mp h
      exact q (m.neighbors M d (G.sym t))
    rw [e,card_empty]; split_ifs <;> omega
  have t : ∃ v ∈ (univ : Finset α), L v < R v := by
    rcases obstruction m M with ⟨x,d,h⟩|⟨x,y,u,d,_,h,_⟩
    · exact ⟨x,mem_univ _,by simp [L,R,d,h]⟩
    exact ⟨x,mem_univ _,by simp [L,R,d,h]⟩
  have q := sum_lt_sum (fun v _ => le v) t
  unfold L R at q
  rw [sum_add_distrib,sum_add_distrib,lowCount,← mul_sum,← mul_sum] at q
  unfold Graph.mass; omega

/-- The non-strict mad endpoint; no degeneracy or connectivity assumption. -/
theorem mad_three (G : Graph α) (M : Max G 4) (p : MadThree G) : Colorable G := by
  by_contra h
  apply not_lt_of_ge (p G (fun _ => Subset.refl _))
  apply density _ M
  refine ⟨h,?_⟩
  intro H s lt
  exact mad_three H (s.max M) (fun K r => p K (fun x => Subset.trans (r x) (s x)))
termination_by G.mass
end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

/-- The density-independent local criterion, stated on the input
graph (including its degree-one neighbors). -/
def lowSet (G : Graph α) (v : α) := (G.N v).filter fun u => G.d u ≤ 2
def Criterion (G : Graph α) :=
  (∀ v, G.d v = 4 → (lowSet G v).Nonempty) ∧
  ∀ v w u, G.d v = 4 → G.d w = 4 → G.d u = 2 →
    lowSet G v = {u} → lowSet G w = {u} → v = w
theorem Criterion.sub (c : Criterion G) (M : Max G 4) (s : Sub H G) : Criterion H := by
  have up {v} (h : H.d v = 4) : G.d v = 4 := le_antisymm (M v) (h ▸ s.le v)
  have f {v} (h : H.d v = 4) : lowSet G v ⊆ lowSet H v := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨by rw [s.eq (h.trans (up h).symm)]; exact a,(s.le x).trans b⟩
  have t {v u} (h : H.d v = 4) (e : lowSet H v = {u}) : lowSet G v = {u} := by
    have d := f h
    rw [e] at d
    exact eq_of_subset_of_card_le d (by rw [card_singleton]; exact card_pos.mpr (c.1 v (up h)))
  refine ⟨fun _ h => (c.1 _ (up h)).mono (f h),?_⟩
  intro v w u a b d e g
  have z : u ∈ lowSet G v := by simp [t a e]
  exact c.2 v w u (up a) (up b) (le_antisymm (mem_filter.mp z).2 (d ▸ s.le u)) (t a e) (t b g)

theorem local_input (G : Graph α) (M : Max G 4) (c : Criterion G) : Colorable G := by
  by_contra n
  have m : Minimal G := by
    refine ⟨n,?_⟩
    intro H s lt
    exact local_input H (s.max M) (c.sub M s)
  have f (v) : lowSet G v = lows G v := by
    ext x; simp [lowSet]
    intro e
    have := m.noLeaf M x; have := delR e; omega
  rcases obstruction m M with ⟨v,h,e⟩|⟨v,w,u,a,b,e,g,t⟩
  · have := c.1 _ h; simp [f,e] at this
  have d := (low.mp (show u ∈ lows G v by simp [e])).2
  exact t (c.2 v w u a b d (by rw [f,e]) (by rw [f,g]))
termination_by G.mass

end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

/-! Sharpness at unbounded deficit, including arbitrarily many twin
caps at fixed deficit. Count defects in a whole leaf piece rather than
assuming that cap extensions are reversible with the same cost. -/
open scoped Classical in
noncomputable def fee (C : Paint α) (z : α) : ℕ := if Def C z then 1 else 0
noncomputable def fees (C : Paint α) := ∑ z, fee C z

theorem fee_zero (g : Good G C) (h : G.d z ≠ 2) : fee C z = 0 := by
  simp [fee,show ¬ Def C z from fun d => h (d.two g.cov)]

theorem fee_two (g : Good G C) (h : G.d z = 2) :
    fee C z = if (C true).d z = 1 then 0 else 1 := by
  by_cases k : (C true).d z = 1
  · simp [fee,k,noDef k]
  have d : Def C z := by
    have := g.cov.sum z true
    simp only [Bool.not_true] at this
    simp only [Def,Bool.exists_bool,Bool.not_false,Bool.not_true]
    omega
  simp [fee,d,k]

theorem saturated (g : Good G C) (h : G.d z = 4) (i) : (C i).d z = 2 := by
  have := g.cov.sum z i
  have := g.cap i z
  have := g.cap (!i) z
  omega

theorem split_some (g : Good G C) (h : G.d v = 2) : ∃ x, (C true).d x = 1 ∨ (C false).d x = 1 := by
  have p (i) (d : (C i).d v ≠ 0) : ∃ x, (C i).d x = 1 := by
    let S := univ.filter fun x => (C i).d x ≠ 0
    have m (x) : x ∈ S ↔ (C i).d x ≠ 0 := by simp [S]
    obtain ⟨x,hx,l⟩ := (peel_iff (g.cap i)).mp (g.ac i) S ⟨v,(m v).mpr d⟩
    have s : (C i).N x ⊆ S := by
      intro y e
      exact (m y).mpr fun q => absent q _ ((C i).sym e)
    rw [inter_eq_left.mpr s] at l
    have : (C i).d x ≤ 1 := l
    exact ⟨x,le_antisymm this (Nat.pos_of_ne_zero ((m x).mp hx))⟩
  have := g.cov.sum v true
  simp at this
  by_cases a : (C true).d v = 0
  · obtain ⟨x,e⟩ := p false (by omega)
    exact ⟨x,.inr e⟩
  obtain ⟨x,e⟩ := p true a
  exact ⟨x,.inl e⟩

structure Triad (G : Graph α) (v u w : α) : Prop where
  vu : v ≠ u
  vw : v ≠ w
  uw : u ≠ w
  dv : G.d v = 2
  du : G.d u = 2
  dw : G.d w = 2
  rest : ∀ z, z ≠ v → z ≠ u → z ≠ w → G.d z = 0 ∨ G.d z = 4

/-- On a piece with just three degree-two vertices and all other
degrees zero or four, the red degree sum forces an even number of
splits. At least one split is necessary since a nonempty forest has
a leaf. -/
theorem Triad.one (t : Triad G v u w) (g : Good G C) :
    fee C v + fee C u + fee C w = 1 := by
  let r := (C true).d
  let f := fun z => if G.d z = 4 then 1 else (0 : ℕ)
  have rest (z) (a : z ≠ v) (b : z ≠ u) (c : z ≠ w) (i) :
      (C i).d z = f z + f z := by
    rcases t.rest z a b c with h|h
    · simp [f,h,zero g.cov h]
    simp [f,h,saturated g h]
  have q : r v = 1 ∨ r u = 1 ∨ r w = 1 := by
    obtain ⟨z,e⟩ := split_some g t.dv
    have a (h : G.d z = 2) : r z = 1 := by
      have := g.cov.sum z true
      simp only [Bool.not_true] at this
      unfold r; omega
    by_cases b : z = v
    · subst z; exact .inl (a t.dv)
    by_cases c : z = u
    · subst z; exact .inr (.inl (a t.du))
    by_cases d : z = w
    · subst z; exact .inr (.inr (a t.dw))
    have := rest z b c d true
    have := rest z b c d false
    omega
  have e (z) : (C true).d z = f z + f z + (if v = z then r v else 0) +
      (if u = z then r u else 0) + (if w = z then r w else 0) := by
    by_cases b : z = v
    · subst z; simp [f,t.dv,t.vu.symm,t.vw.symm,r]
    by_cases c : z = u
    · subst z; simp [f,t.du,t.vu,t.uw.symm,r]
    by_cases d : z = w
    · subst z; simp [f,t.dw,t.vw,t.uw,r]
    simp [rest z b c d true,Ne.symm b,Ne.symm c,Ne.symm d]
  obtain ⟨k,hk⟩ := handshake (C true) univ (fun _ _ => subset_univ _)
  simp only [e,sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at hk
  rw [fee_two g t.dv,fee_two g t.du,fee_two g t.dw]
  change (if r v = 1 then 0 else 1) + (if r u = 1 then 0 else 1) +
    (if r w = 1 then 0 else 1) = 1
  have m : ∀ x, r x ≤ 2 := g.cap true
  have := m v; have := m u; have := m w
  split_ifs <;> omega

theorem Triad.total (t : Triad G v u w) (g : Good G C) : fees C = 1 := by
  have e (z) : fee C z = (if v = z then fee C v else 0) +
      (if u = z then fee C u else 0) + (if w = z then fee C w else 0) := by
    by_cases b : z = v
    · subst z; simp [t.vu.symm,t.vw.symm]
    by_cases c : z = u
    · subst z; simp [t.vu,t.uw.symm]
    by_cases d : z = w
    · subst z; simp [t.vw,t.uw]
    have := t.rest z b c d
    simp [fee_zero g (by omega : G.d z ≠ 2),Ne.symm b,Ne.symm c,Ne.symm d]
  unfold fees
  conv_lhs => arg 2; ext z; rw [e z]
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,t.one g]
end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

/-- Restrict each forest of an arbitrary coloring to a subgraph. -/
def traceOn (C : Paint α) (G : Graph α) : Paint α := fun i =>
  (C i).restrict (fun x y => y ∈ G.N x) (fun _ _ h => G.sym h)
theorem traceN : y ∈ (traceOn C G i).N x ↔ y ∈ (C i).N x ∧ y ∈ G.N x := mem_filter
theorem Good.cut (g : Good H C) (s : Sub G H) : Good G (traceOn C G) := by
  have t (i) : Sub (traceOn C G i) (C i) := fun _ _ h => (traceN.mp h).1
  have m (i) := (t i).max (g.cap i)
  refine ⟨?_,m,fun i => (peel_iff (m i)).mpr ((t i).deg ((peel_iff (g.cap i)).mp (g.ac i)))⟩
  intro x y
  refine ⟨⟨?_,fun ⟨_,h⟩ => (traceN.mp h).2⟩,fun i a b =>
    (g.cov x y).2 i (traceN.mp a).1 (traceN.mp b).1⟩
  intro e
  obtain ⟨i,h⟩ := (g.cov x y).1.mp (s x e)
  exact ⟨i,traceN.mpr ⟨h,e⟩⟩

theorem sub_minus (H G : Graph α) : Sub (minus H G) H := fun _ _ h => (mn.mp h).1
theorem minus_sum (s : Sub G H) (x) : H.d x = G.d x + (minus H G).d x := by
  have e : (minus H G).N x = H.N x \ G.N x := by ext; simp [mn]
  unfold Graph.d
  rw [e,card_sdiff_of_subset (s x),Nat.add_sub_of_le (card_le_card (s x))]

theorem trace_sum (g : Good H D) (G : Graph α) (x i) :
    (D i).d x = (traceOn D G i).d x + (traceOn D (minus H G) i).d x := by
  have s : Sub (traceOn D G i) (D i) := fun _ _ h => (traceN.mp h).1
  rw [minus_sum s]
  congr 1
  apply congrArg (fun A : Graph α => A.d x)
  apply Graph.ext
  intro y z
  have t : z ∈ (D i).N y → z ∈ H.N y := fun e => g.cov.sub i y e
  simp only [mn,traceN]; grind

/-- A triangle at v followed by any number of twin caps. At the end,
u,w are the two newest tips. We only need the degree data. -/
structure Twig (G H : Graph α) (v u w : α) : Prop where
  vu : v ≠ u
  vw : v ≠ w
  uw : u ≠ w
  sub : Sub G H
  dv : H.d v = G.d v + 2
  ou : G.d u = 0
  ow : G.d w = 0
  du : H.d u = 2
  dw : H.d w = 2
  rest : ∀ z, z ≠ v → z ≠ u → z ≠ w → H.d z = G.d z ∨ G.d z = 0 ∧ H.d z = 4

theorem Twig.triad (t : Twig G H v u w) : Triad (minus H G) v u w := by
  refine ⟨t.vu,t.vw,t.uw,?_,?_,?_,?_⟩
  · have := minus_sum t.sub v; have := t.dv; omega
  · have := minus_sum t.sub u; have := t.du; have := t.ou; omega
  · have := minus_sum t.sub w; have := t.dw; have := t.ow; omega
  intro z a b c
  have := t.rest z a b c; have := minus_sum t.sub z
  omega

/-- The defect indicator at the old anchor v plus the two new
indicators at u,w totals one. Thus the global change is 1 − 2δ(v). -/
theorem Twig.account (t : Twig G H v u w) (h : G.d v = 2) (g : Good H D) :
    ∃ C, Good G C ∧ fee C v + fee D u + fee D w = 1 ∧
      fees D + 2 * fee C v = fees C + 1 ∧
      ∀ z, G.d z = 2 → z ≠ v → fee D z = fee C z := by
  let C := traceOn D G
  let B := traceOn D (minus H G)
  have c : Good G C := g.cut t.sub
  have p : Good (minus H G) B := g.cut (sub_minus H G)
  have sum (x) : (D true).d x = (C true).d x + (B true).d x := trace_sum g G _ _
  have f : H.d v = 4 := by rw [t.dv,h]
  have e : fee B v = fee C v := by
    rw [fee_two p t.triad.dv,fee_two c h]
    have := saturated g f true
    have := sum v
    split_ifs <;> omega
  have tip (x) (i : G.d x = 0) (j : H.d x = 2) (k : (minus H G).d x = 2) :
      fee B x = fee D x := by
    rw [fee_two p k,fee_two g j,sum x,zero c.cov i,zero_add]
  have total := t.triad.one p
  rw [e,tip u t.ou t.du t.triad.du,tip w t.ow t.dw t.triad.dw] at total
  have away (x) (a : x ≠ v) (b : x ≠ u) (d : x ≠ w) : fee D x = fee C x := by
    rcases t.rest x a b d with l|⟨r,s⟩
    · have eq := t.sub.eq l.symm
      have m (i) : (C i).N x = (D i).N x := by
        ext y
        change y ∈ (traceOn D G i).N x ↔ _
        rw [traceN,eq]
        exact and_iff_left_of_imp (fun z => g.cov.sub i x z)
      have := sync (D := C) (C := D) (z := x) (fun i => congrArg Finset.card (m i))
      classical
      unfold fee; exact if_congr this.symm rfl rfl
    rw [fee_zero c (by omega : G.d x ≠ 2),fee_zero g (by omega : H.d x ≠ 2)]
  refine ⟨C,c,total,?_,?_⟩
  · have eq (z) : fee D z + (if v = z then fee C v else 0) =
        fee C z + (if u = z then fee D u else 0) + (if w = z then fee D w else 0) := by
      by_cases a : z = v
      · subst z; simp [t.vu.symm,t.vw.symm,fee_zero g (by omega : H.d v ≠ 2)]
      by_cases b : z = u
      · subst z; simp [t.vu,t.uw.symm,fee_zero c (by rw [t.ou]; decide : G.d u ≠ 2)]
      by_cases d : z = w
      · subst z; simp [t.vw,t.uw,fee_zero c (by rw [t.ow]; decide : G.d w ≠ 2)]
      simp [away z a b d,Ne.symm a,Ne.symm b,Ne.symm d]
    have q := sum_congr (rfl : (univ : Finset α) = univ) (fun z _ => eq z)
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at q
    unfold fees; omega
  intro z d a
  exact away z a (by rintro rfl; have := t.ou; omega) (by rintro rfl; have := t.ow; omega)
end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

variable {S T : Finset α} {m n : ℕ}

theorem mass_add (e : x ≠ y) (a : y ∉ G.N x) : (G.add x y).mass = G.mass + 2 := by
  have eq (z) : (G.add x y).d z = G.d z + (if x = z then 1 else 0) +
      (if y = z then 1 else 0) := by
    by_cases h : z = x
    · subst z; simp [addL e a,e.symm]
    by_cases k : z = y
    · subst z; simp [addR e a,e]
    simp [addO h k,Ne.symm h,Ne.symm k]
  unfold Graph.mass
  simp only [eq,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

theorem Ready.last (r : Ready G v u w) : w ∉ (G.add v u).N v := by
  simp [Edge,r.nw,r.uw.symm,r.vu]
theorem Ready.mass (r : Ready G v u w) : (Arms G v u w).mass = G.mass + 4 := by
  rw [Arms,mass_add r.vw r.last,mass_add r.vu r.nu]
theorem Ready.head (r : Ready G v u w) : (Arms G v u w).d v = G.d v + 2 := by
  rw [Arms,addL r.vw r.last,addL r.vu r.nu]
theorem Ready.firstD (r : Ready G v u w) : (Arms G v u w).d u = G.d u + 1 := by
  rw [Arms,addO r.vu.symm r.uw,addR r.vu r.nu]
theorem Ready.secondD (r : Ready G v u w) : (Arms G v u w).d w = G.d w + 1 := by
  rw [Arms,addR r.vw r.last,addO r.vw.symm r.uw.symm]
theorem arms_away (xv : x ≠ v) (xu : x ≠ u) (xw : x ≠ w) :
    (Arms G v u w).d x = G.d x := by rw [Arms,addO xv xw,addO xv xu]
theorem subArms (G : Graph α) (v u w) : Sub G (Arms G v u w) :=
  fun _ => Subset.trans (subAdd _ v u _) (subAdd _ v w _)
theorem arms_back (xu : x ≠ u) (xw : x ≠ w) (yu : y ≠ u) (yw : y ≠ w)
    (e : y ∈ (Arms G v u w).N x) : y ∈ G.N x := by
  simp only [Arms,addN,Edge] at e; grind

/-- Connectivity by the cut criterion, with S the vertices currently
in use. The other vertices are isolated slots. -/
def Joined (G : Graph α) (S : Finset α) :=
  ∀ T, Closed G T → ∀ x ∈ S, x ∈ T → S ⊆ T

structure Stage (G : Graph α) (S : Finset α) (m : ℕ) : Prop where
  out : ∀ x ∉ S, G.d x = 0
  join : Joined G S
  maxD : Max G 4
  deg : Deg G 2
  flex : Flexible G
  mass : G.mass = 2 * m

theorem Stage.mem (p : Stage G S m) (d : G.d x = 2) : x ∈ S := by
  by_contra e
  have := p.out x e; omega

theorem slots (h : S.card + 2 ≤ Fintype.card α) : ∃ u w, u ∉ S ∧ w ∉ S ∧ u ≠ w := by
  obtain ⟨U,s,c⟩ := exists_subset_card_eq (show 2 ≤ Sᶜ.card by rw [card_compl]; omega)
  obtain ⟨u,w,d,rfl⟩ := card_eq_two.mp c
  exact ⟨u,w,mem_compl.mp (s (by simp)),mem_compl.mp (s (by simp)),d⟩

theorem slots_card (a : u ∉ S) (b : w ∉ S) (e : u ≠ w) :
    (insert u (insert w S)).card = S.card + 2 := by
  rw [card_insert_of_notMem (by simp [e,a]),card_insert_of_notMem b]

theorem Stage.attach (p : Stage G S m) (hv : v ∈ S)
    (s : Sub G H) (r : Ready H v u w)
    (back : ∀ x y, x ≠ u → x ≠ w → y ≠ u → y ≠ w → y ∈ H.N x → y ∈ G.N x)
    (du : H.d u = 1) (dw : H.d w = 1) (dv : H.d v ≤ 2)
    (bound : Max H 4) (out : ∀ x ∉ S, x ≠ u → x ≠ w → H.d x = 0)
    (f : Flexible (Arms H v u w)) (mass : H.mass + 4 = 2 * n) :
    Stage (Arms H v u w) (insert u (insert w S)) n := by
  have uv : u ∈ (Arms H v u w).N v := by simp [Arms,Edge,r.vu]
  have wv : w ∈ (Arms H v u w).N v := by simp [Arms,Edge,r.vw]
  have l : (Arms H v u w).d u = 2 := by rw [r.firstD,du]
  have k : (Arms H v u w).d w = 2 := by rw [r.secondD,dw]
  refine ⟨?_,?_,?_,?_,f,r.mass.trans mass⟩
  · intro x e
    simp only [mem_insert,not_or] at e
    rw [arms_away (show x ≠ v by rintro rfl; exact e.2.2 hv) e.1 e.2.1]
    exact out x e.2.2 e.1 e.2.1
  · intro T t x hx h
    have c : Closed G T := fun _ hz => Subset.trans (s _)
      (Subset.trans (subArms H v u w _) (t hz))
    have z : v ∈ T := by
      simp only [mem_insert] at hx
      rcases hx with rfl|rfl|hx
      · exact t h (Graph.sym _ uv)
      · exact t h (Graph.sym _ wv)
      exact p.join T c x hx h hv
    intro y hy
    simp only [mem_insert] at hy
    rcases hy with rfl|rfl|hy
    · exact t z uv
    · exact t z wv
    exact p.join T c v hv z hy
  · intro x
    by_cases e : x = v
    · subst x; rw [r.head]; omega
    by_cases d : x = u
    · subst x; omega
    by_cases q : x = w
    · subst x; omega
    rw [arms_away e d q]
    exact bound x
  intro T t
  by_cases hu : u ∈ T
  · exact ⟨u,hu,(card_le_card inter_subset_left).trans l.le⟩
  by_cases hw : w ∈ T
  · exact ⟨w,hw,(card_le_card inter_subset_left).trans k.le⟩
  obtain ⟨x,hx,d⟩ := p.deg T t
  refine ⟨x,hx,(card_le_card ?_).trans d⟩
  intro y hy
  obtain ⟨e,yy⟩ := mem_inter.mp hy
  have ne {z} (h : z ∈ T) : z ≠ u ∧ z ≠ w :=
    ⟨by rintro rfl; contradiction,by rintro rfl; contradiction⟩
  exact mem_inter.mpr ⟨back x y (ne hx).1 (ne hx).2 (ne yy).1 (ne yy).2
    (arms_back (ne hx).1 (ne hx).2 (ne yy).1 (ne yy).2 e),yy⟩
end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

variable {S T : Finset α} {m n : ℕ}

theorem Stage.bud (p : Stage G S m) (hv : v ∈ S) (d : G.d v ≤ 2)
    (a : u ∉ S) (b : w ∉ S) (e : u ≠ w) :
    Stage (Arms (G.add u w) v u w) (insert u (insert w S)) (m+3) ∧
    Twig G (Arms (G.add u w) v u w) v u w := by
  have vu : v ≠ u := by rintro rfl; contradiction
  have vw : v ≠ w := by rintro rfl; contradiction
  have l := p.out u a
  have k := p.out w b
  have n := absent l w
  have du : (G.add u w).d u = 1 := by rw [addL e n,l]
  have dw : (G.add u w).d w = 1 := by rw [addR e n,k]
  have r : Ready (G.add u w) v u w := by
    have q := ready vu vw e l k
    exact ⟨vu,vw,e,by simp [Edge,q.nu,vu,vw],by simp [Edge,q.nw,vu,vw]⟩
  refine ⟨p.attach hv (subAdd G u w) r ?_ du dw (by rw [addO vu vw]; exact d)
    ?_ ?_ (pendant p.flex vu vw e l k d) (by rw [mass_add e n,p.mass]; omega),?_⟩
  · intro x y i j _ _ h
    simpa [Edge,i,j] using h
  · intro x
    by_cases h : x = u
    · subst x; omega
    by_cases i : x = w
    · subst x; omega
    rw [addO h i]
    exact p.maxD x
  · intro x h i j
    rw [addO i j,p.out _ h]
  refine ⟨vu,vw,e,fun x => Subset.trans (subAdd G u w x) (subArms _ v u w x),
    by rw [r.head,addO vu vw],l,k,by rw [r.firstD,du],by rw [r.secondD,dw],?_⟩
  intro z zv zu zw
  exact .inl (by rw [arms_away zv zu zw,addO zu zw])

theorem Stage.cap (p : Stage H S m) (t : Twig G H v x y) (hv : v ∈ S)
    (a : u ∉ S) (b : w ∉ S) (e : u ≠ w) :
    Stage (Twins H x y u w) (insert u (insert w S)) (m+4) ∧
    Twig G (Twins H x y u w) v u w := by
  have ne {z} (h : z ∈ S) : z ≠ u ∧ z ≠ w :=
    ⟨by rintro rfl; contradiction,by rintro rfl; contradiction⟩
  obtain ⟨xu,xw⟩ := ne (p.mem t.du)
  obtain ⟨yu,yw⟩ := ne (p.mem t.dw)
  obtain ⟨vu,vw⟩ := ne hv
  have l := p.out u a
  have k := p.out w b
  have xy := t.uw
  have q := ready yu yw e l k
  have i := ready xu xw e l k
  have r : Ready (Arms H y u w) x u w :=
    ⟨xu,xw,e,by simp [Arms,Edge,xy,xu,xw,i.nu],by simp [Arms,Edge,xy,xu,xw,i.nw]⟩
  have du : (Arms H y u w).d u = 1 := by rw [q.firstD,l]
  have dw : (Arms H y u w).d w = 1 := by rw [q.secondD,k]
  have dx : (Arms H y u w).d x = 2 := by rw [arms_away xy xu xw,t.du]
  have dy : (Arms H y u w).d y = 4 := by rw [q.head,t.dw]
  refine ⟨p.attach (p.mem t.du) (subArms H y u w) r ?_ du dw dx.le ?_ ?_
    (twin_cap p.flex xu xw e yu yw xy l k t.du.le t.dw.le)
    (by rw [q.mass,p.mass]; omega),?_⟩
  · exact fun _ _ i j o f => arms_back i j o f
  · intro z
    by_cases h : z = y
    · subst z; exact dy.le
    by_cases i : z = u
    · subst z; omega
    by_cases j : z = w
    · subst z; omega
    rw [arms_away h i j]
    exact p.maxD z
  · intro z h i j
    have zy : z ≠ y := by rintro rfl; exact h (p.mem t.dw)
    rw [arms_away zy i j,p.out _ h]
  unfold Twins
  refine ⟨vu,vw,e,fun z => Subset.trans (t.sub z)
      (Subset.trans (subArms H y u w z) (subArms _ x u w z)),
    by rw [arms_away t.vu vu vw,arms_away t.vw vu vw,t.dv],
    Nat.eq_zero_of_le_zero ((t.sub.le _).trans l.le),
    Nat.eq_zero_of_le_zero ((t.sub.le _).trans k.le),
    by rw [r.firstD,du],by rw [r.secondD,dw],?_⟩
  intro z zv zu zw
  by_cases h : z = x
  · subst z; exact .inr ⟨t.ou,by rw [r.head,dx]⟩
  rw [arms_away h zu zw]
  by_cases j : z = y
  · subst z; exact .inr ⟨t.ow,dy⟩
  rw [arms_away j zu zw]
  exact t.rest z zv h j

theorem grow (p : Stage G S m) (hv : v ∈ S) (d : G.d v ≤ 2)
    (n : ℕ) (room : S.card + 2 + 2*n ≤ Fintype.card α) :
    ∃ H T u w, Stage H T (m+3+4*n) ∧ T.card = S.card + 2 + 2*n ∧
      v ∈ T ∧ Twig G H v u w := by
  induction n with
  | zero =>
    obtain ⟨u,w,a,b,e⟩ := slots (show S.card + 2 ≤ Fintype.card α by omega)
    obtain ⟨h,t⟩ := p.bud hv d a b e
    exact ⟨_,_,u,w,h,slots_card a b e,by simp [hv],t⟩
  | succ n ih =>
    obtain ⟨H,T,x,y,h,c,i,t⟩ := ih (by omega)
    obtain ⟨u,w,a,b,e⟩ := slots (show T.card + 2 ≤ Fintype.card α by omega)
    obtain ⟨q,r⟩ := h.cap t i a b e
    rw [show m + 3 + 4*(n+1) = m+3+4*n+4 by omega]
    exact ⟨_,_,u,w,q,by rw [slots_card a b e]; omega,by simp [i],r⟩
end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

variable {S T : Finset α} {m n : ℕ}

def blank (α : Type*) : Graph α where
  N := fun _ => ∅
  sym := by simp
  irr := by simp

theorem seed (v : α) : Stage (blank α) {v} 0 := by
  have d : ∀ x, (blank α).d x = 0 := fun _ => rfl
  refine ⟨fun x _ => d x,?_,fun x => (d x).le.trans (by decide),?_,?_,?_⟩
  · intro T _ x hx h
    obtain rfl := mem_singleton.mp hx
    exact singleton_subset_iff.mpr h
  · intro S s
    obtain ⟨x,h⟩ := s
    exact ⟨x,h,(card_le_card inter_subset_left).trans ((d x).le.trans (by decide))⟩
  · exact fun _ _ => ⟨_,emptyGood d,fun _ _ _ a =>
      False.elim (by have := a.two (emptyGood d).cov; rw [d] at this; omega)⟩
  simp [Graph.mass,d]

/-- At each step attach a central triangle, then a leaf at each new
tip. The second leaf may have n extra caps. Adding the first leaf
doesn't change the fee at the other tip. Summing the three fee laws
therefore gives a net increment of exactly one. -/
theorem expand (p : Stage G S m) (d : G.d v = 2)
    (s : ℕ) (f : ∀ C, Good G C → fees C = s)
    (n : ℕ) (room : S.card + 6 + 2*n ≤ Fintype.card α) :
    ∃ H : Graph α, ∃ T, Stage H T (m+9+4*n) ∧ T.card = S.card + 6 + 2*n ∧
      (∃ z, H.d z = 2) ∧ (∃ z, H.d z = 4) ∧ ∀ D, Good H D → fees D = s+1 := by
  obtain ⟨A,R,x,y,h,c,_,t⟩ := grow p (p.mem d) d.le 0 (by omega)
  obtain ⟨B,U,_,_,i,k,_,a⟩ := grow h (h.mem t.du) t.du.le 0 (by omega)
  have dy : B.d y = 2 := by
    have r := t.dw
    have e : y ≠ x := t.uw.symm
    rw [show B.d y = A.d y from
      (a.rest y e (by rintro rfl; have := a.ou; omega)
        (by rintro rfl; have := a.ow; omega)).resolve_right (by omega)]
    exact r
  obtain ⟨H,T,u,w,j,l,_,b⟩ := grow i (i.mem dy) dy.le n (by omega)
  refine ⟨H,T,?_,by omega,⟨u,b.du⟩,⟨y,by rw [b.dv,dy]⟩,?_⟩
  · rw [show m+9+4*n = m+3+4*0+3+4*0+3+4*n by omega]; exact j
  intro D g
  obtain ⟨L,gl,_,bl,_⟩ := b.account dy g
  obtain ⟨K,gk,_,ak,o⟩ := a.account t.du gl
  obtain ⟨C,gc,r,tc,_⟩ := t.account d gk
  have := o y t.dw t.uw.symm
  have := f C gc
  omega

theorem family_stage (s n : ℕ) (room : 6*s + 3 + 2*n ≤ Fintype.card α) :
    ∃ G : Graph α, ∃ S, Stage G S (9*s + 3 + 4*n) ∧ S.card = 6*s + 3 + 2*n ∧
      (∃ v, G.d v = 2) ∧ (0 < s → ∃ z, G.d z = 4) ∧
      ∀ C, Good G C → fees C = s+1 := by
  induction s generalizing n with
  | zero =>
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
    have d : (blank α).d v = 0 := rfl
    obtain ⟨G,S,u,w,p,c,_,t⟩ := grow (seed v) (mem_singleton_self v)
      (by rw [d]; decide) n (by rw [card_singleton]; omega)
    rw [card_singleton] at c
    refine ⟨G,S,p,by omega,⟨u,t.du⟩,by omega,?_⟩
    have a : Triad G v u w := by
      refine ⟨t.vu,t.vw,t.uw,by rw [t.dv,d],t.du,t.dw,?_⟩
      intro z i j k
      rcases t.rest z i j k with h|h
      · exact .inl h
      exact .inr h.2
    exact fun _ h => a.total h
  | succ s ih =>
    obtain ⟨G,S,p,c,⟨v,d⟩,_,f⟩ := ih 0 (by omega)
    obtain ⟨H,T,q,k,l,r,b⟩ := expand p d _ f n (by omega)
    refine ⟨H,T,?_,by omega,l,fun _ => r,b⟩
    rw [show 9*(s+1)+3+4*n = 9*s+3+4*0+9+4*n by omega]; exact q

open scoped Classical in
/-- Count defects, not pairs or occurrences. -/
theorem fee_count (C : Paint α) : fees C = (univ.filter (Def C)).card := by
  simp [fees,fee]

/-- Connected sharp examples. The vertex type has no unused slots.
For each s ≥ 1 and every n ≥ 0 the edge count is 9s + 3 + 4n and
the deficit is 3(s+1). The parameter n adds twin caps. -/
theorem sharp_family (s n : ℕ) (hs : 1 ≤ s) :
    ∃ G : Graph (Fin (6*s + 3 + 2*n)),
      Joined G univ ∧ Deg G 2 ∧ Max G 4 ∧ (∃ z, G.d z = 4) ∧
      G.mass / 2 = 9*s + 3 + 4*n ∧
      2 * Fintype.card (Fin (6*s + 3 + 2*n)) - G.mass / 2 = 3*(s+1) ∧
      Colorable G ∧ ∀ C, Good G C → fees C = s+1 := by
  obtain ⟨G,S,p,c,_,h,f⟩ := family_stage (α := Fin (6*s + 3 + 2*n)) s n
    (by rw [Fintype.card_fin])
  have e : S = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ,Fintype.card_fin,c])
  subst S
  obtain ⟨C,g,_⟩ := p.flex (fun _ _ => False)
    ⟨fun h => h,fun h => h.elim,fun h => h.elim⟩
  exact ⟨G,p.join,p.deg,p.maxD,h hs,by rw [p.mass]; omega,
    by rw [Fintype.card_fin,p.mass]; omega,⟨C,g⟩,f⟩
end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

/-! Derive the bipartition form of the packing hypothesis from the
literal exclusion of two edge-disjoint odd cycles. -/
def Reaches (G : Graph α) (x y : α) := ∀ T, Closed G T → y ∈ T → x ∈ T

theorem reach_step (p : Reaches G x y) (e : x ≠ y) :
    ∃ z ∈ G.N x, Reaches (G.hide {x}) z y := by
  classical
  let K := G.hide {x}
  let T := univ.filter (fun z => Reaches K z y)
  have f (z) : z ∈ T ↔ Reaches K z y := by simp [T]
  have c : Closed K T := by
    intro z h a b
    exact (f a).mpr fun U s i => s ((f z).mp h U s i) b
  have n : x ∉ T := by
    intro h
    have d : Closed K (univ.erase x) := by
      intro u _ v i
      exact mem_erase.mpr ⟨by simpa using (hideN.mp i).2.2,mem_univ _⟩
    exact notMem_erase _ _ ((f x).mp h _ d (by simp [e.symm]))
  by_contra! h
  apply n
  apply p T _ ((f y).mpr fun _ _ i => i)
  intro z hz a b
  have k : z ≠ x := by rintro rfl; contradiction
  have l : a ≠ x := by
    rintro rfl
    exact h z (G.sym b) ((f z).mp hz)
  exact c hz (hideN.mpr ⟨b,by simp [k],by simp [l]⟩)

/-- The path has degree two on its vertex set except for one
missing incidence at each end (both missing on a trivial path). -/
structure Route (G : Graph α) (S : Finset α) (x y : α) : Prop where
  left : x ∈ S
  right : y ∈ S
  connected : Joined G S
  degrees : ∀ a, G.d a + (if a = x then 1 else 0) + (if a = y then 1 else 0) =
    if a ∈ S then 2 else 0

theorem route (G : Graph α) (x y : α) (p : Reaches G x y)
    (b : α → Bool) (c : ∀ u v, v ∈ G.N u → b u ≠ b v) :
    ∃ H S, Sub H G ∧ Route H S x y ∧
      S.card % 2 = if b x = b y then 1 else 0 := by
  by_cases e : x = y
  · subst y
    refine ⟨blank α,{x},fun _ => empty_subset _,⟨by simp,by simp,(seed x).join,?_⟩,by simp⟩
    intro a; by_cases h : a = x <;> simp [h,Graph.d,blank]
  obtain ⟨z,h,t⟩ := reach_step p e
  have xz := Graph.ne h
  have i := isolate {x} (mem_singleton_self x) G
  have lt : (G.hide {x}).mass < G.mass :=
    lighter (subHide G _) (x := x) (by have := delL h; omega)
  obtain ⟨H,S,s,r,k⟩ := route (G.hide {x}) z y t b
    (fun u v a => c u v (hideN.mp a).1)
  have d : H.d x = 0 := Nat.eq_zero_of_le_zero ((s.le x).trans i.le)
  have n : x ∉ S := by
    have q := r.degrees x
    simp [d,xz,e] at q
    exact q
  have nx := absent d z
  have zx : z ∈ (H.add x z).N x := by simp [Edge,xz]
  refine ⟨H.add x z,insert x S,?_,⟨by simp,by simp [r.right],?_,?_⟩,?_⟩
  · intro a u f
    rcases addN.mp f with l|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact (hideN.mp (s a l)).1
    · exact h
    exact G.sym h
  · intro T j a ha ia
    have q : Closed H T := fun _ h => Subset.trans (subAdd _ x z _) (j h)
    have m : z ∈ T := by
      rcases mem_insert.mp ha with rfl|a'
      · exact j ia zx
      exact r.connected T q a a' ia r.left
    exact insert_subset (j m (Graph.sym _ zx)) (r.connected T q z r.left m)
  · intro a
    have l := r.degrees a
    by_cases q : a = x
    · subst a; simp [addL xz nx,d,e]
    by_cases m : a = z
    · subst a; simpa [addR xz nx,xz.symm] using l
    simpa [addO q m,q,m] using l
  rw [card_insert_of_notMem n]
  have := c x z h
  have u : b x = b y ↔ b z ≠ b y := ⟨fun a => by grind,fun a => twoBool this a⟩
  by_cases m : b z = b y <;> simp [u,m] at k ⊢ <;> omega
termination_by G.mass
end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

/-- A connected 2-regular subgraph on an odd number of vertices.
The rest of the ambient vertices are isolated. -/
def OddCycle (G : Graph α) :=
  ∃ S : Finset α, S.card % 2 = 1 ∧ Joined G S ∧
    ∀ x, G.d x = if x ∈ S then 2 else 0
def NoTwo (G : Graph α) :=
  ∀ A B, Sub A G → Sub B G → Apart A B → OddCycle A → OddCycle B → False

theorem bad_edge (p : ¬Bip G) (_e : y ∈ G.N x)
    (b : α → Bool) (c : ∀ u v, v ∈ (G.del x y).N u → b u ≠ b v) :
    b x = b y ∧ Reaches (G.del x y) x y := by
  have a : b x = b y := by
    by_contra n
    apply p; refine ⟨b,?_⟩
    intro u v h
    by_cases q : Edge x y u v
    · unfold Edge at q; grind
    exact c u v (delN.mpr ⟨h,q⟩)
  refine ⟨a,?_⟩
  intro T t hy
  by_contra hx
  let f := fun u => if u ∈ T then !(b u) else b u
  have d : f x ≠ f y := by simp [f,hx,hy,a]
  apply p; refine ⟨f,?_⟩
  intro u v h
  by_cases q : Edge x y u v
  · unfold Edge at q; grind
  have l : v ∈ (G.del x y).N u := delN.mpr ⟨h,q⟩
  have m : u ∈ T ↔ v ∈ T := ⟨fun i => t i l,fun i => t i (Graph.sym _ l)⟩
  by_cases i : v ∈ T <;> simp [f,m,i,c u v l]

theorem odd_inside (G : Graph α) (p : ¬Bip G) : ∃ H, Sub H G ∧ OddCycle H := by
  have edge : ∃ x y, y ∈ G.N x := by
    by_contra! h
    exact p ⟨fun _ => true,fun x y e => (h x y e).elim⟩
  obtain ⟨x,y,e⟩ := edge
  have xy := Graph.ne e
  by_cases h : Bip (G.del x y)
  · obtain ⟨b,c⟩ := h
    obtain ⟨a,q⟩ := bad_edge p e b c
    obtain ⟨H,S,s,r,k⟩ := route _ x y q b c
    have n : y ∉ H.N x := fun z => (delN.mp (s x z)).2 (.inl ⟨rfl,rfl⟩)
    refine ⟨H.add x y,?_,S,by simpa [a] using k,?_,?_⟩
    · intro u v i
      rcases addN.mp i with l|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact (delN.mp (s u l)).1
      · exact e
      exact G.sym e
    · intro T t
      exact r.connected T (fun _ m => Subset.trans (subAdd H x y _) (t m))
    intro z
    have l := r.degrees z
    by_cases d : z = x
    · subst z; simpa [addL xy n,xy] using l
    by_cases j : z = y
    · subst z; simpa [addR xy n,xy.symm] using l
    simpa [addO d j,d,j] using l
  have lt : (G.del x y).mass < G.mass :=
    lighter (subDel G x y) (x := x) (by have := delL e; omega)
  obtain ⟨H,s,r⟩ := odd_inside (G.del x y) h
  exact ⟨H,fun u => Subset.trans (s u) (subDel G x y u),r⟩
termination_by G.mass

theorem NoTwo.pack (p : NoTwo G) : Packing G := by
  intro A B a b d
  by_contra! t
  obtain ⟨H,s,h⟩ := odd_inside A t.1
  obtain ⟨K,r,k⟩ := odd_inside B t.2
  exact p H K (fun x => Subset.trans (s x) (a x)) (fun x => Subset.trans (r x) (b x))
    (fun x y i j => d x y (s x i) (r x j)) h k

theorem odd_cycles (G : Graph α) (M : Max G 4) (T : Deg G 2) (P : NoTwo G) :
    ∃ C, Good G C ∧ One G C := odd_packing G M T P.pack
end PattanayakTwoDegenerateLinearArboricity.General

namespace PattanayakTwoDegenerateLinearArboricity.General
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
set_option linter.unusedSectionVars false
variable {G H : Graph α} {x y z u v w a b : α}
variable {C D : Paint α} {i j : Bool}
set_option maxHeartbeats 800000

/-- Stripping a pair of low vertices suffices when every new edge
touches the pair. The two vertices need not be distinct. -/
theorem Deg.extend (d : Deg G 2) (l : H.d u ≤ 2) (r : H.d w ≤ 2)
    (back : ∀ a b, a ≠ u → a ≠ w → b ≠ u → b ≠ w → b ∈ H.N a → b ∈ G.N a) :
    Deg H 2 := by
  intro T t
  by_cases a : u ∈ T
  · exact ⟨u,a,(card_le_card inter_subset_left).trans l⟩
  by_cases b : w ∈ T
  · exact ⟨w,b,(card_le_card inter_subset_left).trans r⟩
  have n {z} (h : z ∈ T) : z ≠ u ∧ z ≠ w :=
    ⟨by rintro rfl; contradiction,by rintro rfl; contradiction⟩
  obtain ⟨x,hx,p⟩ := d T t
  refine ⟨x,hx,(card_le_card ?_).trans p⟩
  intro y h
  obtain ⟨e,k⟩ := mem_inter.mp h
  exact mem_inter.mpr ⟨back x y (n hx).1 (n hx).2 (n k).1 (n k).2 e,k⟩

theorem twoSlots (h : H.N u ⊆ {x,y}) : H.d u ≤ 2 :=
  (card_le_card h).trans (by have := card_insert_le x ({y} : Finset α); simpa using this)

theorem Deg.path (d : Deg G 2) (t : Ear G x y H) : Deg H 2 := by
  induction t with
  | @three G x y u w xu xw yu yw _ uw du dw =>
    apply d.extend (u := u) (w := w)
    · apply twoSlots (x := x) (y := w)
      intro z e
      simp only [Ear3,addN,Edge] at e
      have := absent du z; simp; grind
    · apply twoSlots (x := y) (y := u)
      intro z e
      simp only [Ear3,addN,Edge] at e
      have := absent dw z; simp; grind
    intro a b i j l r e; simp only [Ear3,addN,Edge] at e; grind
  | @more G H x y u xu _ _ du _ ih =>
    apply ih
    have low : (G.add x u).d u ≤ 2 := by
      rw [addR xu (fun i => absent du _ (G.sym i)),du]
      decide
    apply d.extend low low
    intro a b i _ j _ e; simp only [addN,Edge] at e; grind

/-- Starting at G, any finite sequence of the four attachments. -/
inductive Iterates (G : Graph α) : Graph α → Prop
  | start : Iterates G G
  | petal {H : Graph α} {v u w : α} : Iterates G H →
      v ≠ u → v ≠ w → u ≠ w → H.d u = 0 → H.d w = 0 → H.d v = 2 →
      Iterates G (Arms (H.add u w) v u w)
  | cap {H : Graph α} {v x u w : α} : Iterates G H →
      v ≠ u → v ≠ w → u ≠ w → x ≠ u → x ≠ w → v ≠ x →
      H.d u = 0 → H.d w = 0 → H.d v = 2 → H.d x = 2 →
      Iterates G (Twins H v x u w)
  | ear {H K : Graph α} {x y : α} : Iterates G H →
      Ear H x y K → H.d x ≤ 3 → H.d y ≤ 3 → Iterates G K
  | subdivide {H : Graph α} {x y u w : α} : Iterates G H →
      y ∈ H.N x → u ≠ w → H.d u = 0 → H.d w = 0 →
      Iterates G (Ear3 (H.del x y) x y u w)

theorem Iterates.preserve (t : Iterates G H) (d : Deg G 2) (f : Flexible G) :
    Deg H 2 ∧ Flexible H := by
  induction t with
  | start => exact ⟨d,f⟩
  | @petal H v u w _ vu vw uw a b dv ih =>
    refine ⟨?_,pendant ih.2 vu vw uw a b dv.le⟩
    apply ih.1.extend (u := u) (w := w)
    · apply twoSlots (x := v) (y := w)
      intro z e; simp only [Arms,addN,Edge] at e
      have := absent a z; simp; grind
    · apply twoSlots (x := v) (y := u)
      intro z e; simp only [Arms,addN,Edge] at e
      have := absent b z; simp; grind
    intro x y i j l r e; simp only [Arms,addN,Edge] at e; grind
  | @cap H v x u w _ vu vw uw xu xw vx a b dv dx ih =>
    refine ⟨?_,twin_cap ih.2 vu vw uw xu xw vx a b dv.le dx.le⟩
    apply ih.1.extend (u := u) (w := w)
    · apply twoSlots (x := v) (y := x)
      intro z e; simp only [Twins,Arms,addN,Edge] at e
      have := absent a z; simp; grind
    · apply twoSlots (x := v) (y := x)
      intro z e; simp only [Twins,Arms,addN,Edge] at e
      have := absent b z; simp; grind
    intro y z i j l r e; exact arms_back i j l r (arms_back i j l r e)
  | ear _ e a b ih => exact ⟨ih.1.path e,long_ear ih.2 e a b⟩
  | @subdivide H x y u w _ e uw a b ih =>
    refine ⟨?_,double_subdivision ih.2 e uw a b⟩
    have l := (subDel H x y).le
    apply ((subDel H x y).deg ih.1).path
    exact .three (by rintro rfl; exact absent a _ e) (by rintro rfl; exact absent b _ e)
      (by rintro rfl; exact absent a _ (H.sym e)) (by rintro rfl; exact absent b _ (H.sym e))
      (Graph.ne e) uw (Nat.eq_zero_of_le_zero ((l u).trans a.le))
      (Nat.eq_zero_of_le_zero ((l w).trans b.le))

theorem mixed (m : Max G 4) (d : Deg G 2) (s : NoTwo G ∨ Paired G)
    (t : Iterates G H) : Max H 4 ∧ Deg H 2 ∧ Flexible H := by
  have f : Flexible G := s.elim (fun h => odd_flex m d h.pack) (paired_neighborhoods G m d)
  have p := t.preserve d f
  refine ⟨?_,p⟩
  obtain ⟨C,g,_⟩ := p.2 (fun _ _ => False) ⟨fun h => h,fun h => h.elim,fun h => h.elim⟩
  intro x
  rw [g.cov.sum x true]
  exact Nat.add_le_add (g.cap true x) (g.cap (!true) x)
end PattanayakTwoDegenerateLinearArboricity.General
