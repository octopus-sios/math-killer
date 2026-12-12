import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Push

/-! Edges and orientations on an arbitrary finite vertex set. The linear order
only picks one of the two ways of writing each undirected edge. -/

namespace SchrijverEulerianOrientations
open Finset

structure Graph (V : Type*) where
  adj : V → V → Prop
  dec : DecidableRel adj
  sym : ∀ {i j}, adj i j → adj j i
  irr : ∀ i, ¬ adj i i

attribute [instance] Graph.dec
namespace Graph
variable {V : Type*} (G : Graph V)

def N (s : Finset V) (w : V) := s.filter (G.adj w)
def deg (s : Finset V) (w : V) := (G.N s w).card
def Clusters (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, G.adj x y → G.adj y z → x ≠ z → G.adj x z

@[simp] theorem mem_N {s : Finset V} {w v : V} : v ∈ G.N s w ↔ v ∈ s ∧ G.adj w v :=
  mem_filter

theorem flip {w v : V} : G.adj w v ↔ G.adj v w := ⟨G.sym, G.sym⟩

variable [LinearOrder V]

def edges (s : Finset V) := (s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.adj e.1 e.2

@[simp] theorem mem_edges {s : Finset V} {e : V × V} :
    e ∈ G.edges s ↔ (e.1 ∈ s ∧ e.2 ∈ s) ∧ e.1 < e.2 ∧ G.adj e.1 e.2 := by
  simp [edges]

theorem N_erase {s : Finset V} {w : V} : G.N (s.erase w) w = G.N s w := by
  ext i
  by_cases h : i = w
  · subst i; simp [G.irr]
  simp [h]

theorem deg_erase {s : Finset V} {w : V} (hw : w ∈ s) (i : V) :
    G.deg (s.erase w) i = if G.adj w i then G.deg s i - 1 else G.deg s i := by
  have he : G.N (s.erase w) i = (G.N s i).erase w := by
    ext; simp; tauto
  unfold deg
  rw [he]
  split
  · next h => exact card_erase_of_mem ((G.mem_N).2 ⟨hw, G.sym h⟩)
  · next h => rw [erase_eq_of_notMem (by simp [← G.flip (w := w) (v := i), h])]

def joinEdge (w i : V) := if w < i then (w,i) else (i,w)

theorem edges_erase {s : Finset V} {w : V} (hw : w ∈ s) :
    G.edges s = G.edges (s.erase w) ∪ (G.N s w).image (joinEdge w) ∧
    Disjoint (G.edges (s.erase w)) ((G.N s w).image (joinEdge w)) := by
  have aux {a b : V} :
      (a,b) ∈ (G.N s w).image (joinEdge w) ↔
      (a = w ∨ b = w) ∧ (a,b) ∈ G.edges s := by
    constructor
    · intro h
      obtain ⟨i,hi,he⟩ := mem_image.mp h
      obtain ⟨hi,ha⟩ := G.mem_N.mp hi
      unfold joinEdge at he
      split at he
      · next hl => simp only [Prod.mk.injEq] at he; obtain ⟨rfl,rfl⟩ := he; simp [hw,hi,hl,ha]
      · next h =>
        have lt := lt_of_le_of_ne (le_of_not_gt h) (show i ≠ w from by
          rintro rfl; exact G.irr _ ha)
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl,rfl⟩ := he; simp [hw,hi,lt,G.sym ha]
    · rintro ⟨h,he⟩
      obtain ⟨⟨ha,hb⟩,hl,hg⟩ := G.mem_edges.mp he
      change a < b at hl
      rcases h with rfl|rfl
      · exact mem_image.mpr ⟨b, G.mem_N.mpr ⟨hb,hg⟩, ite_eq_left hl⟩
      · exact mem_image.mpr ⟨a, G.mem_N.mpr ⟨ha,G.sym hg⟩, ite_eq_right (not_lt.mpr hl.le)⟩
  constructor
  · ext ⟨a,b⟩; simp only [mem_union, aux, mem_edges, mem_erase]; tauto
  · apply disjoint_left.mpr
    rintro ⟨a,b⟩ he hi
    simp only [mem_edges, mem_erase] at he
    exact (aux.mp hi).1.elim he.1.1.1 he.1.2.1

theorem edges_prod {R : Type*} [CommMonoid R] {s : Finset V} {w : V}
    (hw : w ∈ s) (f : V → V → R) (hf : ∀ i j, f i j = f j i) :
    (∏ e ∈ G.edges s, f e.1 e.2) =
    (∏ e ∈ G.edges (s.erase w), f e.1 e.2) * ∏ i ∈ G.N s w, f w i := by
  obtain ⟨he,hd⟩ := G.edges_erase hw
  rw [he, prod_union hd, prod_image]
  · congr 1
    apply prod_congr rfl
    intro i _
    unfold joinEdge
    split
    · rfl
    · exact hf _ _
  · intro i _ j _ h
    unfold joinEdge at h
    split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;> grind

/-- A bit per edge, selecting the tail (the head is the other endpoint). -/
abbrev Dir (s : Finset V) := ↥(G.edges s) → Bool
variable {G} {s : Finset V}
def tail (o : G.Dir s) (e : ↥(G.edges s)) := if o e then e.val.1 else e.val.2
def head (o : G.Dir s) (e : ↥(G.edges s)) := if o e then e.val.2 else e.val.1
def outs (o : G.Dir s) (v : V) := #{e | tail o e = v}
def ins (o : G.Dir s) (v : V) := #{e | head o e = v}
def Balanced (o : G.Dir s) : Prop := ∀ v ∈ s, outs o v = ins o v

open scoped Classical in
noncomputable def count (G : Graph V) (s : Finset V) :=
  #{o : G.Dir s | Balanced o}

theorem split_degree (o : G.Dir s) {v : V} (hv : v ∈ s) :
    outs o v + ins o v = G.deg s v := by
  let f (x : V) := if x = v then (2 : ℕ) else 1
  have aux (g : ↥(G.edges s) → V) :
      2 ^ #{e | g e = v} = ∏ e, f (g e) := by
    rw [← prod_const, prod_filter]
  apply (Nat.pow_right_injective (by decide : 2 ≤ 2))
  dsimp only
  unfold outs ins
  rw [pow_add, aux, aux, ← prod_mul_distrib]
  calc
    _ = ∏ e ∈ G.edges s, f e.1 * f e.2 := by
      rw [prod_subtype (G.edges s) (p := fun e => e ∈ G.edges s) (fun _ => Iff.rfl)]
      apply prod_congr rfl
      intro e _
      unfold tail head
      split <;> simp [mul_comm]
    _ = _ := by
      rw [G.edges_prod hv (fun i j => f i * f j) (fun _ _ => mul_comm _ _),
        prod_eq_one (s := G.edges (s.erase v)), one_mul, deg, ← prod_const]
      · apply prod_congr rfl
        intro i hi
        have h : i ≠ v := by rintro rfl; exact G.irr _ (G.mem_N.mp hi).2
        simp [f,h]
      · intro e he
        obtain ⟨⟨h,k⟩,_⟩ := G.mem_edges.mp he
        simp [f, (mem_erase.mp h).1, (mem_erase.mp k).1]

end Graph
end SchrijverEulerianOrientations
