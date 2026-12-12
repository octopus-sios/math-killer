import Conjectures.FiveRegular.Template
import Mathlib.Data.Finset.SymmDiff

/-!
A finite multigraph with an arbitrary orientation for bookkeeping:
edges have their own type; distinct edges may have the same endpoints.
-/
namespace FiveRegular
open List

structure Graph (V E : Type) where
  src : E → V
  dst : E → V
  loopless : ∀ e, src e ≠ dst e

namespace Graph
variable {V E : Type} [DecidableEq V] [Fintype E]
variable (G : Graph V E)

def star (v : V) := Finset.univ.filter (fun e => G.src e = v ∨ G.dst e = v)
def cut (s : Finset V) := Finset.univ.filter fun e =>
  (G.src e ∈ s ∧ G.dst e ∉ s) ∨ (G.dst e ∈ s ∧ G.src e ∉ s)

@[simp] theorem mem_star {v : V} {e : E} :
    e ∈ G.star v ↔ G.src e = v ∨ G.dst e = v := by simp [star]
@[simp] theorem mem_cut {s : Finset V} {e : E} :
    e ∈ G.cut s ↔ (G.src e ∈ s ∧ G.dst e ∉ s) ∨ (G.dst e ∈ s ∧ G.src e ∉ s) := by
  simp [cut]

theorem cut_single (v : V) : G.cut {v} = G.star v := by
  ext e
  have := G.loopless e
  simp only [mem_cut, mem_star, Finset.mem_singleton]
  grind

variable [Fintype V] in
theorem cut_erase (v : V) : G.cut (Finset.univ.erase v) = G.star v := by
  ext e
  have := G.loopless e
  simp only [mem_cut, mem_star, Finset.mem_erase, Finset.mem_univ]
  grind

def Regular (n : ℕ) := ∀ v, (G.star v).card = n
variable [Fintype V] in
def Connected (k : ℕ) :=
  ∀ s : Finset V, s.Nonempty → s ≠ Finset.univ → k ≤ (G.cut s).card

/-- Each of the five colours occurs exactly once at each specified vertex. -/
def Proper (s : Finset V) (c : E → ℕ) :=
  ∀ v ∈ s, ((G.star v).toList.map c).Perm palette

variable [Fintype V] in
def Colorable := ∃ c, G.Proper Finset.univ c

/-- A carving tree, rooted at the edge incident to a distinguished
leaf. 'Branch' describes the other shore recursively; each fork has
two children since the unrooted tree is trivalent. -/
inductive Branch (k : ℕ) : Finset V → Prop
  | leaf (v : V) : (G.cut {v}).card ≤ k → Branch k {v}
  | fork {s t : Finset V} : Branch k s → Branch k t → _root_.Disjoint s t →
      (G.cut (s ∪ t)).card ≤ k → Branch k (s ∪ t)

variable [Fintype V] in
def CarvingAtMost (k : ℕ) : Prop :=
  IsEmpty V ∨ ∃ v, (G.cut {v}).card ≤ k ∧ G.Branch k (Finset.univ.erase v)

theorem Branch.nonempty {G : Graph V E} {s : Finset V} {k} (h : G.Branch k s) :
    s.Nonempty := by
  induction h with
  | leaf v _ => exact ⟨v, by simp⟩
  | fork _ _ _ _ ih _ => exact ih.mono Finset.subset_union_left

theorem Branch.width {G : Graph V E} {s : Finset V} {k} (h : G.Branch k s) :
    (G.cut s).card ≤ k := by cases h <;> assumption

def lang (s : Finset V) : Language E := fun l w =>
  ∃ c, G.Proper s c ∧ l.map c = w

theorem stable (s : Finset V) : Stable (G.lang s) where
  reorder := by
    rintro l _ ⟨c,hc,rfl⟩ p
    refine ⟨c,hc,?_⟩
    simp [pick, map_filterMap, getElem?_map]
  recolor := by
    rintro l _ ⟨c,hc,rfl⟩ f hf
    refine ⟨paint f ∘ c,?_,by rw [map_map]⟩
    intro v hv
    rw [← map_map]
    exact ((hc v hv).map _).trans hf

theorem cut_union {s t : Finset V} (hd : _root_.Disjoint s t) (e : E) :
    e ∈ G.cut (s ∪ t) ↔
      (e ∈ G.cut s ∧ e ∉ G.cut t) ∨ (e ∈ G.cut t ∧ e ∉ G.cut s) := by
  have a : G.src e ∈ s → G.src e ∉ t := fun h => Finset.disjoint_left.mp hd h
  have b : G.dst e ∈ s → G.dst e ∉ t := fun h => Finset.disjoint_left.mp hd h
  simp only [mem_cut, Finset.mem_union]
  grind

variable [DecidableEq E] in
theorem size_union {s t : Finset V} (hd : _root_.Disjoint s t) :
    (G.cut (s ∪ t)).card + 2 * (G.cut s ∩ G.cut t).card =
      (G.cut s).card + (G.cut t).card := by
  have du : _root_.Disjoint (G.cut (s ∪ t)) (G.cut s ∩ G.cut t) := by
    rw [Finset.disjoint_left]
    intro e
    rw [G.cut_union hd, Finset.mem_inter]
    grind
  have eq : G.cut s ∪ G.cut t = G.cut (s ∪ t) ∪ (G.cut s ∩ G.cut t) := by
    ext e
    simp only [Finset.mem_union, G.cut_union hd, Finset.mem_inter]
    grind
  have h := Finset.card_union_add_card_inter (G.cut s) (G.cut t)
  rw [eq, Finset.card_union_of_disjoint du] at h
  omega

end Graph
end FiveRegular
