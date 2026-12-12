import Conjectures.KashimaOzekiKtreeOddColoringGraph
import Mathlib.Data.Fintype.Option

/-! Kashima and Ozeki's lower-bound construction. -/

namespace KashimaOzekiKtreeOddColoring
namespace Sharp

open Finset
variable {k : ℕ}

abbrev Vert (k : ℕ) := Option (Fin k) ⊕ Fin k

def edge : Vert k → Vert k → Prop
  | .inl x, .inl y => x ≠ y
  | .inl x, .inr y => x ≠ some y
  | .inr y, .inl x => x ≠ some y
  | .inr _, .inr _ => False

def exampleGraph (k : ℕ) : SimpleGraph (Vert k) where
  Adj := edge
  symm := ⟨by rintro (x|x) (y|y) <;> simp [edge, ne_comm]⟩
  loopless := ⟨by rintro (x|x) <;> simp [edge]⟩

instance : DecidableRel (exampleGraph k).Adj := fun x y => by
  change Decidable (edge x y)
  cases x <;> cases y <;> unfold edge <;> infer_instance

def core (k : ℕ) : Finset (Vert k) := univ.image Sum.inl

theorem example_tree (k : ℕ) : KTree (exampleGraph k) k := by
  have hc : (core k).card = k+1 := by
    unfold core
    rw [card_image_of_injective _ Sum.inl_injective]
    simp
  have cl : CliqueOn (exampleGraph k) (core k) := by
    rintro (x|x) hx (y|y) hy h <;> simp_all [core, exampleGraph, edge]
  have aux (S : Finset (Fin k)) :
      Built (exampleGraph k) k (core k ∪ S.image Sum.inr) := by
    induction S using Finset.induction_on with
    | empty => simpa using Built.start hc cl
    | @insert i S h ih =>
      rw [image_insert, union_insert]
      let Q := (core k).erase (.inl (some i))
      have hs : Q ⊆ core k := erase_subset _ _
      refine Built.step (Q := Q) ih (by simp [core,h]) (hs.trans subset_union_left) ?_
        (fun x hx y hy => cl x (hs hx) y (hs hy)) ?_
      · unfold Q
        rw [card_erase_of_mem (by simp [core]),hc]; omega
      · rintro (x|x) _ <;> simp [Q,core,exampleGraph,edge]
  have all : core k ∪ (univ : Finset (Fin k)).image Sum.inr = univ := by
    ext x; cases x <;> simp [core]
  unfold KTree
  simpa only [all] using aux univ

theorem not_colorable (hk : 0 < k) : ¬ OddColorable (exampleGraph k) (k+1) := by
  rintro ⟨c,prop,odd⟩
  have bij : Function.Bijective (fun x : Option (Fin k) => c (.inl x)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y e => by_contra fun ne => prop _ _ (show (exampleGraph k).Adj
      (.inl x) (.inl y) from ne) e, by simp⟩
  have eq (i : Fin k) : c (.inr i) = c (.inl (some i)) := by
    obtain ⟨x,hx⟩ := bij.2 (c (.inr i))
    have xe : x = some i := by
      by_contra h
      exact prop (.inl x) (.inr i) h hx
    exact xe ▸ hx.symm
  obtain ⟨a,ha⟩ := odd (.inl none) ⟨.inr ⟨0,hk⟩, by simp [exampleGraph,edge]⟩
  obtain ⟨x,rfl⟩ := bij.2 a
  change multiplicity (exampleGraph k) c univ (.inl none) (c (.inl x)) % 2 = 1 at ha
  have inj (x y) : c (.inl x) = c (.inl y) ↔ x = y := bij.1.eq_iff
  unfold multiplicity at ha
  cases x with
  | none =>
    rw [show univ.filter (fun w => (exampleGraph k).Adj (.inl none) w ∧
        c w = c (.inl none)) = ∅ by
      ext w; rw [mem_filter]; cases w <;> simp [exampleGraph,edge,eq,inj]; aesop] at ha
    simp at ha
  | some i =>
    rw [show univ.filter (fun w => (exampleGraph k).Adj (.inl none) w ∧
        c w = c (.inl (some i))) = {.inl (some i), .inr i} by
      ext w; rw [mem_filter]; cases w <;> simp [exampleGraph,edge,eq,inj]; aesop] at ha
    simp at ha

theorem sharp_four : KTree (exampleGraph 4) 4 ∧ ¬ OddColorable (exampleGraph 4) 5 :=
  ⟨example_tree _, not_colorable (by decide)⟩

theorem sharp_five : KTree (exampleGraph 5) 5 ∧ ¬ OddColorable (exampleGraph 5) 6 :=
  ⟨example_tree _, not_colorable (by decide)⟩

end Sharp
end KashimaOzekiKtreeOddColoring

