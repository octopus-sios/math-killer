import Conjectures.NbKPackets
import Conjectures.NbKCounts
import Conjectures.NbKFour

/-! Local two-terminal theorem and global quantitative routing. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}
variable {s t a b x y : V} {S X Y : Finset V}

namespace Block
namespace Pair
open Assignment

namespace Match
variable (p : Match G S a b)


theorem double (h : Zone G s t S a b) : Double G S a b p.A p.current := by
  refine ⟨p.flow h,fun hh => (p.act hh).2.1 rfl,fun hh => (p.act hh).2.2 rfl,
    fun x hx => (p.act hx).1,?_,?_,?_,p.la,p.lb,fun x _ => p.load_est x,?_⟩
  · intro x hx
    let i : Idx S a b := .inl ⟨x,(mem_filter.mp hx).1⟩
    have ne : row i ≠ col (p.f i) := fun he => (mem_filter.mp hx).2 ⟨i,rfl,he.symm⟩
    exact card_pos.mpr ⟨_,(p.step i ne).1⟩
  · apply le_trans p.at_source.ge
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).2,(p.act (mem_inter.mp hx).1).1⟩
  · apply le_trans p.at_sink.ge
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).2,(p.act (mem_inter.mp hx).1).1⟩
  · intro x _ hxa hxb hn
    refine sum_eq_zero fun y _ => ?_
    have he : p.current x y = 0 := by
      by_contra hh
      rcases (p.support hh).2.1 with h|h|h
      · exact hn h
      · exact hxa h
      · exact hxb h
    rw [he]; norm_num

end Match
end Pair

theorem local_zone : Local V := by
  intro G s t S a b h atc
  by_cases he : b ∈ G.N a
  · by_cases h1 : (common G S a b).card ≤ 1
    · exact h.adjacent_small he h1
    have h2 : 2 ≤ (common G S a b).card := by omega
    by_cases hn : S.card = 4
    · exact h.four he h2 hn
    have hc := h.card_common
    exact h.adjacent_many he h2 (by omega)
  by_cases h1 : 2 ≤ (common G S a b).card
  · exact h.nonadjacent_many he h1
  obtain ⟨p⟩ := Pair.build h atc he
  exact (p.double h).plan h (p.counts h (by omega))

theorem unmarked : Unmarked V toll := unmarked_of_local local_zone
theorem routing : Routing V toll (24*toll) :=
  routing_of_unmarked (by norm_num [toll]) unmarked

/-- On any connected simple graph, even with leaves, there is a unit
flow whose scaled energy plus the toll on vertices missed by actual
separating blocks does not exceed twice the order. -/
theorem sharp (G : Net V) (ne : s ≠ t) :
    ∃ (k : ℕ) (P : Fin k → Tile V) (F : V → V → ℝ),
      G.Packing s t P ∧ G.Skew F ∧ (∀ x, G.div F x = unitSupply s t x) ∧
      G.budget F + toll*(order V-4*k) ≤ 2*order V := by
  obtain ⟨k,P,F,hp,hf,hd,hc⟩ := unmarked G s t ne
  exact ⟨k,P,F,hp,hf,hd,by linarith only [hc]⟩

end Block

theorem resistance_stability (h : G.Admissible) (ne : s ≠ t) :
    ∃ (k : ℕ) (P : Fin k → Tile V),
      G.Packing s t P ∧ 11 * G.R s t + (order V - 4*k)/1000000 ≤ 2 * order V := by
  obtain ⟨k,P,F,hp,hf,hd,hc⟩ := Block.sharp G ne
  refine ⟨k,P,hp,?_⟩
  rw [budget_eq h] at hc
  unfold Block.toll at hc
  linarith only [hc, R_le h hf hd]

end Net
end NbK
