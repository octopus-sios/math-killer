import Conjectures.NbKTiles
import Conjectures.NbKLower

/-! Quantitative stability, sufficient direction: from structure to a lower bound. -/

noncomputable section
namespace NbK
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Net
set_option linter.unusedSectionVars false
variable (G : Net V)

/-- All structure conditions, prior to imposing numerical error bounds.
The two cuts at each clique are oriented from s to t. -/
structure Layout {ι : Type*} (A B : Finset V) (s t : V) (I : Finset ι) (P : ι → Tile V) : Prop where
  dis : Disjoint A B
  memA : s ∈ A
  memB : t ∈ B
  good : ∀ i ∈ I, G.Good s t (P i)
  outside : ∀ i ∈ I, Disjoint (A ∪ B) (P i).body
  apart : (I : Set ι).PairwiseDisjoint (fun i => (P i).body)

variable {G} {ι : Type*} {A B : Finset V} {s t : V} {I : Finset ι} {P : ι → Tile V}

theorem Layout.size (q : G.Layout A B s t I P) :
    (A.card : ℝ) + B.card + 4*(I.card : ℝ) ≤ Fintype.card V := by
  have hd : Disjoint (A ∪ B) (I.biUnion (fun i => (P i).body)) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx'
    exact disjoint_left.mp (q.outside i hi) hx hxi
  have hc (i : ι) (hi : i ∈ I) : (P i).body.card = 4 := by
    have hg := q.good i hi
    simp [Tile.body, hg.ab, hg.au, hg.av, hg.bu, hg.bv, hg.uv]
  have hh := card_le_univ ((A ∪ B) ∪ I.biUnion (fun i => (P i).body))
  rw [card_union_of_disjoint hd, card_union_of_disjoint q.dis, card_biUnion q.apart,
    sum_congr rfl hc, sum_const, smul_eq_mul, mul_comm] at hh
  exact_mod_cast hh

theorem Layout.cross (q : G.Layout A B s t I P) (h : G.Admissible)
    (x : V) (hx : x ∈ A ∩ G.N s) (y : V) (hy : y ∈ B ∩ G.N t) :
    8 * (I.card : ℝ) ≤ 11 * G.R x y := by
  refine tiles_lower h I P ?_ q.apart
  intro i hi
  have out : ∀ {z}, z ∈ A ∪ B → z ∉ (P i).body := fun hz => disjoint_left.mp (q.outside i hi) hz
  have so := out (mem_union_left B q.memA)
  have to' := out (mem_union_right A q.memB)
  obtain ⟨xa, xs⟩ := mem_inter.mp hx
  obtain ⟨yb, yt⟩ := mem_inter.mp hy
  have xo := out (mem_union_left B xa)
  have yo := out (mem_union_right A yb)
  exact ⟨(q.good i hi).move xs yt so to' xo yo, xo, yo⟩

/-- Finite deficit theorem. Sizes enter quadratically, missing incidences
linearly, and each uncovered vertex costs n². No asymptotic hypotheses. -/
theorem sufficient (h : G.Admissible) (q : G.Layout A B s t I P)
    (K : ℝ) (hk : K = G.KE ∨ K = G.KV) :
    let n := (Fintype.card V : ℝ)
    n^3 / 297 - K ≤ 27*n^2 +
      n * (((A.card : ℝ)-n/3)^2 + ((B.card : ℝ)-n/3)^2 + G.loss A s + G.loss B t) +
      n^2 * (n-A.card-B.card-4*I.card) := by
  have hh := separated_lower h A B s t q.dis (Nat.cast_nonneg I.card) q.size (q.cross h)
  have he := (abs_le.mp (both h K hk)).1
  dsimp only [mainTerm] at hh ⊢
  linarith only [hh, he]

end Net
end NbK

