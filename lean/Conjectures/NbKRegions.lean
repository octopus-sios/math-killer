import Conjectures.NbKRetain
import Conjectures.NbKSufficiency

/-! Mass accounting on the actual graph. Outside the dense regions
only the vertices off the chosen tiles pay the degree threshold. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

structure Regions (G : Net V) (ι : Type*) where
  A : ι → Finset V
  apart : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  separate : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, y ∉ G.N x

namespace Regions
variable {G : Net V} (r : G.Regions ι)
def U := univ.biUnion r.A
def W := univ \ r.U

theorem memU (x : V) : x ∈ r.U ↔ ∃ i, x ∈ r.A i := by simp [U]

theorem unique {x : V} {i j : ι} (hi : x ∈ r.A i) (hj : x ∈ r.A j) : i = j :=
  Classical.byContradiction fun hn => disjoint_left.mp (r.apart _ _ hn) hi hj

def m (i : ι) (x : V) : ℝ := if x ∈ r.A i then ((r.A i ∩ G.N x).card : ℝ) else 0
theorem m_nn (i : ι) (x : V) : 0 ≤ r.m i x := by
  unfold m; split
  · exact Nat.cast_nonneg _
  · exact le_rfl

theorem supported {i : ι} {x : V} (h : 0 < r.m i x) : x ∈ r.A i := by
  by_contra hn
  simp [m, hn] at h

theorem m_sum (i : ι) : ∑ x, r.m i x = G.internalVol (r.A i) := by
  unfold m internalVol
  rw [← sum_filter]
  simp

def prof : Profile ι where
  k i := (r.A i).card
  w i := G.internalVol (r.A i)
  kn i := Nat.cast_nonneg _
  wn i := sum_nonneg fun _ _ => Nat.cast_nonneg _
  cap i := by
    calc
      _ ≤ ∑ _ ∈ r.A i, ((r.A i).card : ℝ) := by
        refine sum_le_sum fun x _ => ?_
        exact_mod_cast card_le_card (inter_subset_left : r.A i ∩ G.N x ⊆ r.A i)
      _ = _ := by simp [sq]

theorem T_eq : r.prof.T = (r.U.card : ℝ) := by
  unfold U
  rw [card_biUnion (show (↑(univ : Finset ι) : Set ι).PairwiseDisjoint r.A from
    fun i _ j _ hij => r.apart i j hij), Nat.cast_sum]
  rfl

theorem W_eq : (r.W.card : ℝ) = (Fintype.card V : ℝ) - r.prof.T := by
  rw [T_eq, W, card_sdiff_of_subset (subset_univ _), Nat.cast_sub (card_le_card (subset_univ _)),
    card_univ]

/-- Every neighbor of a retained vertex is either internal or outside
all regions. -/
theorem row (x : V) :
    (∑ i, r.m i x) = if x ∈ r.U then ((r.U ∩ G.N x).card : ℝ) else 0 := by
  classical
  split
  next hx =>
    obtain ⟨i,hi⟩ := (r.memU x).mp hx
    have eq : r.U ∩ G.N x = r.A i ∩ G.N x := by
      ext y
      rw [mem_inter, mem_inter, r.memU]
      constructor
      · rintro ⟨⟨j,hj⟩,hy⟩
        have hji : i = j := Classical.byContradiction fun hn =>
          r.separate _ _ hn x hi y hj hy
        exact ⟨hji.symm ▸ hj,hy⟩
      · exact fun h => ⟨⟨i,h.1⟩,h.2⟩
    rw [eq, sum_eq_single_of_mem i (mem_univ i)]
    · simp [m, hi]
    · intro j _ hj
      have hn : x ∉ r.A j := fun hxj => hj (r.unique hxj hi)
      simp [m, hn]
  next hx =>
    refine sum_eq_zero fun i _ => ?_
    have hn : x ∉ r.A i := fun hi => hx ((r.memU x).mpr ⟨i,hi⟩)
    simp [m, hn]

theorem row_le (x : V) : (∑ i, r.m i x) ≤ G.d x := by
  rw [r.row, d]
  split
  · exact_mod_cast card_le_card (inter_subset_right : r.U ∩ G.N x ⊆ G.N x)
  · exact Nat.cast_nonneg _

theorem lost : G.D - r.prof.S ≤ 2 * G.vol r.W := by
  let f (x y : V) : ℝ := if x ∈ r.W then 1 else 0
  let g (x y : V) : ℝ := if x ∈ r.U ∧ y ∈ r.U then 1 else 0
  have h1 : G.arcs (fun _ _ => 1) = G.D := by simp [arcs, D, d]
  have hf : G.arcs f = G.vol r.W := by
    unfold arcs f vol
    have eq : univ.filter (fun x => x ∈ r.W) = r.W := by ext; simp
    simp only [sum_ite_irrel, sum_const, nsmul_eq_mul, mul_one, mul_zero]
    rw [← sum_filter, eq]
    rfl
  have hg : G.arcs g = r.prof.S := by
    have he (x : V) : (∑ y ∈ G.N x, g x y) = ∑ i, r.m i x := by
      rw [r.row]
      by_cases hx : x ∈ r.U
      · have eq : (G.N x).filter (fun y => y ∈ r.U) = r.U ∩ G.N x := by ext; simp [and_comm]
        simp only [g, hx, true_and, if_true, ← sum_filter, eq, sum_const, nsmul_eq_mul, mul_one]
      · simp [g, hx]
    unfold arcs
    rw [sum_congr rfl fun x _ => he x, sum_comm]
    exact sum_congr rfl fun i _ => r.m_sum i
  have ht : G.arcs (fun x y => 1 - g x y) ≤ G.arcs (fun x y => f x y + f y x) := by
    refine arcs_le fun x y _ => ?_
    by_cases hx : x ∈ r.U <;> by_cases hy : y ∈ r.U <;> norm_num [g, f, W, hx, hy]
  have swap := G.swap f
  simp only [arcs, sum_add_distrib, sum_sub_distrib] at ht h1 hf hg swap
  linarith only [ht, h1, hf, hg, swap]

theorem connector (i : ι) (hi : 0 < (r.A i).card) :
    ∃ s ∈ r.A i, G.loss (r.A i) s ≤ 2*(r.prof.k i ^ 2 - r.prof.w i) := by
  obtain ⟨s,hs,hm⟩ := (r.A i).exists_max_image
    (fun x => ((r.A i ∩ G.N x).card : ℝ)) (card_pos.mp hi)
  have he : G.internalVol (r.A i) ≤ (r.A i).card * ((r.A i ∩ G.N s).card : ℝ) := by
    have le := sum_le_sum hm
    rw [sum_const, nsmul_eq_mul] at le
    exact le
  refine ⟨s,hs,?_⟩
  simp only [loss, prof]
  linarith only [he]

end Regions

theorem Good.degree {G : Net V} {p : Tile V} {s t : V} (hp : G.Good s t p) {x : V} (hx : x ∈ p.body) :
    G.d x ≤ 4 := by
  have sm (a b c d : V) : ({a,b,c,d} : Finset V).card ≤ 4 := by
    have h1 := card_insert_le a ({b,c,d} : Finset V)
    have h2 := card_insert_le b ({c,d} : Finset V)
    have h3 := card_insert_le c ({d} : Finset V)
    rw [card_singleton] at h3
    omega
  have sm' (a b c : V) : ({a,b,c} : Finset V).card ≤ 4 := by
    simpa using sm a b c c
  simp only [Tile.body, mem_insert, mem_singleton] at hx
  unfold d
  rcases hx with rfl | rfl | rfl | rfl
  · rw [hp.na]; exact_mod_cast sm _ _ _ _
  · rw [hp.nb]; exact_mod_cast sm _ _ _ _
  · rw [hp.nu]; exact_mod_cast sm' _ _ _
  · rw [hp.nv]; exact_mod_cast sm' _ _ _

namespace Regions

variable {G : Net V} (r : G.Regions ι)
def rem (ℓ : ℕ) := (r.W.card : ℝ) - 4*ℓ
def span (c : ℝ) (ℓ : ℕ) := (2*(r.W.card : ℝ) - c*r.rem ℓ)/11

/-- Geometric interface to the upper bound. P lists disjoint K4s in W.
When there are just two regions, they must separate those regions.
All predicates here refer to the original graph. -/
structure Geometry (C c ε : ℝ) {ℓ : ℕ} (P : Fin ℓ → Tile V) : Prop where
  large : ∀ i, ε * (Fintype.card V : ℝ) ≤ r.prof.k i
  low : ∀ x ∈ r.W, G.d x ≤ ε * (Fintype.card V : ℝ)
  outside : ∀ i, (P i).body ⊆ r.W
  apart : (↑(univ : Finset (Fin ℓ)) : Set (Fin ℓ)).PairwiseDisjoint (fun i => (P i).body)
  tile : ∀ i, ∃ s t, G.Good s t (P i)
  splits : ∀ i j, i ≠ j → (∀ z, z = i ∨ z = j) →
    ∀ s ∈ r.A i, ∀ t ∈ r.A j,
      (∀ a, G.Good s t (P a)) ∨ (∀ a, G.Good t s (P a))
  within : ∀ i, ∀ x ∈ r.A i, ∀ y ∈ r.A i, G.R x y ≤ C
  cross : ∀ i j, i ≠ j → ∀ x ∈ r.A i, ∀ y ∈ r.A j, G.R x y ≤ C + r.span c ℓ

namespace Geometry
variable {r} {C c ε : ℝ} {ℓ : ℕ} {P : Fin ℓ → Tile V}
def covered (P : Fin ℓ → Tile V) := univ.biUnion (fun i => (P i).body)

theorem sub (a : r.Geometry C c ε P) : covered P ⊆ r.W := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact a.outside i hi

theorem card (a : r.Geometry C c ε P) : (covered P).card = 4*ℓ := by
  have hc (i : Fin ℓ) (_ : i ∈ univ) : (P i).body.card = 4 := by
    obtain ⟨_,_,hg⟩ := a.tile i
    simp [Tile.body, hg.ab, hg.au, hg.av, hg.bu, hg.bv, hg.uv]
  rw [covered, card_biUnion a.apart, sum_congr rfl hc, sum_const, smul_eq_mul,
    card_univ, Fintype.card_fin, mul_comm]

theorem rem_eq (a : r.Geometry C c ε P) : r.rem ℓ = ((r.W \ covered P).card : ℝ) := by
  rw [card_sdiff_of_subset a.sub, Nat.cast_sub (card_le_card a.sub), a.card, rem]
  simp only [Nat.cast_mul, Nat.cast_ofNat]

theorem loss_bound (a : r.Geometry C c ε P) :
    G.D - r.prof.S ≤ 8*(Fintype.card V : ℝ) + 2*ε*Fintype.card V*r.rem ℓ := by
  have h1 : (∑ x ∈ covered P, G.d x) ≤ 4*(Fintype.card V : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ covered P, (4:ℝ) := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
        obtain ⟨_,_,hg⟩ := a.tile i
        exact hg.degree hi
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ (covered P)) (by norm_num)
  have h2 : (∑ x ∈ r.W \ covered P, G.d x) ≤ ε * Fintype.card V * r.rem ℓ := by
    calc
      _ ≤ ∑ _ ∈ r.W \ covered P, ε * (Fintype.card V : ℝ) :=
        sum_le_sum fun x hx => a.low x (mem_sdiff.mp hx).1
      _ = _ := by rw [sum_const, nsmul_eq_mul, a.rem_eq, mul_comm]
  have hs : (∑ x ∈ r.W \ covered P, G.d x) + (∑ x ∈ covered P, G.d x) = G.vol r.W :=
    sum_sdiff a.sub
  linarith only [hs,h1,h2,r.lost]

end Geometry
end Regions
end Net
end NbK
