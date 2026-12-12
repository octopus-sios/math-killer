import Conjectures.NbKTransfer
import Conjectures.NbKLift

/-! Reduction to a sparse two-terminal assertion. A route is charged half
edge costs (zero at leaves), and pays a fixed positive toll per vertex
uncovered by separating cliques. Terminals and marked vertices may be
exceptional. No Kemeny constant or degree threshold occurs in this assertion. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V W ι : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype ι]
variable {G : Net V} {r : G.Regions ι}


def Route (Q : Net W) (s t : W) (Z : Finset W) (c B : ℝ) (ℓ : ℕ) :=
  ∃ (P : Fin ℓ → Tile W) (J : W → W → ℝ),
    (∀ i, Q.Good s t (P i)) ∧ (∀ i, (P i).Avoid Z) ∧
    (∀ i j, i ≠ j → Disjoint (P i).body (P j).body) ∧
    Q.Skew J ∧ (∀ a, Q.div J a = unitSupply s t a) ∧
    Q.budget J ≤ 2*order W - c*(order W-4*ℓ) + B*(Z.card : ℝ)

/-- The remaining structural assertion in isolation. -/
def Routing (W : Type*) [Fintype W] [DecidableEq W] (c B : ℝ) :=
  ∀ (Q : Net W) (s t : W) (Z : Finset W), s ∈ Z → t ∈ Z → s ≠ t →
    ∃ ℓ : ℕ, Q.Route s t Z c B ℓ

/-- Potential oscillation bound and the allowance for finitely many
regions. -/
def width (ε : ℝ) := 30/ε + 24
def allowance (B ε : ℝ) := width ε + (2+B+44*Collapse.strip (width ε))/ε

theorem width_pos {ε : ℝ} (he : 0 < ε) : 0 ≤ width ε :=
  add_nonneg (div_nonneg (by norm_num) he.le) (by norm_num)

theorem width_le {ε B : ℝ} (he : 0 < ε) (hb : 0 ≤ B) :
    width ε ≤ allowance B ε := by
  apply le_add_of_nonneg_right
  exact div_nonneg (by unfold Collapse.strip; linarith [width_pos he]) he.le

namespace Regions

structure Prepared (r : G.Regions ι) (ε : ℝ) : Prop where
  large : ∀ i, ε * order V ≤ r.prof.k i
  low : ∀ x ∈ r.W, G.d x ≤ ε * order V
  osc : ∀ v : V → ℝ, (∀ a b, b ∈ G.N a → v b ≤ v a + 6) →
    ∀ i, ∀ x ∈ r.A i, ∀ y ∈ r.A i, v x - v y ≤ width ε

theorem prepared (h : G.Admissible) {ε : ℝ} (he : 0 < ε) :
    (G.dense ε).Prepared ε := by
  refine ⟨G.dense_large ε,G.dense_low ε,?_⟩
  intro v hv i x hx y hy
  obtain ⟨_,sub,eq⟩ := G.section_spec i
  have hw : G.walkIn (G.near ε) y x := by
    rw [← G.mem_part, ← eq y hy]
    exact hx
  exact G.oscillation h he v hv _ _ (sub hy) hw

end Regions

namespace Collapse
variable (f : Collapse r W)

variable {ε c B : ℝ}

theorem mark_inj : Function.Injective f.mark := by
  intro i j he
  have h1 := (f.fiber _ i).mp (f.section_eq _)
  have h2 := (f.fiber _ j).mp ((f.section_eq (f.mark i)).trans he)
  exact r.unique h1 h2

theorem mark_mem (i : ι) : f.mark i ∈ f.Z := mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem route_bound (h : G.Admissible) (a : r.Prepared ε)
    (he : 0 < ε) (hb : 0 ≤ B) (hc : 0 < c)
    (hn : order W = (Fintype.card ι : ℝ) + (r.W.card : ℝ))
    {i j : ι} {ℓ : ℕ} (p : f.Q.Route (f.mark i) (f.mark j) f.Z c B ℓ)
    {x y : V} (hx : x ∈ r.A i) (hy : y ∈ r.A j) :
    G.R x y ≤ allowance B ε + r.span c ℓ := by
  obtain ⟨_, J,_,_,_,sk,bal,cost⟩ := p
  obtain ⟨F,v,e⟩ := solveUnit h x y
  have lip := G.unit_lip h e
  obtain ⟨w,flat⟩ := f.makeFlat (width_pos he) v lip (a.osc v lip)
  rw [← (f.fiber x i).mpr hx, ← (f.fiber y j).mpr hy] at bal
  have le := f.compare h e flat sk bal
  have hz : f.Z.card = Fintype.card ι := by
    rw [Z, card_image_of_injective _ f.mark_inj,card_univ]
  rw [hz,hn] at cost
  have h1 := region_count he h a.large
  have hw := width_pos he
  have h2 : 0 ≤ 2 + B + 44*strip (width ε) := by unfold strip; linarith
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  rw [mul_one_div] at h3
  have h4 : 0 ≤ allowance B ε := hw.trans (width_le he hb)
  unfold allowance at h4 ⊢
  unfold Regions.span Regions.rem
  linarith only [h3, h4, le, cost, hw, mul_nonneg hc.le (Nat.cast_nonneg (Fintype.card ι) :
    (0:ℝ) ≤ Fintype.card ι)]

include f in
theorem geometry (h : G.Admissible) (a : r.Prepared ε)
    (he : 0 < ε) (hb : 0 ≤ B) (hc : 0 < c)
    (hn : order W = (Fintype.card ι : ℝ) + (r.W.card : ℝ))
    (route : Routing W c B) :
    ∃ (ℓ : ℕ) (P : Fin ℓ → Tile V), r.Geometry (allowance B ε) c ε P := by
  classical
  have within (i : ι) (x : V) (hx : x ∈ r.A i) (y : V) (hy : y ∈ r.A i) :
      G.R x y ≤ allowance B ε := by
    obtain ⟨_,v,e⟩ := solveUnit h x y
    rw [e.drop h]
    exact (a.osc v (G.unit_lip h e) i x hx y hy).trans (width_le he hb)
  by_cases many : ∃ i j : ι, i ≠ j
  case neg =>
    refine ⟨0, Fin.elim0, a.large,a.low,fun i => Fin.elim0 i,?_,fun i => Fin.elim0 i,
      ?_, within,?_⟩
    · intro i; exact Fin.elim0 i
    · exact fun i j ne => (many ⟨i,j,ne⟩).elim
    · exact fun i j ne => (many ⟨i,j,ne⟩).elim
  have someRoute (i j : ι) (ne : i ≠ j) :=
    route f.Q (f.mark i) (f.mark j) f.Z (f.mark_mem i) (f.mark_mem j) (f.mark_inj.ne ne)
  let D := (univ : Finset (ι × ι)).filter (fun z => z.1 ≠ z.2)
  have dn : D.Nonempty := by
    obtain ⟨u,v,ne⟩ := many
    exact ⟨(u,v),mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  let count (z : ι × ι) := if h : z.1 ≠ z.2 then (someRoute z.1 z.2 h).choose else 0
  have ct (u v : ι) (hne : u ≠ v) :
      f.Q.Route (f.mark u) (f.mark v) f.Z c B (count (u,v)) := by
    simpa only [count, dif_pos hne] using (someRoute u v hne).choose_spec
  obtain ⟨⟨i,j⟩,hij,big⟩ := D.exists_max_image count dn
  have ne : i ≠ j := (mem_filter.mp hij).2
  let ℓ := count (i,j)
  obtain ⟨P,_,good,hz,apart,_⟩ := ct i j ne
  have hg (x y : V) (hx : x ∈ r.A i) (hy : y ∈ r.A j) (z : Fin ℓ) :
      G.Good x y ((P z).map f.ρ) := by
    apply f.liftGood _ (hz z)
    rw [(f.fiber x i).mpr hx, (f.fiber y j).mpr hy]
    exact good z
  refine ⟨ℓ, fun z => (P z).map f.ρ, a.large,a.low,
    fun z => f.liftOutside (hz z),?_,?_,?_,within,?_⟩
  · intro z _ w _ hzw
    exact f.liftApart (apart z w hzw)
  · intro z
    exact ⟨f.ρ (f.mark i),f.ρ (f.mark j), hg _ _
      ((f.fiber _ _).mp (f.section_eq _)) ((f.fiber _ _).mp (f.section_eq _)) z⟩
  · intro u v huv hall x hx y hy
    rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl
    · exact (ne rfl).elim
    · exact Or.inl (hg _ _ hx hy)
    · exact Or.inr (hg _ _ hy hx)
    · exact (ne rfl).elim
  · intro u v huv x hx y hy
    let k := count (u,v)
    have q := ct u v huv
    have le : k ≤ ℓ := big (u,v) (mem_filter.mpr ⟨mem_univ _,huv⟩)
    have sc : r.span c k ≤ r.span c ℓ := by
      have hh : (k : ℝ) ≤ ℓ := by exact_mod_cast le
      unfold Regions.span Regions.rem
      linarith only [mul_le_mul_of_nonneg_left hh hc.le]
    exact (f.route_bound h a he hb hc hn q hx hy).trans (add_le_add_right sc _)

end Collapse

abbrev Core (G : Net V) (ε : ℝ) := (G.dense ε).Nodes

theorem geometry_of_routing (h : G.Admissible) {c B ε : ℝ}
    (hc : 0 < c) (hb : 0 ≤ B) (he : 0 < ε) (route : Routing (G.Core ε) c B) :
    ∃ (ℓ : ℕ) (P : Fin ℓ → Tile V), (G.dense ε).Geometry (allowance B ε) c ε P := by
  let r := G.dense ε
  have large (i : ↥(G.sections (G.near ε))) : ∃ x, x ∈ r.A i := (G.section_spec i).1
  exact (r.collapse large).geometry h (Regions.prepared h he) he hb hc r.nodes_card route

theorem scales {c B : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hb : 0 ≤ B) :
    Scales (allowance B (c/26400)) c (c/26400) := by
  have he : 0 < c/26400 := by linarith
  exact ⟨(width_pos he).trans (width_le he hb),hc,hc',he,by linarith⟩

theorem upper_of_routing (h : G.Admissible) {c B : ℝ} (hc : 0 < c)
    (hc' : c ≤ 1) (hb : 0 ≤ B) (route : Routing (G.Core (c/26400)) c B)
    (K : ℝ) (hk : K = G.KE ∨ K = G.KV) :
    K ≤ order V ^ 3 / 297 + (75+allowance B (c/26400)) * order V ^ 2 := by
  have u := scales hc hc' hb
  obtain ⟨_,_,a⟩ := geometry_of_routing h hc hb u.threshold route
  exact a.upper h u K hk

theorem necessity_of_routing (h : G.Admissible) {c B : ℝ} (hc : 0 < c)
    (hc' : c ≤ 1) (hb : 0 ≤ B) (route : Routing (G.Core (c/26400)) c B)
    (K : ℝ) (hk : K = G.KE ∨ K = G.KV)
    (small : 1000000 * slack V (allowance B (c/26400)) K ≤ (c/26400) * order V ^ 3) :
    let n := order V
    let E := slack V (allowance B (c/26400)) K
    ∃ (ℓ : ℕ) (P : Fin ℓ → Tile V) (A D : Finset V) (s t : V),
      G.Layout A D s t univ P ∧
      (c/26400)*n*((A.card : ℝ)-n/3)^2 ≤ 3600*E ∧
      (c/26400)*n*((D.card : ℝ)-n/3)^2 ≤ 3600*E ∧
      n*G.loss A s ≤ 3520*E ∧ n*G.loss D t ≤ 3520*E ∧
      c * (n-A.card-D.card-4*ℓ) * n^2 ≤ 2200*E := by
  have u := scales hc hc' hb
  obtain ⟨ℓ,P,a⟩ := geometry_of_routing h hc hb u.threshold route
  exact ⟨ℓ,P,a.necessary h u K hk small⟩

end Net
end NbK
