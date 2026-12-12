import Conjectures.NbKNecessary

/-! Constructing the dense regions. Take connected components of the
closed neighborhood of all large-degree vertices. A level-set growth
argument bounds oscillation of any edge-Lipschitz potential, without a
choice of shortest paths or of a separated net. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false


namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Net V)

def near (ε : ℝ) : Finset V :=
  univ.filter (fun x => ∃ a, ε * order V ≤ G.d a ∧ (a = x ∨ x ∈ G.N a))

theorem mem_near {ε : ℝ} {x : V} :
    x ∈ G.near ε ↔ ∃ a, ε * order V ≤ G.d a ∧ (a = x ∨ x ∈ G.N a) := by
  simp [near]

def walkIn (U : Finset V) (x y : V) :=
  ∀ P : V → Prop, P x → (∀ a ∈ U, ∀ b ∈ U, b ∈ G.N a → P a → P b) → P y

def part (U : Finset V) (x : V) : Finset V := univ.filter (G.walkIn U x)

theorem mem_part {U : Finset V} {x y : V} : y ∈ G.part U x ↔ G.walkIn U x y := by
  simp [part]

theorem part_self (U : Finset V) (x : V) : x ∈ G.part U x :=
  G.mem_part.mpr (fun _ hx _ => hx)

theorem part_sub {U : Finset V} {x : V} (hx : x ∈ U) : G.part U x ⊆ U :=
  fun _ hy => G.mem_part.mp hy (fun z => z ∈ U) hx (fun _ _ _ hz _ _ => hz)

theorem part_eq {U : Finset V} {x y : V} (hy : y ∈ G.part U x) :
    G.part U x = G.part U y := by
  have rev : G.walkIn U y x := by
    intro P hp step
    by_contra hn
    exact G.mem_part.mp hy (fun z => ¬P z) hn
      (fun a ha b hb he hna hpb => hna (step b hb a ha (G.sym he) hpb)) hp
  ext z
  rw [mem_part,mem_part]
  exact ⟨fun h P hp st => h P (rev P hp st) st,
    fun h P hp st => h P (G.mem_part.mp hy P hp st) st⟩

theorem part_adj {U : Finset V} {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (he : y ∈ G.N x) : G.part U x = G.part U y :=
  G.part_eq (G.mem_part.mpr (fun _ hp st => st x hx y hy he hp))

def sections (U : Finset V) := U.image (G.part U)

theorem section_spec {U : Finset V} (i : ↥(G.sections U)) :
    i.val.Nonempty ∧ i.val ⊆ U ∧ ∀ x ∈ i.val, i.val = G.part U x := by
  obtain ⟨x,hx,he⟩ := mem_image.mp i.property
  rw [← he]
  exact ⟨⟨x,G.part_self _ _⟩, G.part_sub hx, fun _ hy => G.part_eq hy⟩

def regions (U : Finset V) : G.Regions ↥(G.sections U) where
  A := fun i => i.val
  apart := by
    intro i j hij
    exact disjoint_left.mpr fun x hx hx' => hij (Subtype.ext
      (((G.section_spec i).2.2 x hx).trans ((G.section_spec j).2.2 x hx').symm))
  separate := by
    intro i j hij x hx y hy hxy
    have e := G.part_adj ((G.section_spec i).2.1 hx) ((G.section_spec j).2.1 hy) hxy
    exact hij (Subtype.ext (((G.section_spec i).2.2 x hx).trans
      (e.trans ((G.section_spec j).2.2 y hy).symm)))

theorem regions_U (U : Finset V) : (G.regions U).U = U := by
  ext x
  rw [Regions.memU]
  constructor
  · rintro ⟨i,hi⟩
    exact (G.section_spec i).2.1 hi
  · intro hx
    exact ⟨⟨G.part U x,mem_image.mpr ⟨x,hx,rfl⟩⟩,G.part_self _ _⟩

abbrev dense (ε : ℝ) := G.regions (G.near ε)

theorem dense_low (ε : ℝ) (x : V) (hx : x ∈ (G.dense ε).W) : G.d x ≤ ε*order V := by
  have hn := (mem_sdiff.mp hx).2
  rw [dense, regions_U] at hn
  by_contra! h
  exact hn (G.mem_near.mpr ⟨x,h.le,Or.inl rfl⟩)

theorem dense_large (ε : ℝ) (i : ↥(G.sections (G.near ε))) :
    ε * order V ≤ (G.dense ε).prof.k i := by
  obtain ⟨⟨x,hx⟩,sub,eq⟩ := G.section_spec i
  have hn := sub hx
  obtain ⟨a,ha,hadj⟩ := G.mem_near.mp hn
  have hn' : a ∈ G.near ε := G.mem_near.mpr ⟨a,ha,Or.inl rfl⟩
  have he : i.val = G.part (G.near ε) a := by
    rw [eq x hx]
    rcases hadj with rfl | e
    · rfl
    · exact (G.part_adj hn' hn e).symm
  have hs : G.N a ⊆ i.val := by
    intro y hy
    have hy' : y ∈ G.near ε := G.mem_near.mpr ⟨a,ha,Or.inr hy⟩
    rw [he,G.part_adj hn' hy' hy]
    exact G.part_self _ _
  apply ha.trans
  change ((G.N a).card : ℝ) ≤ i.val.card
  exact_mod_cast card_le_card hs

/-- Greedy growth in the value space: jumping by >24 and ≤30
captures a disjoint neighborhood of at least ε n new vertices. -/
theorem oscillation {ε : ℝ} (h : G.Admissible) (he : 0 < ε) (f : V → ℝ)
    (lip : ∀ a b, b ∈ G.N a → f b ≤ f a + 6)
    (s t : V) (hs : s ∈ G.near ε) (hw : G.walkIn (G.near ε) s t) :
    f t - f s ≤ 30/ε + 24 := by
  let L (x : V) := univ.filter (fun y => f y ≤ f x + 12)
  let B (x : V) := (f x - f s) * (ε*order V) ≤ 30*((L x).card : ℝ)
  let A := (G.near ε).filter B
  have sm : s ∈ A := mem_filter.mpr ⟨hs, by
    unfold B; rw [sub_self,zero_mul]; exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)⟩
  obtain ⟨x,hx,maximal⟩ := A.exists_max_image (fun x => (L x).card) ⟨s,sm⟩
  have bx : (f x - f s) * (ε*order V) ≤ 30*((L x).card : ℝ) := (mem_filter.mp hx).2
  have hn := order_pos h
  have hp := mul_pos he hn
  have bound : f x - f s ≤ 30/ε := by
    apply (le_div_iff₀ he).mpr
    apply le_of_mul_le_mul_right _ hn
    have hc : ((L x).card : ℝ) ≤ order V := by unfold order; exact_mod_cast card_le_univ _
    linarith only [bx,hc]
  by_cases le : f t ≤ f x+24
  · linarith
  have ex : ∃ z ∈ G.near ε, f x + 24 < f z ∧ f z ≤ f x+30 := by
    by_contra! hno
    have xs : f s ≤ f x+24 := by
      by_contra! high
      have sub : insert s (L x) ⊆ L s := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
        · exact mem_filter.mpr ⟨mem_univ _, by linarith [(mem_filter.mp hz).2]⟩
      have ns : s ∉ L x := fun hz => by linarith [(mem_filter.mp hz).2]
      have hc := card_le_card sub
      rw [card_insert_of_notMem ns] at hc
      have hmax := maximal s sm
      omega
    apply le
    refine hw (fun z => f z ≤ f x+24) xs ?_
    intro a _ b hb hab ha
    by_contra! hbig
    linarith only [hno b hb hbig, ha, lip a b hab]
  obtain ⟨z,hz,hlo,hhi⟩ := ex
  obtain ⟨a,ha,hadj⟩ := G.mem_near.mp hz
  have hill : f a ≤ f z + 6 ∧ f z ≤ f a + 6 := by
    rcases hadj with rfl | hadj
    · constructor <;> linarith
    · exact ⟨lip _ _ (G.sym hadj), lip _ _ hadj⟩
  have dis : Disjoint (L x) (G.N a) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    linarith only [(mem_filter.mp hy).2, hlo, hill.2, lip _ _ (G.sym hy')]
  have sub : L x ∪ G.N a ⊆ L z := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hy with hy | hy
    · linarith only [(mem_filter.mp hy).2, hlo]
    · linarith only [hill.1, lip _ _ hy]
  have hc := card_le_card sub
  rw [card_union_of_disjoint dis] at hc
  have hc' : ((L x).card : ℝ) + G.d a ≤ (L z).card := by unfold d; exact_mod_cast hc
  have bz : B z := by
    unfold B
    linarith only [bx, ha, hc', mul_le_mul_of_nonneg_right hhi hp.le]
  have hmax : ((L z).card : ℝ) ≤ (L x).card := by
    exact_mod_cast maximal z (mem_filter.mpr ⟨hz,bz⟩)
  linarith only [hmax, hc', ha, hp]

theorem unit_lip (h : G.Admissible) {s t : V} {J : V → V → ℝ} {v : V → ℝ}
    (e : G.Electrical J v (unitSupply s t)) (x y : V) (hy : y ∈ G.N x) : v y ≤ v x + 6 := by
  have le : G.r x y ≤ 1 := by unfold r; linarith [(inv_bounds h x).1, (inv_bounds h y).1]
  have hu : -6 ≤ J x y := by
    have hh := (abs_le.mp (e.bound h x y hy)).1
    linarith [unit_abs s t]
  linarith only [mul_le_mul_of_nonneg_left hu (rn h x y), le, e.ohm x y hy]

theorem dense_within (h : G.Admissible) {ε : ℝ} (he : 0 < ε)
    (i : ↥(G.sections (G.near ε))) (x : V) (hx : x ∈ (G.dense ε).A i)
    (y : V) (hy : y ∈ (G.dense ε).A i) : G.R x y ≤ 30/ε + 24 := by
  obtain ⟨J,v,e⟩ := solveUnit h x y
  obtain ⟨_,sub,eq⟩ := G.section_spec i
  have walk : G.walkIn (G.near ε) y x := by
    rw [← G.mem_part, ← eq y hy]
    exact hx
  rw [e.drop h]
  exact G.oscillation h he v (G.unit_lip h e) y x (sub hy) walk

end Net
end NbK
