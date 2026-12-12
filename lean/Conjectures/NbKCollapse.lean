import Conjectures.NbKDense

/-! Simple contraction of separated vertex sets. Off the marked set the
fibers are singletons; off its closed neighborhood the degrees agree. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V W ι : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype ι]
variable {G : Net V} {r : G.Regions ι}


structure Collapse (r : G.Regions ι) (W : Type*) where
  π : V → W
  ρ : W → V
  mark : ι → W
  section_eq : ∀ a, π (ρ a) = a
  fiber : ∀ x i, π x = mark i ↔ x ∈ r.A i
  singleton : ∀ x, x ∈ r.W → ρ (π x) = x

namespace Collapse
variable (f : Collapse r W)

def Z := univ.image f.mark

theorem unmarked {x : V} : f.π x ∉ f.Z ↔ x ∈ r.W := by
  have he (i : ι) : f.mark i = f.π x ↔ x ∈ r.A i := eq_comm.trans (f.fiber x i)
  simp [Z, Regions.W, r.memU, he]

theorem outside {a : W} (ha : a ∉ f.Z) : f.ρ a ∈ r.W :=
  (f.unmarked).mp (by rwa [f.section_eq])

theorem single {x : V} (hx : f.π x ∉ f.Z) : f.ρ (f.π x) = x :=
  f.singleton x (f.unmarked.mp hx)

theorem inj : Function.Injective f.ρ :=
  Function.LeftInverse.injective f.section_eq

def Adj (a b : W) := a ≠ b ∧ ∃ x y, f.π x = a ∧ f.π y = b ∧ y ∈ G.N x

def Q : Net W where
  N a := univ.filter (f.Adj a)
  sym := by
    intro a b hb
    obtain ⟨_,hne,x,y,hx,hy,he⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_univ _, Ne.symm hne, y,x,hy,hx,G.sym he⟩
  simple a := by simp [Adj]
  conn := by
    intro P a ha step b
    have hh : ∀ x, P (f.π x) := by
      refine G.conn (fun x => P (f.π x)) (f.ρ a) (by rwa [f.section_eq]) ?_
      intro x y hx hy
      by_cases he : f.π x = f.π y
      · exact he ▸ hx
      exact step _ _ hx (mem_filter.mpr ⟨mem_univ _, he, x,y,rfl,rfl,hy⟩)
    simpa only [f.section_eq] using hh (f.ρ b)

theorem adj (a b : W) : b ∈ f.Q.N a ↔ f.Adj a b := by simp [Q]

theorem proj {x y : V} (he : y ∈ G.N x) (hne : f.π x ≠ f.π y) : f.π y ∈ f.Q.N (f.π x) :=
  (f.adj _ _).mpr ⟨hne, x,y,rfl,rfl,he⟩

theorem back {a b : W} (ha : a ∉ f.Z) (hb : b ∉ f.Z) (he : b ∈ f.Q.N a) :
    f.ρ b ∈ G.N (f.ρ a) := by
  obtain ⟨_,x,y,rfl,rfl,hxy⟩ := (f.adj a b).mp he
  rwa [f.single ha, f.single hb]

def Clean (a : W) := a ∉ f.Z ∧ ∀ b ∈ f.Q.N a, b ∉ f.Z

theorem neighbor_eq {a : W} (ha : f.Clean a) :
    G.N (f.ρ a) = (f.Q.N a).image f.ρ := by
  ext y
  rw [mem_image]
  constructor
  · intro hy
    have hn : f.π (f.ρ a) ≠ f.π y := by
      rw [f.section_eq]
      intro he
      have hu := f.single (x := y) (by rw [← he]; exact ha.1)
      rw [← he] at hu
      rw [← hu] at hy
      exact G.simple _ hy
    have hq := f.proj hy hn
    rw [f.section_eq] at hq
    exact ⟨f.π y,hq,f.single (ha.2 _ hq)⟩
  · rintro ⟨b,hb,rfl⟩
    exact f.back ha.1 (ha.2 _ hb) hb

theorem degree {a : W} (ha : f.Clean a) : G.d (f.ρ a) = f.Q.d a := by
  unfold d
  rw [f.neighbor_eq ha, card_image_of_injective _ f.inj]

theorem region_count {ε : ℝ} (he : 0 < ε) (h : G.Admissible)
    (large : ∀ i, ε * order V ≤ r.prof.k i) :
    (Fintype.card ι : ℝ) ≤ 1 / ε := by
  have ht : r.prof.T ≤ order V := by
    rw [r.T_eq]; unfold order; exact_mod_cast card_le_univ _
  have hs : (∑ _ : ι, ε*order V) ≤ r.prof.T := sum_le_sum fun i _ => large i
  rw [sum_const, nsmul_eq_mul,card_univ] at hs
  rw [le_div_iff₀ he]
  apply le_of_mul_le_mul_right _ (order_pos h)
  linarith only [ht,hs]

end Collapse

namespace Regions

abbrev Nodes (r : G.Regions ι) := ι ⊕ ↥(r.W)

theorem nodes_card (r : G.Regions ι) :
    order r.Nodes = (Fintype.card ι : ℝ) + (r.W.card : ℝ) := by
  simp [Nodes,order,Fintype.card_sum]

def project (r : G.Regions ι) (x : V) : r.Nodes :=
  if h : ∃ i, x ∈ r.A i then Sum.inl h.choose else
    Sum.inr ⟨x, mem_sdiff.mpr ⟨mem_univ _,fun he => h ((r.memU x).mp he)⟩⟩

theorem project_fiber (r : G.Regions ι) (x : V) (i : ι) :
    r.project x = Sum.inl i ↔ x ∈ r.A i := by
  unfold project
  split
  next h =>
    rw [Sum.inl.injEq]
    exact ⟨fun he => he ▸ h.choose_spec, fun hx => r.unique h.choose_spec hx⟩
  next h => simp [show x ∉ r.A i from fun hi => h ⟨i,hi⟩]

theorem project_W (r : G.Regions ι) (x : ↥r.W) : r.project x.val = Sum.inr x := by
  unfold project
  split
  next h => exact ((mem_sdiff.mp x.property).2 ((r.memU x.val).mpr h)).elim
  next => rfl

def collapse (r : G.Regions ι) (large : ∀ i, ∃ x, x ∈ r.A i) : Collapse r r.Nodes where
  π := r.project
  ρ := Sum.elim (fun i => (large i).choose) Subtype.val
  mark := Sum.inl
  section_eq := by
    rintro (i|x)
    · exact (r.project_fiber _ i).mpr (large i).choose_spec
    · exact r.project_W x
  fiber := r.project_fiber
  singleton := by
    intro x hx
    have he : r.project x = Sum.inr ⟨x,hx⟩ := r.project_W ⟨x,hx⟩
    rw [he]
    rfl

end Regions
end Net
end NbK
