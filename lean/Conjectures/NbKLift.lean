import Conjectures.NbKCollapse

/-! Lift actual separating cliques through a simple contraction.
Excluding marked vertices from the two exterior endpoints prevents
a collapsed bundle of parallel edges from masquerading as a bridge. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V W ι : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype ι]
variable {G : Net V} {r : G.Regions ι}


def Tile.map (p : Tile W) (g : W → V) : Tile V :=
  ⟨g p.a, g p.b, g p.u, g p.v, g p.l, g p.r⟩

theorem Tile.body_map (p : Tile W) (g : W → V) :
    (p.map g).body = p.body.image g := by simp [Tile.body, Tile.map]

def Tile.Avoid (p : Tile W) (Z : Finset W) :=
  Disjoint p.body Z ∧ p.l ∉ Z ∧ p.r ∉ Z

namespace Collapse
variable (f : Collapse r W)

theorem liftBridge {x y : V} {a b : W} (ha : a ∉ f.Z) (hb : b ∉ f.Z)
    (bridge : f.Q.Bridge (f.π x) (f.π y) a b) :
    G.Bridge x y (f.ρ a) (f.ρ b) := by
  obtain ⟨he,p,hx,hy,hpa,hpb,hv,hcross⟩ := bridge
  refine ⟨f.back ha hb he, fun x => p (f.π x), hx,hy, ?_, ?_,fun z => hv _,?_⟩
  · simp only [f.section_eq, hpa]
  · simp only [f.section_eq, hpb]
  intro s t ht hn
  have hp := f.proj ht (show f.π s ≠ f.π t from fun e => hn (congrArg p e))
  rcases hcross _ _ hp hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨(f.single ha).symm,(f.single hb).symm⟩
  · exact Or.inr ⟨(f.single hb).symm,(f.single ha).symm⟩

theorem clean_tile {p : Tile W} {s t : W} (hg : f.Q.Good s t p) (hz : p.Avoid f.Z)
    {a : W} (ha : a ∈ p.body) : f.Clean a := by
  have hu : ∀ x ∈ p.body, x ∉ f.Z := fun _ hx => disjoint_left.mp hz.1 hx
  refine ⟨hu a ha,fun b hb => ?_⟩
  have hr : b = p.l ∨ b = p.r ∨ b ∈ p.body := by
    simp only [Tile.body,mem_insert,mem_singleton] at ha ⊢
    rcases ha with rfl|rfl|rfl|rfl <;>
      simp only [hg.na,hg.nb,hg.nu,hg.nv,mem_insert,mem_singleton] at hb <;> tauto
  rcases hr with rfl|rfl|hr
  · exact hz.2.1
  · exact hz.2.2
  · exact hu b hr

theorem liftGood {p : Tile W} {x y : V} (hg : f.Q.Good (f.π x) (f.π y) p)
    (hz : p.Avoid f.Z) : G.Good x y (p.map f.ρ) := by
  have ha := f.clean_tile hg hz (a := p.a) (by simp [Tile.body])
  have hb := f.clean_tile hg hz (a := p.b) (by simp [Tile.body])
  have hu := f.clean_tile hg hz (a := p.u) (by simp [Tile.body])
  have hv := f.clean_tile hg hz (a := p.v) (by simp [Tile.body])
  refine ⟨f.inj.ne hg.ab,f.inj.ne hg.au,f.inj.ne hg.av,f.inj.ne hg.bu,f.inj.ne hg.bv,
    f.inj.ne hg.uv,?_,?_,?_,?_,?_,?_, f.liftBridge hz.2.1 ha.1 hg.left,
    f.liftBridge hb.1 hz.2.2 hg.right⟩
  · rw [Tile.body_map]
    intro h
    obtain ⟨z,hz',he⟩ := mem_image.mp h
    have eq : z = p.l := f.inj he
    exact hg.lo (eq ▸ hz')
  · rw [Tile.body_map]
    intro h
    obtain ⟨z,hz',he⟩ := mem_image.mp h
    have eq : z = p.r := f.inj he
    exact hg.ro (eq ▸ hz')
  · simp [Tile.map, f.neighbor_eq ha, hg.na]
  · simp [Tile.map, f.neighbor_eq hb, hg.nb]
  · simp [Tile.map, f.neighbor_eq hu, hg.nu]
  · simp [Tile.map, f.neighbor_eq hv, hg.nv]

theorem liftOutside {p : Tile W} (hz : p.Avoid f.Z) : (p.map f.ρ).body ⊆ r.W := by
  rw [Tile.body_map]
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact f.outside (disjoint_left.mp hz.1 ha)

theorem liftApart {p q : Tile W} (hd : Disjoint p.body q.body) :
    Disjoint (p.map f.ρ).body (q.map f.ρ).body := by
  rw [Tile.body_map,Tile.body_map,disjoint_left]
  intro x hx hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,he⟩ := mem_image.mp hy
  exact disjoint_left.mp hd ha (f.inj he ▸ hb)

end Collapse
end Net
end NbK
