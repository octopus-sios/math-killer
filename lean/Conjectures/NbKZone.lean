import Conjectures.NbKPole

/-! A recursive two-terminal decomposition, using subsets of the original
vertex type. A terminal cut inside an interval extends to a global cut
with no new crossing edges. This is what makes the tiles actual bridges. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}
variable {s t a b x y : V} {S X Y : Finset V}

namespace Block

def Cross (G : Net V) (X Y : Finset V) (u v : V) :=
  u ∈ X ∧ v ∈ Y ∧ v ∈ G.N u

def onlyOut (G : Net V) (S : Finset V) (a y : V) :=
  y ∈ G.N a ∧ y ∉ S ∧ ∀ z ∈ G.N a, z ∉ S → z = y

structure Zone (G : Net V) (s t : V) (S : Finset V) (a b : V) : Prop where
  start : a ∈ S
  stop : b ∈ S
  ne : a ≠ b
  reach : G.walkIn S a b
  inside : ∀ z ∈ S, z ≠ a → z ≠ b → G.N z ⊆ S
  left : ∀ y, onlyOut G S a y → G.Bridge s t y a
  right : ∀ y, onlyOut G S b y → G.Bridge s t b y
  lift : ∀ X ⊆ S, a ∈ X → b ∉ X →
    ∃ U : Finset V, s ∈ U ∧ t ∉ U ∧
      ∀ u v, Cross G U (univ \ U) u v → Cross G X (S \ X) u v

theorem root_zone (h : s ≠ t) : Zone G s t univ s t := by
  refine ⟨mem_univ _,mem_univ _,h,?_,fun _ _ _ _ => subset_univ _,?_,?_,?_⟩
  · intro P hp step
    exact G.conn P s hp (fun x y hx hy => step x (mem_univ _) y (mem_univ _) hy hx) t
  · exact fun _ hh => (hh.2.1 (mem_univ _)).elim
  · exact fun _ hh => (hh.2.1 (mem_univ _)).elim
  · exact fun X _ hs ht => ⟨X,hs,ht,fun _ _ h => h⟩

theorem Zone.flip (h : Zone G s t S a b) : Zone G t s S b a := by
  refine ⟨h.stop,h.start,h.ne.symm,?_,fun z hz h1 h2 => h.inside z hz h2 h1,
    fun y hy => (h.right y hy).reverse,fun y hy => (h.left y hy).reverse,?_⟩
  · intro P hb step
    by_contra hn
    exact h.reach (fun z => ¬ P z) hn
      (fun u hu v hv e hp hv' => hp (step v hv u hu (G.sym e) hv')) hb
  · intro X sub hb ha
    obtain ⟨U,hs,ht,hh⟩ := h.lift (S \ X) sdiff_subset (mem_sdiff.mpr ⟨h.start,ha⟩)
      (fun hm => (mem_sdiff.mp hm).2 hb)
    refine ⟨univ \ U,mem_sdiff.mpr ⟨mem_univ _,ht⟩,fun hm => (mem_sdiff.mp hm).2 hs,?_⟩
    rintro u v ⟨hu,hv,he⟩
    have hv' : v ∈ U := by simpa using hv
    obtain ⟨l,r,_⟩ := hh v u ⟨hv',hu,G.sym he⟩
    have hx : u ∈ X := Classical.byContradiction fun hn =>
      (mem_sdiff.mp r).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp r).1,hn⟩)
    exact ⟨hx,l,he⟩

theorem bridge_cut {U : Finset V} (hs : s ∈ U) (ht : t ∉ U)
    (all : ∀ u v, Cross G U (univ \ U) u v → u = a ∧ v = b) :
    G.Bridge s t a b := by
  have ex : ∃ u v, Cross G U (univ \ U) u v := by
    by_contra hno
    exact ht (G.conn (fun u => u ∈ U) s hs (fun u v hu e =>
      Classical.byContradiction fun hn => hno ⟨u,v,hu,mem_sdiff.mpr ⟨mem_univ _,hn⟩,e⟩) t)
  obtain ⟨u,v,he⟩ := ex
  obtain ⟨rfl,rfl⟩ := all u v he
  refine ⟨he.2.2,fun x => if x ∈ U then 1 else 0, by simp [hs],by simp [ht],
    by simp [he.1],by simp [(mem_sdiff.mp he.2.1).2],?_,?_⟩
  · intro z; by_cases hz : z ∈ U <;> simp [hz]
  intro i j hj ne
  by_cases hi : i ∈ U
  · have hn : j ∉ U := fun h => ne (by simp [hi,h])
    exact Or.inl (all _ _ ⟨hi,mem_sdiff.mpr ⟨mem_univ _,hn⟩,hj⟩)
  · have hm : j ∈ U := Classical.byContradiction fun hn => ne (by simp [hi,hn])
    exact Or.inr (all _ _ ⟨hm,mem_sdiff.mpr ⟨mem_univ _,hi⟩,G.sym hj⟩).symm

/-- Binary series composition at x, with no cross edges. -/
structure Split (G : Net V) (S : Finset V) (a b x : V) (X Y : Finset V) : Prop where
  ax : a ∈ X
  by' : b ∈ Y
  an : a ≠ x
  bn : b ≠ x
  union : X ∪ Y = S
  inter : X ∩ Y = {x}
  noCross : ∀ u ∈ X, ∀ v ∈ Y, v ∈ G.N u → u = x ∨ v = x

namespace Split
variable (d : Split G S a b x X Y)

theorem flip (d : Split G S a b x X Y) : Split G S b a x Y X :=
  ⟨d.by',d.ax,d.bn,d.an,(union_comm _ _).trans d.union,(inter_comm _ _).trans d.inter,
    fun u hu v hv e => (d.noCross v hv u hu (G.sym e)).symm⟩

include d
theorem sub : X ⊆ S := by rw [← d.union]; exact subset_union_left
theorem mem : x ∈ X := (mem_inter.mp (show x ∈ X ∩ Y by rw [d.inter]; simp)).1
theorem only {z : V} (hx : z ∈ X) (hy : z ∈ Y) : z = x :=
  mem_singleton.mp (show z ∈ ({x} : Finset V) by rw [← d.inter]; exact mem_inter.mpr ⟨hx,hy⟩)
theorem out : b ∉ X := fun hb => d.bn (d.only hb d.by')
theorem smaller : X.card < S.card := card_lt_card ⟨d.sub, fun h => d.out (h (d.flip.sub d.by'))⟩

theorem keep {z w : V} (hz : z ∈ X) (hn : z ≠ x) (hw : w ∈ S)
    (he : w ∈ G.N z) : w ∈ X := by
  rw [← d.union] at hw
  rcases mem_union.mp hw with hx|hy
  · exact hx
  · rw [(d.noCross z hz w hy he).resolve_left hn]; exact d.mem

theorem zone (h : Zone G s t S a b) : Zone G s t X a x := by
  refine ⟨d.ax,d.mem,d.an,?_,?_,?_,?_,?_⟩
  · intro P hp step
    by_contra hn
    have hb := h.reach (fun z => z ∈ X ∧ P z) ⟨d.ax,hp⟩ (by
      rintro u _ v hv he ⟨hu,hpu⟩
      have hm := d.keep hu (fun e => hn (e ▸ hpu)) hv he
      exact ⟨hm,step _ hu _ hm he hpu⟩)
    exact d.out hb.1
  · intro z hz hza hzx w hw
    exact d.keep hz hzx (h.inside z (d.sub hz) hza (fun e => d.out (e ▸ hz)) hw) hw
  · rintro y ⟨hy,hn,hu⟩
    exact h.left y ⟨hy,fun hm => hn (d.keep d.ax d.an hm hy),
      fun z he hz => hu z he (fun hm => hz (d.sub hm))⟩
  · rintro y ⟨hy,hn,hu⟩
    obtain ⟨U,hs,ht,hl⟩ := h.lift X d.sub d.ax d.out
    refine bridge_cut hs ht ?_
    intro u v he
    obtain ⟨hx,hv,e⟩ := hl u v he
    obtain ⟨hm,hnv⟩ := mem_sdiff.mp hv
    have eq : u = x := Classical.byContradiction fun hne => hnv (d.keep hx hne hm e)
    subst u
    exact ⟨rfl,hu v e hnv⟩
  · intro D sub ha hx
    obtain ⟨U,hs,ht,hl⟩ := h.lift D (sub.trans d.sub) ha (fun h => d.out (sub h))
    refine ⟨U,hs,ht,?_⟩
    intro u v he
    obtain ⟨hu,hv,e⟩ := hl u v he
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    exact ⟨hu,mem_sdiff.mpr ⟨d.keep (sub hu) (fun eq => hx (eq ▸ hu)) hm e,hn⟩,e⟩

end Split
end Block
end Net
end NbK
