import Conjectures.TuzaFive.Count

/-! ## Passing to a critical subgraph -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D : Ed V} {S T U : Finset V}

def active (G : Ed V) := univ.filter (fun v => (nb G v).Nonempty)

@[simp] theorem mem_active {v : V} : v ∈ active G ↔ (nb G v).Nonempty := by
  simp [active]

theorem active_on (G : Ed V) : On G (active G) := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    exact mk_sym.mpr ⟨mem_active.mpr ⟨y,mem_nb.mpr he⟩,mem_active.mpr ⟨x,mem_nb.mpr (rev he)⟩⟩

theorem Critical.large (p : Critical G) : 6 ≤ #(active G) := by
  have n : 0 < #G := by
    have := p.bad
    have : cv G ≤ #G := cover (fun _ _ _ a _ _ => .inl a)
    omega
  obtain ⟨x,y,h⟩ := edge_of_pos n
  have a := active_on G
  have d := p.degree (show (nb G x).Nonempty from ⟨_,mem_nb.mpr h⟩)
  have ss : insert x (nb G x) ⊆ active G :=
    insert_subset (a.ends h).1 (fun _ m => (a.ends (mem_nb.mp m)).2)
  have := card_le_card ss
  rw [card_insert_of_notMem (p.simple.out x)] at this
  omega

theorem Critical.partition (p : Critical G) {s : Finset V}
    (k : #s ≤ 5) (b : Two (J G (univ \ s))) :
    ∃ S T, Split G S T ∧ Two (J G T) ∧ #(active G) = 5 + #T := by
  let R := s ∩ active G
  have a : R ⊆ active G := inter_subset_right
  have t : #R ≤ 5 := (card_le_card inter_subset_left).trans k
  have h := p.large
  have size := card_sdiff_add_card_eq_card a
  obtain ⟨Y,y,cy⟩ := le_card_iff_exists_subset_card.mp (show 5 - #R ≤ #(active G \ R) by omega)
  let S := Y ∪ R
  let T := active G \ S
  have sub : S ⊆ active G := union_subset (y.trans sdiff_subset) a
  have five : #S = 5 := by
    have d : Disjoint Y R := disjoint_left.mpr fun _ m => (mem_sdiff.mp (y m)).2
    unfold S; rw [card_union_of_disjoint d]
    omega
  have st : T ⊆ univ \ s := by
    intro i hi
    obtain ⟨ia,is'⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun j => is' (mem_union_right _ (mem_inter.mpr ⟨j,ia⟩))⟩
  have eq : S ∪ T = active G := (union_comm _ _).trans (sdiff_union_of_subset sub)
  refine ⟨S,T,⟨p,five,by rw [eq]; exact active_on _,disjoint_left.mpr
    (fun _ h k => (mem_sdiff.mp k).2 h),fun _ h => mem_active.mp (mem_sdiff.mp h).1⟩,?_,?_⟩
  · obtain ⟨c,hc⟩ := b
    refine ⟨c,fun x y k => ?_⟩
    obtain ⟨e,i,j⟩ := mem_J.mp k
    exact hc _ _ (mem_J.mpr ⟨e,st i,st j⟩)
  have := card_sdiff_add_card_eq_card sub
  unfold T
  omega

theorem Critical.bound (p : Critical G) {s : Finset V}
    (k : #s ≤ 5) (b : Two (J G (univ \ s))) :
    #(active G) ≤ 11 := by
  obtain ⟨S,T,hs,ht,n⟩ := p.partition k b
  have : ¬7 ≤ #T := hs.maxfive ht
  omega

theorem critical_sub (s : Simple G) (bad : 2 * pk G < cv G) :
    ∃ D ⊆ G, Critical D := by
  let F := G.powerset.filter (fun D => 2 * pk D < cv D)
  obtain ⟨D,h,m⟩ := exists_min_image F card
    ⟨G,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),bad⟩⟩
  obtain ⟨sub,b⟩ := mem_filter.mp h
  have a := mem_powerset.mp sub
  refine ⟨D,a,s.mono a,b,?_⟩
  intro H hh
  by_contra! h'
  exact (card_lt_card hh).not_ge (m _ (mem_filter.mpr ⟨mem_powerset.mpr (hh.1.trans a),h'⟩))

def Bipartizer (G : SimpleGraph V) (s : Finset V) :=
  ∃ c : V → Bool, ∀ x y, x ∉ s → y ∉ s → G.Adj x y → c x ≠ c y

theorem witness (G : SimpleGraph V) {s : Finset V} (hs : Bipartizer G s)
    (bad : 2 * tuzaNu G < tuzaTau G) :
    ∃ D ⊆ graphEdges G, Critical D ∧ Two (J D (univ \ s)) := by
  have simple : Simple (graphEdges G) := by
    intro x h
    exact G.loopless.irrefl x (mem_graphEdges.mp h)
  obtain ⟨D,sub,p⟩ := critical_sub simple bad
  obtain ⟨c,hc⟩ := hs
  refine ⟨D,sub,p,c,?_⟩
  intro x y e
  obtain ⟨g,i,j⟩ := mem_J.mp e
  exact hc x y (mem_sdiff.mp i).2 (mem_sdiff.mp j).2 (mem_graphEdges.mp (sub g))
end
end TuzaFive
