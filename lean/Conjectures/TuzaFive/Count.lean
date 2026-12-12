import Conjectures.TuzaFive.Hub

/-! ## Counting degree-four vertices by side -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

theorem side (_d : On D T) (g : ∀ i j, s(i,j) ∈ D → (i ∈ U ↔ j ∉ U)) (_u : U ⊆ T) :
    #D = ∑ i ∈ U, q D i := by
  have eq : U.biUnion (hub D) = D := by
    refine Subset.antisymm (biUnion_subset.mpr (fun i _ => hub_sub _ _)) ?_
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      by_cases h : a ∈ U
      · exact mem_biUnion.mpr ⟨_,h,hub_iff.mpr ⟨he,.inl rfl⟩⟩
      have := g a b he
      exact mem_biUnion.mpr ⟨b,by tauto,hub_iff.mpr ⟨he,.inr rfl⟩⟩
  have dj : (U : Set V).PairwiseDisjoint (hub D) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro e ei ej
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ab,p⟩ := hub_iff.mp ei
      have h := g _ _ ab
      have t := (hub_iff.mp ej).2
      simp only [mem_coe] at hi hj
      grind only
  exact (congrArg card eq).symm.trans <| (card_biUnion dj).trans (sum_congr rfl fun i _ => hub_card D i)

theorem side_bounds (d : On D T) (g : ∀ i j, s(i,j) ∈ D → (i ∈ U ↔ j ∉ U))
    (u : U ⊆ T) {k : ℕ} (h : ∀ i ∈ T, k ≤ q D i) :
    #U * k ≤ #D ∧ (#T - #U) * k ≤ #D := by
  have lower (A : Finset V) (a : A ⊆ T) (eq : #D = ∑ i ∈ A, q D i) : #A * k ≤ #D := by
    rw [eq,← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun i p => h i (a p))
  refine ⟨lower _ u (side d g u),?_⟩
  rw [← card_sdiff_of_subset u]
  apply lower _ sdiff_subset
  apply side d _ sdiff_subset
  intro i j ij
  have := g i j ij
  simp [(d.ends ij).1,(d.ends ij).2]
  tauto

theorem side_high (d : On D T) (g : ∀ i j, s(i,j) ∈ D → (i ∈ U ↔ j ∉ U))
    (u : U ⊆ T) (h : ∀ i ∈ T, 2 ≤ q D i) (hx : x ∈ U) (x4 : q D x = 4) :
    #U * 2 + 2 ≤ #D ∧ 4 ≤ #T - #U := by
  constructor
  · have a := side d g u
    rw [← add_sum_erase _ _ hx,x4] at a
    have low : ∑ _ ∈ U.erase x, 2 ≤ ∑ i ∈ U.erase x, q D i :=
      sum_le_sum (fun i p => h i (u (mem_erase.mp p).2))
    rw [sum_const,card_erase_of_mem hx,smul_eq_mul] at low
    omega
  rw [← card_sdiff_of_subset u,← x4]
  apply card_le_card
  intro i p
  have e := mem_nb.mp p
  exact mem_sdiff.mpr ⟨(d.ends e).2,(g x i e).mp hx⟩

theorem ex_side (d : On D T) (b : Two D) (x : V) :
    ∃ U ⊆ T, (x ∈ T → x ∈ U) ∧ ∀ i j, s(i,j) ∈ D → (i ∈ U ↔ j ∉ U) := by
  obtain ⟨c,hc⟩ := b
  refine ⟨T.filter (fun y => c x = c y),filter_subset _ _,fun h => mem_filter.mpr ⟨h,rfl⟩,?_⟩
  intro i j e
  have k := hc i j e
  simp [(d.ends e).1,(d.ends e).2]
  clear hc
  cases a : c i <;> cases b : c j <;> cases t : c x <;> grind only

theorem unique_high (d : On D T) (b : Two D) (h : ∀ i ∈ T, 2 ≤ q D i)
    (n : #D ≤ 9) (t : 7 ≤ #T) (hx : x ∈ T) (x4 : q D x = 4) :
    8 ≤ #D ∧ ∀ y, q D y = 4 → y = x := by
  obtain ⟨U,u,p,g⟩ := ex_side d b x
  have a := p hx
  obtain ⟨l,r⟩ := side_high d g u h a x4
  have low := side_bounds d g u h
  refine ⟨by omega,?_⟩
  intro y y4
  by_contra ne
  by_cases hy : y ∈ U
  · have m := side d g u
    have j := mem_erase.mpr ⟨ne,hy⟩
    rw [← add_sum_erase _ _ a,← add_sum_erase _ _ j,x4,y4] at m
    have lower : ∑ _ ∈ (U.erase x).erase y, 2 ≤ ∑ i ∈ (U.erase x).erase y, q D i :=
      sum_le_sum (fun i q => h i (u (mem_erase.mp (mem_erase.mp q).2).2))
    rw [sum_const,card_erase_of_mem j,card_erase_of_mem a,smul_eq_mul] at lower
    omega
  have gy : ∀ i j, s(i,j) ∈ D → (i ∈ T \ U ↔ j ∉ T \ U) := by
    intro i j ij
    have := g i j ij
    simp [(d.ends ij).1,(d.ends ij).2]
    tauto
  have yt : y ∈ T := by
    by_contra out
    have := q_zero d out
    omega
  have := (side_high d gy sdiff_subset h (mem_sdiff.mpr ⟨yt,hy⟩) y4).1
  rw [card_sdiff_of_subset u] at this
  omega

theorem Split.maxfive (p : Split G S T) (b : Two (J G T))
    (t : 7 ≤ #T) : False := by
  let D := J G T
  have onD : On D T := inside_on _ _
  have f : ∀ i ∈ T, 1 ≤ q D i := by
    intro i hi
    by_contra! h
    have := p.few (p.isolate b hi (by exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)))
    omega
  have lo : 4 ≤ #D := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #T by omega)
    obtain ⟨U,u,_,g⟩ := ex_side onD b i
    have := side_bounds onD g u f
    omega
  have h : ∀ i ∈ T, 2 ≤ q D i := by
    intro i hi
    have := f i hi
    by_contra! lt
    exact p.noLeaf b lo hi (show q D i = 1 by omega)
  by_cases sm : MaxD D 3
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #T by omega)
    obtain ⟨U,u,_,g⟩ := ex_side onD b i
    have := side_bounds onD g u h
    obtain ⟨f,c⟩ := p.color b (Subset.refl _) sm
    have lim : 2 * #D < #D + 6 := p.limit (Subset.refl _) c
    omega
  unfold MaxD at sm
  push Not at sm
  obtain ⟨x,hx⟩ := sm
  have xt : x ∈ T := by
    by_contra o
    have := q_zero onD o
    omega
  have x4 : q D x = 4 := le_antisymm (p.four b x) hx
  obtain ⟨n,k⟩ := unique_high onD b h (p.nine b) t xt x4
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(nb D x) from lt_of_lt_of_le (by decide : 0 < 3) hx.le)
  let F := D.erase s(x,y)
  have sub : F ⊆ D := erase_subset _ _
  have sm : MaxD F 3 := by
    intro i
    have a : nb F i ⊆ nb D i := fun _ h => mem_nb.mpr (sub (mem_nb.mp h))
    have step : q F i ≤ q D i := card_le_card a
    have m : q D i ≤ 4 := p.four b i
    by_cases w : q D i = 4
    · have eq := k _ w
      subst i
      have st : nb F x ⊂ nb D x := ⟨a,fun e => notMem_erase _ _ (mem_nb.mp (e hy))⟩
      have lt : q F x < q D x := card_lt_card st
      omega
    omega
  obtain ⟨f,c⟩ := p.color b sub sm
  have lim : 2 * #F < #D + 6 := p.limit sub c
  have eq : #F + 1 = #D := card_erase_add_one (mem_nb.mp hy)
  omega
end
end TuzaFive

