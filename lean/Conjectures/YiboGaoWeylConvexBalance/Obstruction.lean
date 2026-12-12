import Conjectures.YiboGaoWeylConvexBalance.Rectangle
import Conjectures.YiboGaoWeylConvexBalance.Factors
import Conjectures.YiboGaoWeylConvexBalance.FiniteRank

namespace YiboGaoWeylConvexBalance.Cuts

/-! A counterexample must already occur in a large classical
diagram. The small-rank cases here need no assumption on bonds. -/

open Finset Diagram

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma commuting_pair [Finite W] [Fintype B] (cs : CoxeterSystem M W)
    (S : Finset B) (h : 3 ≤ S.card) : ∃ i ∈ S, ∃ j ∈ S, M i j = 2 := by
  classical
  obtain ⟨q⟩ := hasBudget cs
  obtain ⟨x,hx,low⟩ := exists_min_image S q.x (card_pos.mp (by omega))
  have p := card_erase_add_one hx
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (S.erase x).card by omega)
  have r := card_erase_add_one hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((S.erase x).erase i).card by omega)
  obtain ⟨ji,g⟩ := mem_erase.mp hj
  obtain ⟨jx,jS⟩ := mem_erase.mp g
  obtain ⟨ix,iS⟩ := mem_erase.mp hi
  by_cases a : M x i = 2
  · exact ⟨x,hx,i,iS,a⟩
  by_cases b : M x j = 2
  · exact ⟨x,hx,j,jS,b⟩
  exact False.elim (ji (q.parent ((low j jS).trans (q.base ⟨Ne.symm jx,b⟩))
    ((low i iS).trans (q.base ⟨Ne.symm ix,a⟩))))

theorem finite_rank_bound [Finite W] [Fintype B] (cs : CoxeterSystem M W)
    {C : Finset W} (cv : Cuts.Convex cs C) (hn : 1 < C.card) {k : ℕ}
    (hk : 3 ≤ k) (rk : Fintype.card B ≤ k) : AtLeast cs C k := by
  apply rank_bound cs cv hn rk
  intro eq
  obtain ⟨i,_,j,_,e⟩ := commuting_pair cs univ (by rw [card_univ,eq]; exact hk)
  exact ⟨i,j,e⟩

noncomputable section
open Classical

def active [Fintype B] (cs : CoxeterSystem M W) (C : Finset W) (x : W) : Finset B :=
  univ.filter fun i => (sector cs C x i).Nonempty

theorem many_active [Finite W] [Fintype B] (cs : CoxeterSystem M W)
    {C : Finset W} (cv : Cuts.Convex cs C) (hn : 1 < C.card) {x : W} (hx : x ∈ C)
    (small : ∀ i, 2 * (sector cs C x i).card ≤ C.card)
    {k : ℕ} (hk : 3 ≤ k) (bad : ¬AtLeast cs C k) : k < (active cs C x).card := by
  by_contra! h
  apply bad
  refine rank_bound_at cs cv hn hx small (active cs C x) ?_ h ?_
  · intro y hy n
    obtain ⟨i,hi⟩ := covers cs n
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,y,mem_filter.mpr ⟨hy,hi⟩⟩,hi⟩
  · intro eq
    exact commuting_pair cs _ (by omega)

def Bad {n : ℕ} (L : CoxeterMatrix (Fin n)) (k : ℕ) : Prop :=
  Finite L.Group ∧ ∃ C : Finset L.Group, Cuts.Convex L.toCoxeterSystem C ∧ 1 < C.card ∧
    ¬AtLeast L.toCoxeterSystem C k

lemma bad_rank {n k : ℕ} {L : CoxeterMatrix (Fin n)} (bad : Bad L k) (hk : 3 ≤ k) :
    k < n := by
  obtain ⟨fin,C,cv,hn,fail⟩ := bad
  by_contra! low
  exact fail (finite_rank_bound L.toCoxeterSystem cv hn hk (by simpa))

lemma bad_factor [Finite W] (cs : CoxeterSystem M W)
    {C : Finset W} (cv : Cuts.Convex cs C) (hn : 1 < C.card) {k : ℕ}
    (bad : ¬AtLeast cs C k) :
    ∃ (n : ℕ) (L : CoxeterMatrix (Fin n)), Standard L ∧ Bad L k := by
  have := finite_rank M cs
  let _ := Fintype.ofFinite B
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by omega)
  have r := card_erase_add_one hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (C.erase x).card by omega)
  obtain ⟨ne,mem⟩ := mem_erase.mp hy
  obtain ⟨i,hi⟩ := covers cs ne
  have nb := sector_neighbour cs cv hx i ⟨y,mem_filter.mpr ⟨mem,hi⟩⟩
  obtain ⟨n,L,t,e,m,g⟩ := exhaustion cs i
  obtain ⟨f,comp⟩ := project e m g
  obtain ⟨j,hj⟩ := (comp i).mp rfl
  let sys := L.toCoxeterSystem
  have inj : Function.Injective (f.inc cs sys) :=
    fun x y eq => by simpa using congrArg (f.pr cs sys) eq
  refine ⟨n,L,t,Finite.of_injective _ inj,C.image (f.pr cs sys),f.projected cs sys cv,?_,
    fun h => bad (f.transfer cs sys cv h)⟩
  have diff : f.pr cs sys (cs.simple i * x) ≠ f.pr cs sys x := by
    rw [map_mul,f.pr_simple cs sys hj]
    intro eq
    have one : sys.simple j = 1 := mul_right_cancel (eq.trans (one_mul _).symm)
    have h := sys.length_simple j
    rw [one,sys.length_one] at h
    contradiction
  exact one_lt_card.mpr ⟨_,mem_image_of_mem _ nb,_,mem_image_of_mem _ hx,diff⟩

/-- Exact reduction to the three unbounded families. -/
theorem obstruction [Finite W] (cs : CoxeterSystem M W)
    {C : Finset W} (cv : Cuts.Convex cs C) (hn : 1 < C.card)
    (bad : ¬AtLeast cs C 8) :
    (∃ n, 9 ≤ n ∧ Bad (CoxeterMatrix.A n) 8) ∨
    (∃ n, 9 ≤ n ∧ Bad (CoxeterMatrix.B n) 8) ∨
    (∃ n, 8 ≤ n ∧ Bad (Peaks.forkD n) 8) := by
  obtain ⟨n,L,t,h⟩ := bad_factor cs cv hn bad
  have big := bad_rank h (by decide)
  cases t with
  | path n => exact .inl ⟨n,big,h⟩
  | bend n => exact .inr (.inl ⟨n,big,h⟩)
  | fork n _ => exact .inr (.inr ⟨n,by omega,h⟩)
  | _ => omega

end

end YiboGaoWeylConvexBalance.Cuts
