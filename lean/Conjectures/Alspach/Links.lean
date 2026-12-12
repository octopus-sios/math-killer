import Conjectures.Alspach.Weights
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Marginal estimates for disjoint survival of singleton and pair tests. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach


def yes (p : Prop) : ℝ := if p then 1 else 0


lemma card_yes {A : Type*} (F : Finset A) (p : A → Prop) [DecidablePred p] :
    ∑ i ∈ F, yes (p i) = (#(F.filter p) : ℝ) := by
  classical
  calc
    _ = ∑ i ∈ F, if p i then (1:ℝ) else 0 := by
      exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [h, yes]
    _ = _ := by rw [← sum_filter]; simp

variable {X Y Ω : Type*} {P : Law Ω} {D : Ω → Finset X} {A : Finset X}
    {α β : ℝ}

/-- a common deletion hazard α and pair hazard at most β -/
structure Hazards (P : Law Ω) (D : Ω → Finset X) (A : Finset X) (α β : ℝ) : Prop where
  moves : ∀ a ∈ P.dom, #(D a) ≤ 3
  one : ∀ x ∈ A, P.avg (fun a => yes (x ∈ D a)) = α
  two : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    P.avg (fun a => yes (x ∈ D a ∧ y ∈ D a)) ≤ β
  nonneg : 0 ≤ β

lemma Hazards.pair (h : Hazards P D A α β) {B : Finset X} (sub : B ⊆ A)
    (small : #B ≤ 2) :
    |P.avg (fun a => yes (¬ Disjoint B (D a))) - #B * α| ≤ β := by
  have n0 := h.nonneg
  interval_cases c : #B
  · rw [card_eq_zero.mp c]
    simpa [yes] using n0
  · obtain ⟨x,rfl⟩ := card_eq_one.mp c
    have := h.one x (singleton_subset_iff.mp sub)
    simpa [this] using n0
  · obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp c
    have ex : ∀ a ∈ P.dom, yes (¬Disjoint {x,y} (D a)) =
        yes (x ∈ D a) + yes (y ∈ D a) - yes (x ∈ D a ∧ y ∈ D a) := by
      intro a _
      by_cases hx : x ∈ D a <;> by_cases hy : y ∈ D a <;>
        norm_num [yes,disjoint_insert_left,hx,hy]
    have hx := sub (show x ∈ ({x,y} : Finset X) by simp)
    have hy := sub (show y ∈ ({x,y} : Finset X) by simp)
    rw [P.congr ex,P.sub,P.add,h.one x hx,h.one y hy]
    have lo : 0 ≤ P.avg (fun a => yes (x ∈ D a ∧ y ∈ D a)) :=
      (P.const 0).symm.le.trans (P.mono fun a _ => by unfold yes; split <;> norm_num)
    rw [abs_le]
    constructor <;> push_cast <;> linarith [h.two x hx y hy ne]

/-- Each item y survives unless one of the at most two points it
requires was deleted. Each point occurs at most twice. -/
structure Test (F : Finset Y) (req : Y → Finset X) (A : Finset X) (k : ℕ) : Prop where
  reqSub : ∀ y ∈ F, req y ⊆ A
  size : ∀ y ∈ F, #(req y) = k
  small : k ≤ 2
  load : ∀ x, #(F.filter fun y => x ∈ req y) ≤ 2

def damage (F : Finset Y) (req : Y → Finset X) (d : Finset X) : ℝ :=
  ∑ y ∈ F, yes (¬ Disjoint (req y) d)

variable {F : Finset Y} {req : Y → Finset X} {k : ℕ}

lemma damage_eq (F : Finset Y) (req : Y → Finset X) (d : Finset X) :
    damage F req d = (#F : ℝ) - #(F.filter fun y => Disjoint (req y) d) := by
  rw [damage,card_yes,eq_sub_iff_add_eq]
  have c := card_filter_add_card_filter_not (s := F) (fun y => Disjoint (req y) d)
  rw [add_comm]
  exact_mod_cast c

lemma Test.step (test : Test F req A k) (h : Hazards P D A α β) (a : Ω) (ha : a ∈ P.dom) :
    |damage F req (D a)| ≤ 6 := by
  rw [damage,card_yes,abs_of_nonneg (by positivity)]
  have sub : (F.filter fun y => ¬ Disjoint (req y) (D a)) ⊆
      (D a).biUnion fun x => F.filter fun y => x ∈ req y := by
    intro y hy
    obtain ⟨yf,no⟩ := mem_filter.mp hy
    obtain ⟨x,xr,xd⟩ := not_disjoint_iff.mp no
    exact mem_biUnion.mpr ⟨x,xd,mem_filter.mpr ⟨yf,xr⟩⟩
  have c := (card_le_card sub).trans
    (card_biUnion_le_card_mul _ _ _ fun x _ => test.load x)
  exact_mod_cast c.trans (show #(D a)*2 ≤ 6 by have := h.moves a ha; omega)

lemma Test.mean (test : Test F req A k) (h : Hazards P D A α β) :
    |P.avg (fun a => damage F req (D a)) - #F * (k * α)| ≤ #F * β := by
  let z (y : Y) (a : Ω) := yes (¬ Disjoint (req y) (D a))
  have s : P.avg (fun a => damage F req (D a)) = ∑ y ∈ F, P.avg (z y) := P.sums F z
  rw [s,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  calc
    _ ≤ ∑ y ∈ F, |P.avg (z y) - k*α| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _y ∈ F, β := sum_le_sum fun y hy => by
      rw [← test.size y hy]
      exact h.pair (test.reqSub y hy) ((test.size y hy).le.trans test.small)
    _ = _ := by simp

end Alspach
