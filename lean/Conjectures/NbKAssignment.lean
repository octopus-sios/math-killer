import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith

/-! Integral assignment duality on a finite support, by Hall's theorem
and a unit shift of labels on a deficient set. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false


namespace Assignment
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]

def Hall (A : α → Finset α) := ∀ S : Finset α, S.card ≤ (S.biUnion A).card

theorem perm {A : α → Finset α} (h : Hall A) : ∃ f : Equiv.Perm α, ∀ i, f i ∈ A i := by
  obtain ⟨f,hi,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp h
  exact ⟨Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,he⟩

def feasible (A : α → Finset α) (c : α → α → ℤ) (L R : α → ℤ) :=
  ∀ i, ∀ j ∈ A i, L j - R i ≤ c i j

def value (L R : α → ℤ) := (∑ i, L i) - ∑ i, R i

theorem opt {A : α → Finset α} (h : Hall A) (c : α → α → ℤ)
    (hc : ∀ i, ∀ j ∈ A i, -1 ≤ c i j) :
    ∃ L R, feasible A c L R ∧ ∀ l r, feasible A c l r → value l r ≤ value L R := by
  obtain ⟨f,hf⟩ := perm h
  let M := ∑ i, c i (f i)
  have bound (L R : α → ℤ) (hh : feasible A c L R) : value L R ≤ M := by
    have le := sum_le_sum (s := univ) (fun i _ => hh i _ (hf i))
    rw [sum_sub_distrib,Equiv.sum_comp f L] at le
    exact le
  let P (n : ℕ) := ∃ L R, feasible A c L R ∧ (M - value L R).toNat = n
  have ex : ∃ n, P n := by
    have ok : feasible A c (fun _ => -1) (fun _ => 0) := by
      intro i j hj
      simpa using hc _ _ hj
    exact ⟨_,_,_,ok,rfl⟩
  obtain ⟨L,R,ok,eq⟩ := Nat.find_spec ex
  refine ⟨L,R,ok,fun l r hl => ?_⟩
  have le : Nat.find ex ≤ (M - value l r).toNat := Nat.find_min' ex ⟨l,r,hl,rfl⟩
  have hi := bound L R ok
  have hj := bound l r hl
  omega

private def lower (S : Finset α) (L : α → ℤ) (x : α) := L x - if x ∈ S then 1 else 0

private theorem delta (S : Finset α) (L : α → ℤ) :
    ∑ i, lower S L i = (∑ i, L i) - S.card := by
  have eq : univ.filter (fun x => x ∈ S) = S := by ext; simp
  simp only [lower,sum_sub_distrib,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one]

theorem dual {A : α → Finset α} (h : Hall A) (c : α → α → ℤ)
    (hc : ∀ i, ∀ j ∈ A i, -1 ≤ c i j) :
    ∃ (L R : α → ℤ) (f : Equiv.Perm α), feasible A c L R ∧
      ∀ i, f i ∈ A i ∧ L (f i) - R i = c i (f i) := by
  obtain ⟨L,R,ok,hmax⟩ := opt h c hc
  let T (i : α) := (A i).filter (fun j => L j - R i = c i j)
  have hall : Hall T := by
    intro S
    let B := S.biUnion T
    have hl : feasible A c (lower B L) (lower S R) := by
      intro i j hj
      have hh := ok i j hj
      have he : i ∈ S → L j - R i = c i j → j ∈ B := fun hi he =>
        mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,he⟩⟩
      have hb : i ∈ S → j ∉ B → L j - R i ≠ c i j :=
        fun hi hn eq => hn (he hi eq)
      unfold lower
      split_ifs with hj' hi hi
      · omega
      · omega
      · have het := hb hi hj'; omega
      · omega
    have le := hmax _ _ hl
    rw [value, value, delta, delta] at le
    change S.card ≤ B.card
    omega
  obtain ⟨f,hf⟩ := perm hall
  exact ⟨L,R,f,ok,fun i => mem_filter.mp (hf i)⟩

end Assignment
end NbK
