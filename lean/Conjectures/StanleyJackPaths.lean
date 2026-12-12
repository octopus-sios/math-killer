import Conjectures.StanleyJackEdges

/-! The two-step exchange identity before summing over net changes.
A,B mark rows moving up only and down only. The intermediate shapes
are then indexed by a subset R of the other rows: it is exactly R
that moves both ways. -/

namespace StanleyJackNearPieri.Exchange
open Finset
variable {ι K : Type*} [LinearOrder ι] [Fintype ι] [Field K] [DecidableEq K]

def freeRows (A B : Finset ι) := univ \ (A ∪ B)

def peaks (a : K) (x : ι → K) (A B : Finset ι) (φ : ℕ → K) :=
  ∑ r ∈ (freeRows A B).powerset,
    rise a x (A ∪ r) * fall a (shift a x (A ∪ r)) (B ∪ r) * φ r.card

def valleys (a : K) (x : ι → K) (A B : Finset ι) (φ : ℕ → K) :=
  ∑ r ∈ (freeRows A B).powerset,
    fall a x (B ∪ r) * rise a (shift (-a) x (B ∪ r)) (A ∪ r) * φ r.card

private theorem pieces (A B r : Finset ι) (h : Disjoint A B) (hr : r ⊆ freeRows A B) :
    (B ∪ r) \ (A ∪ r) = B ∧ (A ∪ r) \ (B ∪ r) = A ∧
    (A ∪ r) ∩ (B ∪ r) = r ∧
    univ \ (A ∪ r ∪ (B ∪ r)) = freeRows A B \ r := by
  have hh (i : ι) (hi : i ∈ r) : i ∉ A ∪ B := (mem_sdiff.mp (hr hi)).2
  rw [disjoint_left] at h
  refine ⟨?_,?_,?_,?_⟩ <;> ext i <;> simp [freeRows] <;>
    have h₁ := @h i <;> have h₂ := hh i <;> simp only [mem_union] at h₂ <;> tauto

omit [Fintype ι] in
private theorem indexedZ (c d b : K) (x : ι → K) (hx : Function.Injective x)
    (s : Finset ι) (φ : ℕ → K) :
    Z c d b (s.image x) φ =
      ∑ r ∈ s.powerset, weight c d b (r.image x) ((s \ r).image x) * φ r.card := by
  unfold Z
  rw [powerset_image, sum_image (image_injective hx).injOn]
  exact sum_congr rfl fun r _ => by rw [image_sdiff _ _ hx, card_image_of_injective r hx]

theorem peaks_eq (a : K) (x : ι → K) (hx : Function.Injective x)
    (A B : Finset ι) (h : Disjoint A B) (φ : ℕ → K) :
    peaks a x A B φ = fall a x B * rise a (shift (-a) x B) A *
      Z a (a-1) (-1) ((freeRows A B).image x) φ := by
  rw [indexedZ _ _ _ _ hx, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pieces A B r h (mem_powerset.mp hr)
  rw [up_path a x hx, h₁, h₂, h₃, h₄, mul_assoc]

theorem valleys_eq (a : K) (x : ι → K) (hx : Function.Injective x)
    (A B : Finset ι) (h : Disjoint A B) (φ : ℕ → K) :
    valleys a x A B φ = fall a x B * rise a (shift (-a) x B) A *
      Z (-a) (a-1) (a-1) ((freeRows A B).image x) φ := by
  rw [indexedZ _ _ _ _ hx, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pieces A B r h (mem_powerset.mp hr)
  rw [down_path a x hx, h₁, h₂, h₃, h₄, mul_assoc]

/-- Fixed net changes, all overlap sizes up to n. -/
theorem pieri_exchange [CharZero K] (a : K) (ha : Generic a)
    (x : ι → K) (hx : Function.Injective x) (A B : Finset ι) (h : Disjoint A B)
    (n : ℕ) (hs : Clean a (-1) ((freeRows A B).image x))
    (ht : tail K n ⊆ (freeRows A B).image x) (φ : ℕ → K) (hc : Cut n φ) :
    peaks a x A B φ = valleys a x A B (contract a n φ) := by
  rw [peaks_eq _ _ hx _ _ h, valleys_eq _ _ hx _ _ h, exchange a ha n n le_rfl _ hs ht φ hc]

end StanleyJackNearPieri.Exchange
