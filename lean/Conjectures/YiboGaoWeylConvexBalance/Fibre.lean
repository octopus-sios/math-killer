import Conjectures.YiboGaoWeylConvexBalance.Frame

/-! # Ideal counts of a strip with a substitution

The exact image consists of a forced empty or full block on either
side of the gap and unrestricted block ideals at the gap. This section
computes the resulting marginals by sums over that image.
-/

namespace YiboGaoWeylConvexBalance.Peaks

open Ideals Path Strip Walls Finset
noncomputable section
open Classical


variable {X Z : Type} {E : Edges X} {G : Edges Z}
    {S : Walls} {q : ℕ} {c : Cap}

def Allowed (c : Cap) (t : ℕ) (J : Ideal G) :=
  (t < c.free → J = constant G false) ∧ (c.free < t → J = constant G true)

structure Fibre (E : Edges X) (G : Edges Z) (S : Walls) (q : ℕ) (c : Cap) where
  code : Ideal E → Walk S q × Ideal G
  inj : Function.Injective code
  image : ∀ p J, (p,J) ∈ Set.range code ↔ Allowed c (p.atTime q) J
  valid : S.Valid q
  size : total G = c.ideals
  cuts : ∀ t ≤ q, ∀ k, S.lo t ≤ k → k < S.hi t →
    ∃ x, ∀ I, (code I).1.atTime t ≤ k ↔ I.val x = false
  block : ∀ z, ∃ x, ∀ I, (code I).2.val z = I.val x
  counts : ∀ k, c.HasCount k → ∃ z, side G z true = k

namespace Fibre

variable [Fintype X] [Fintype Z] (f : Fibre E G S q c)

lemma split_sum (F : Walk S q → Ideal G → ℕ) :
    (∑ I : Ideal E, F (f.code I).1 (f.code I).2) =
      ∑ p : Walk S q, ∑ J : Ideal G, if Allowed c (p.atTime q) J then F p J else 0 := by
  rw [← Fintype.sum_prod_type (fun r : Walk S q × Ideal G =>
    if Allowed c (r.1.atTime q) r.2 then F r.1 r.2 else 0)]
  apply Fintype.sum_of_injective f.code f.inj
  · rintro ⟨p,J⟩ h
    exact (ite_eq_right ((f.image p J).not.mp h))
  · intro I
    exact (ite_eq_left ((f.image _ _).mp ⟨I,rfl⟩)).symm

omit [Fintype X] in
lemma block_sum (G : Edges Z) (c : Cap) (t : ℕ) (F : Ideal G → ℕ) :
    (∑ J, if Allowed c t J then F J else 0) =
      if t = c.free then ∑ J, F J else F (constant G (decide (c.free < t))) := by
  rcases lt_trichotomy t c.free with lt|eq|gt
  · simp [Allowed,lt,lt.ne,lt.not_gt]
  · simp [Allowed,eq]
  · simp [Allowed,gt,gt.ne',gt.not_gt]

lemma regular_sum (F : Walk S q → ℕ) :
    (∑ I : Ideal E, F (f.code I).1) =
      ∑ p : Walk S q, F p * c.weight (p.atTime q) := by
  rw [f.split_sum (fun p _ => F p)]
  apply Fintype.sum_congr
  intro p
  rw [block_sum]
  have size := f.size
  rw [total,Nat.card_eq_fintype_card] at size
  simp [Cap.weight,size,mul_ite,mul_comm]

include f in
lemma total_eq : total E = S.front q c.weight := by
  have eq := f.regular_sum (fun _ => 1)
  simpa [total,Nat.card_eq_fintype_card,Walk.sum_front f.valid] using eq

lemma cut_eq (t k : ℕ) (ht : t ≤ q) :
    S.cut q c.weight t k =
      ∑ I : Ideal E, if (f.code I).1.atTime t ≤ k then 1 else 0 := by
  rw [f.regular_sum (fun p => if p.atTime t ≤ k then 1 else 0),← Walk.sum_cut f.valid _ ht]
  simp [ite_mul]

include f in
lemma member_eq (z : Z) :
    ∃ x, side E x true = S.front q (c.member (side G z true)) := by
  obtain ⟨x,hx⟩ := f.block z
  refine ⟨x,?_⟩
  have eq := f.split_sum (fun _ J => if J.val z then 1 else 0)
  rw [← Walk.sum_front f.valid]
  trans ∑ p : Walk S q, ∑ J : Ideal G, if Allowed c (p.atTime q) J then
      (if J.val z then 1 else 0) else 0
  · simpa only [hx,sum_boole,Nat.cast_id,side,Side,Nat.card_eq_fintype_card,
      Fintype.card_subtype] using eq
  apply Fintype.sum_congr
  intro p
  rw [block_sum]
  simp [constant,Cap.member,side,Side,Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma outside_side (hs : Sparse E) (x : X) (b : Bool) : Outside (total E) (side E x b) := by
  have sum : side E x true + side E x false = total E := by
    simp only [side,total,Side,Nat.card_eq_fintype_card,Fintype.card_subtype]
    simpa using card_filter_add_card_filter_not (s := univ) (fun I : Ideal E => I.val x = true)
  have := hs x
  unfold score at this
  unfold Outside
  cases b <;> omega

include f in
theorem gaps (hs : Sparse E) : S.Gap q c.weight ∧ c.Gap S q := by
  constructor
  · intro t ht k
    rw [← f.total_eq,f.cut_eq t k ht]
    by_cases low : k < S.lo t
    · have h (I) : ¬ (f.code I).1.atTime t ≤ k :=
        not_le_of_gt (low.trans_le (((f.code I).1.room t ht).1))
      left; simp [h]
    by_cases high : S.hi t ≤ k
    · have h (I) : (f.code I).1.atTime t ≤ k := ((f.code I).1.room t ht).2.trans high
      right; simp [h,total,Nat.card_eq_fintype_card]; omega
    obtain ⟨x,hx⟩ := f.cuts t ht k (by omega) (by omega)
    simpa only [hx,sum_boole,Nat.cast_id,side,Side,Nat.card_eq_fintype_card,
      Fintype.card_subtype] using outside_side hs x false
  · intro k hk
    obtain ⟨z,rfl⟩ := f.counts k hk
    obtain ⟨x,hx⟩ := f.member_eq z
    rw [← f.total_eq,← hx]
    exact outside_side hs x true

include f in
theorem short (hs : Sparse E) (fit : c.Fits S q) : q ≤ 3 :=
  atMostThreeColumns f.valid fit (f.gaps hs).1 (f.gaps hs).2

end Fibre

end
end YiboGaoWeylConvexBalance.Peaks
