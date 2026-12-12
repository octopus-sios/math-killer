import Conjectures.TuzaFive.Stuck

/-! ## Paying internal edges from missing pairs -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

theorem price_side {A B : Finset V} {L k : ℕ} (h : Stuck G X)
    (part : ∀ i j, s(i,j) ∈ holes G X → (i ∈ B ↔ j ∉ B))
    (same : ∀ i ∈ A, ∀ j ∈ A, (i ∈ X ↔ j ∈ X))
    (opp : ∀ i ∈ A, ∀ j ∈ B, ¬ (i ∈ X ↔ j ∈ X))
    (large : Fintype.card V ≤ 3 * #B) (positive : 0 < Fintype.card V)
    (l : 10 ≤ L) (m : #(holes G X) ≤ L*k)
    (t : 40*L* #(Sat G X) ≤ Fintype.card V)
    (deg : ∀ i, 8*L*q (internal G X) i ≤ Fintype.card V) :
    2 * #(inside G A) ≤ k := by
  let M := holes G X
  let I := internal G X
  let n := Fintype.card V
  have one (z) (hz : z ∈ B \ Sat G X) :
      8*L* #(inside G A) ≤ q M z * n := by
    obtain ⟨b,ns⟩ := mem_sdiff.mp hz
    have ss : inside G A ⊆ (nb M z).biUnion (hub I) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨uv,a,d⟩ := mem_inside.mp he
        have ij : s(u,v) ∈ I := mem_internal.mpr ⟨uv,same _ a _ d⟩
        by_cases uz : s(u,z) ∈ G
        · have miss : s(v,z) ∉ G := fun vz => ns (h u v z ij (mem_outside.mpr ⟨uz,opp _ a _ b⟩) vz)
          have zv : v ∈ nb M z := mem_nb.mpr (rev (mem_holes.mpr ⟨opp _ d _ b,miss⟩))
          exact mem_biUnion.mpr ⟨_,zv,hub_iff.mpr ⟨ij,.inr rfl⟩⟩
        have zu : u ∈ nb M z := mem_nb.mpr (rev (mem_holes.mpr ⟨opp _ a _ b,uz⟩))
        exact mem_biUnion.mpr ⟨_,zu,hub_iff.mpr ⟨ij,.inl rfl⟩⟩
    have hh := Nat.mul_le_mul_left (8*L) ((card_le_card ss).trans card_biUnion_le)
    rw [mul_sum] at hh
    apply hh.trans
    have step := sum_le_card_nsmul (nb M z) (fun u => 8*L* #(hub I u)) n
      (fun u _ => by rw [hub_card];exact deg u)
    rw [smul_eq_mul] at step
    exact step
  have est := sum_le_sum one
  rw [sum_const,smul_eq_mul,← sum_mul] at est
  have inc : ∑ i ∈ B \ Sat G X, q M i ≤ L*k := by
    have eq : #M = ∑ i ∈ B, q M i := side (show On M univ from
      fun _ _ => mem_sym2_iff.mpr (fun _ _ => mem_univ _)) part (subset_univ _)
    exact (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)).trans (eq.ge.trans m)
  have size : n ≤ 4 * #(B \ Sat G X) := by
    have u := Nat.mul_le_mul_right #(Sat G X) l
    rw [card_sdiff]
    have := card_le_card (show Sat G X ∩ B ⊆ Sat G X from inter_subset_left)
    unfold n
    rw [mul_assoc] at t
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < L*n from Nat.mul_pos (by omega) positive)
  nlinarith only [est,Nat.mul_le_mul_right n inc,Nat.mul_le_mul_right (2*L* #(inside G A)) size]

theorem stuck_bound {L k : ℕ} (s : Simple G) (h : Stuck G X) (local' : LocalCut G X)
    (n : 12 ≤ Fintype.card V) (l : 10 ≤ L)
    (big : 100*L^3*k ≤ (Fintype.card V)^2)
    (m : #(holes G X) ≤ L*k) (inc : #(internal G X) ≤ (L+1)*k)
    (left : Fintype.card V ≤ 3* #X) (right : Fintype.card V ≤ 3* #(univ \ X)) :
    #(internal G X) ≤ k := by
  have t := sat_arith n l big inc m (stuck_sat s left right n)
  have deg := stuck_degree h local' big m t
  have p := price_side (A := X) (B := univ \ X) h (fun i j e => by
    have := (mem_holes.mp e).1
    simp;tauto)
    (fun _ a _ b => by simp [a,b]) (fun _ a _ b => by simp [a,(mem_sdiff.mp b).2])
    right (by omega) l m t deg
  have r := price_side (A := univ \ X) (B := X) h (fun i j e => by
    have := (mem_holes.mp e).1;tauto)
    (fun _ a _ b => by simp [(mem_sdiff.mp a).2,(mem_sdiff.mp b).2])
    (fun _ a _ b => by simp [(mem_sdiff.mp a).2,b])
    left (by omega) l m t deg
  have sub : internal G X ⊆ inside G X ∪ inside G (univ \ X) := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨ij,a⟩ := mem_internal.mp he
      simp only [mem_union,mem_inside,mem_sdiff,mem_univ,ij]; tauto
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

end
end TuzaFive
