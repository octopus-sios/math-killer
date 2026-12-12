import Conjectures.TuzaFive.Cut

/-! ## Stalled cuts have small internal degrees -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

variable {X Y : Finset V}

def holes (G : Ed V) (X : Finset V) := cross X (univ \ X) \ G
@[simp] theorem mem_holes :
    s(x,y) ∈ holes G X ↔ ¬ (x ∈ X ↔ y ∈ X) ∧ s(x,y) ∉ G := by
  simp [holes];tauto
theorem hole_simple (G : Ed V) (X : Finset V) : Simple (holes G X) := by
  intro i;simp
theorem hole_size (G : Ed V) (X : Finset V) :
    #(holes G X) + #(outside G X) = #X * #(univ \ X) := by
  have := card_sdiff_add_card_inter (cross X (univ \ X)) G
  rwa [inter_comm,cross_size (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a)] at this

theorem stuck_sat (s : Simple G) (l : Fintype.card V ≤ 3* #X)
    (r : Fintype.card V ≤ 3* #(univ \ X)) (n : 12 ≤ Fintype.card V) :
    #(Sat G X)*Fintype.card V ≤ 8*(#(internal G X)+#(holes G X)) := by
  let S := Sat G X
  let M := holes G X
  let I := internal G X
  have step (i) (p : i ∈ S) : Fintype.card V ≤ 3*(q I i + q M i + 1) := by
    have t : q (outside G X) i < q I i + 2 := (mem_filter.mp p).2
    have u (A : Finset V) (a : ∀ j ∈ A, ¬ (i ∈ X ↔ j ∈ X)) :
        #A ≤ q (outside G X) i + q M i := by
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro j hj
      by_cases k : s(i,j) ∈ G
      · exact mem_union_left _ (mem_nb.mpr (mem_outside.mpr ⟨k,a j hj⟩))
      exact mem_union_right _ (mem_nb.mpr (mem_holes.mpr ⟨a j hj,k⟩))
    by_cases h : i ∈ X
    · have := u (univ \ X) (fun j hj => by simp [h,(mem_sdiff.mp hj).2])
      omega
    have := u X (fun j hj => by simp [h,hj])
    omega
  have k (D : Ed V) (d : Simple D) : ∑ i ∈ S, q D i ≤ 2* #D :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans (total_deg d).le
  have t := sum_le_sum step
  rw [sum_const,smul_eq_mul,← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at t
  have h := k I (s.mono sdiff_subset)
  have w := k M (hole_simple _ _)
  have := Nat.mul_le_mul_left #S n
  change #S*Fintype.card V ≤ 8*(#I+#M)
  omega

theorem stuck_box (h : Stuck G X) (local' : LocalCut G X) (i : V) :
    (q (internal G X) i - #(Sat G X))^2 ≤ #(holes G X) := by
  let A := nb (internal G X) i
  let B := nb (outside G X) i \ Sat G X
  have d : Disjoint A B := by
    apply disjoint_left.mpr
    intro j a b
    exact (mem_outside.mp (mem_nb.mp (mem_sdiff.mp b).1)).2 (mem_internal.mp (mem_nb.mp a)).2
  have sub : cross A B ⊆ holes G X := by
    apply image_subset_iff.mpr
    rintro ⟨j,k⟩ a
    obtain ⟨u,v⟩ := mem_product.mp a
    obtain ⟨b,n⟩ := mem_sdiff.mp v
    have ij := mem_nb.mp u;have ik := mem_nb.mp b
    exact mem_holes.mpr ⟨fun p => (mem_outside.mp ik).2 ((mem_internal.mp ij).2.trans p),
      fun e => n (h _ _ _ ij ik e)⟩
  have k := card_le_card sub
  rw [cross_size d] at k
  have low : q (internal G X) i - #(Sat G X) ≤ #B := by
    unfold B
    rw [card_sdiff]
    exact (Nat.sub_le_sub_right (local' i) _).trans (Nat.sub_le_sub_left (card_le_card inter_subset_left) _)
  rw [sq]
  exact (Nat.mul_le_mul (Nat.sub_le _ _) low).trans k

theorem sat_arith {n k L a b t : ℕ} (size : 12 ≤ n) (l : 10 ≤ L)
    (big : 100*L^3*k ≤ n^2) (inc : a ≤ (L+1)*k) (miss : b ≤ L*k)
    (s : t*n ≤ 8*(a+b)) : 40*L*t ≤ n := by
  have w : 320*L*(2*L+1) ≤ 100*L^3 := by
    have h : 10 * L^2 ≤ L^3 := by rw [pow_succ]; nlinarith [Nat.mul_le_mul_right (L^2) l]
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
  nlinarith only [big,Nat.mul_le_mul_right k w,Nat.mul_le_mul_left (40*L) s,
    Nat.mul_le_mul_left (320*L) (Nat.add_le_add inc miss)]

theorem stuck_degree {L k : ℕ} (h : Stuck G X) (local' : LocalCut G X)
    (big : 100*L^3*k ≤ (Fintype.card V)^2)
    (m : #(holes G X) ≤ L*k) (t : 40*L* #(Sat G X) ≤ Fintype.card V) (v : V) :
    8*L*q (internal G X) v ≤ Fintype.card V := by
  let a := q (internal G X) v
  let b := #(Sat G X)
  have u := (stuck_box h local' v).trans m
  have sz : (10*L*(a-b))^2 ≤ (Fintype.card V)^2 := by
    nlinarith only [big,Nat.mul_le_mul_left (100*L^2) u]
  have lt : 10*L*(a-b) ≤ Fintype.card V := by nlinarith
  change 40*L*b ≤ Fintype.card V at t
  change 8*L*a ≤ Fintype.card V
  nlinarith only [t,lt,Nat.mul_le_mul_left L (show a ≤ (a-b)+b by omega)]

end
end TuzaFive
