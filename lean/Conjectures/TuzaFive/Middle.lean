import Conjectures.TuzaFive.Coarse
import Conjectures.TuzaFive.Price

/-! ## The entire intermediate-packing regime -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

variable {X : Finset V}

theorem product_bound (X : Finset V) :
    4 * (#X * #(univ \ X)) ≤ (Fintype.card V)^2 := by
  have eq := card_sdiff_add_card_eq_card (subset_univ X)
  rw [card_univ] at eq
  rw [← eq]
  nlinarith [sq_nonneg ((#X : ℤ)- #(univ \ X))]

theorem sides_large {a b k n L : ℕ} (size : b+a = n) (den : n^2 ≤ 4*(a*b) + 4*(L*k))
    (small : 100*L^3*k ≤ n^2) (l : 10 ≤ L) :
    n ≤ 3*a ∧ n ≤ 3*b := by
  have enough : 36*L*k ≤ n^2 := by
    have le : L ≤ L^3 := by nlinarith [show 1 ≤ L^2 by nlinarith]
    exact (Nat.mul_le_mul_right _ (show 36*L ≤ 100*L^3 by omega)).trans small
  have m : (n : ℤ)^2 ≤ 4*((a : ℤ)*b) + 4*(L*k) := by exact_mod_cast den
  zify at enough size ⊢
  constructor
  · by_contra! h
    have t : 0 ≤ (n:ℤ) := by omega
    have lt : (n:ℤ)^2 < (3*((b:ℤ)-a))^2 := by
      exact sq_lt_sq' (by omega) (by omega)
    rw [← size] at m enough lt
    linarith
  by_contra! h
  have t : 0 ≤ (n:ℤ) := by omega
  have lt : (n:ℤ)^2 < (3*((a:ℤ)-b))^2 := by exact sq_lt_sq' (by omega) (by omega)
  rw [← size] at m enough lt
  linarith

theorem crossing_estimate (s : Simple G) (opt : Opt G X)
    (n : 12 ≤ Fintype.card V) :
    4 * #G ≤ (Fintype.card V)^2 + 12 * pk G ∧
    8 * #G ≤ (Fintype.card V)^2 + 4 * #(outside G X) + 24 * pk G := by
  obtain ⟨D,sub,sz,t⟩ := residual_free G s
  obtain ⟨v,hv,m⟩ := exists_max_image (univ : Finset V) (q D) (card_pos.mp (by rw [card_univ];omega))
  let Y := nb D v
  have up : #D + #(inside D (univ \ Y)) ≤ #(univ \ Y)* #Y :=
    stability_count (s.mono sub) v (t v) (fun y => m y (mem_univ _))
  have miss : #(holes D Y) + #D = #Y * #(univ \ Y) + #(inside D (univ \ Y)) :=
    missing_count D Y (t v)
  have size := hole_size D Y
  have le : #(outside D Y) ≤ #(outside G X) :=
    (card_le_card (inter_subset_inter sub (Subset.refl _))).trans (opt.max Y)
  rw [mul_comm] at up
  have := product_bound Y
  omega

/-- B controls the Mantel deficit after removing a maximum packing.
For k ≥ c*n one can take B = 4, hence L = 10. -/
theorem middle (s : Simple G) (B : ℕ) (b : 4 ≤ B)
    (large : 12 ≤ Fintype.card V)
    (density : (Fintype.card V)^2 + 12*pk G ≤ 4* #G + 4*B*pk G)
    (small : 100*(2*B+2)^3*pk G ≤ (Fintype.card V)^2) :
    cv G ≤ 2*pk G := by
  obtain ⟨X,opt⟩ := opt_ex G
  obtain ⟨up,lower⟩ := crossing_estimate s opt large
  obtain ⟨H,sub,r,local',stuck,sz,le,num⟩ := cut_peel s (opt.flip s)
  let L := 2*B+2
  have l : 10 ≤ L := by unfold L;omega
  have ph := hole_size H X
  have h := cut_size H X
  have g := cut_size G X
  have eq := card_sdiff_add_card_eq_card (subset_univ X)
  rw [card_univ] at eq
  have prod := product_bound X
  have m : #(holes H X) ≤ L*pk G := by unfold L; nlinarith
  have inc : #(internal H X) ≤ (L+1)*pk G := by unfold L; nlinarith
  have d : (Fintype.card V)^2 ≤ 4*(#X * #(univ \ X)) + 4*(L*pk G) := by unfold L;nlinarith
  obtain ⟨a,b⟩ := sides_large eq d small l
  have := stuck_bound (s.mono sub) stuck local' large l small m inc a b
  have := cut_cover G X
  omega

end
end TuzaFive
