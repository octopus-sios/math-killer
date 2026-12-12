import Conjectures.StanleyJackGrowth
import Conjectures.StanleyJackReciprocal
import Mathlib.Algebra.Polynomial.Reverse

/-! Positivity by coefficient reflection, with a proved degree bound. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Three (natPoly)

def atAlpha := Polynomial.eval₂RingHom (Nat.castRingHom Q) α

theorem atAlpha_poly (P : Polynomial ℕ) :
    atAlpha P = algebraMap (Polynomial ℚ) Q (P.map (Nat.castRingHom ℚ)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add,Polynomial.map_add,map_add,hp,hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [atAlpha,α,RatFunc.algebraMap_X]

theorem atAlpha_degree (P : Polynomial ℕ) :
    (atAlpha P).intDegree = P.natDegree := by
  rw [atAlpha_poly,RatFunc.intDegree_polynomial,
    Polynomial.natDegree_map_eq_of_injective (f := Nat.castRingHom ℚ) Nat.cast_injective]

theorem rev_eval (P : Polynomial ℕ) :
    rev (atAlpha P) = Polynomial.eval₂RingHom (Nat.castRingHom Q) α⁻¹ P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [atAlpha,rev_alpha]

theorem reflect_positive (m : ℕ) {u : Q} (hu : u ∈ natPoly) (hd : Grows m u) :
    α^m * rev u ∈ natPoly := by
  obtain ⟨P,hP⟩ := hu
  change atAlpha P = u at hP
  subst u
  rw [Grows,atAlpha_degree] at hd
  refine ⟨Polynomial.reflect m P,?_⟩
  letI : Invertible (α⁻¹) := invertibleOfNonzero (inv_ne_zero alpha_generic.nonzero)
  have he := Polynomial.eval₂_reflect_mul_pow (Nat.castRingHom Q) α⁻¹ m P (by exact_mod_cast hd)
  rw [invOf_eq_inv,inv_inv,inv_pow,← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ alpha_generic.nonzero)] at he
  rw [rev_eval,mul_comm]
  exact he

theorem positive_dual (r n : ℕ) {p q : Rows N}
    (hp : p ∈ shapes N n) (hq : q ∈ shapes N (r+2+n))
    (hn : r+2+n+(r+2+n) ≤ N) (hc : coefficient r n p q ∈ natPoly) :
    α^(2*(r+2+n)) * rev (coefficient r n p q) ∈ natPoly :=
  reflect_positive _ hc (degree_bound r n hp hq hn)

end
end StanleyJackNearPieri.Exchange
