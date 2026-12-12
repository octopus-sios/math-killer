import Conjectures.StanleyJackDual
import Conjectures.StanleyJackBands
import Mathlib.RingTheory.Algebraic.Basic

/-! The signed power-sum automorphism, including inversion of the Jack parameter. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Power

local instance : Algebra ℚ Q := RatFunc.instAlgebraOfPolynomial ℚ ℚ

private theorem inv_inj : Function.Injective ⇑(Polynomial.aeval (R := ℚ) α⁻¹) := by
  apply transcendental_iff_injective.mp
  intro h
  exact (RatFunc.transcendental_X (K := ℚ)) (IsAlgebraic.inv_iff.mp h)

def rev : Q →+* Q :=
  IsFractionRing.lift (g := (Polynomial.aeval (R := ℚ) α⁻¹).toRingHom) inv_inj

theorem rev_alpha : rev α = α⁻¹ := by
  have he : α = algebraMap (Polynomial ℚ) Q Polynomial.X := RatFunc.algebraMap_X.symm
  conv_lhs => rw [he]
  unfold rev
  rw [IsFractionRing.lift_algebraMap]
  exact Polynomial.aeval_X _

variable {n m : ℕ}

def inverted (F : Power.Sym Q n) : Power.Sym Q n := fun p => rev (F p)

def dual (F : Power.Sym Q n) := Power.transpose α (inverted F)

theorem inverted_mul (F : Power.Sym Q n) (G : Power.Sym Q m) :
    inverted (Power.mul F G) = Power.mul (inverted F) (inverted G) := by
  funext t
  simp [inverted,Power.mul,map_sum,apply_ite rev]

theorem inverted_scalar (F G : Power.Sym Q n) :
    scalar α⁻¹ (inverted F) (inverted G) = rev (scalar α F G) := by
  simp [scalar,inverted,map_sum,rev_alpha]

theorem dual_scalar (F G : Power.Sym Q n) :
    scalar α (dual F) (dual G) = α^(2*n) * rev (scalar α F G) := by
  rw [dual,dual,transpose_scalar _ alpha_generic.nonzero,inverted_scalar]

theorem dual_structure (F : Power.Sym Q n) (G : Power.Sym Q m) (H : Power.Sym Q (n+m)) :
    scalar α (Power.mul (dual F) (dual G)) (dual H) =
      α^(2*(n+m)) * rev (scalar α (Power.mul F G) H) := by
  rw [← dual_scalar,dual,dual,dual,dual,inverted_mul,transpose_mul]

theorem inverted_elem (n : ℕ) (p : Nat.Partition n) :
    rev (elem Q n p) = elem Q n p := by simp [elem]

theorem inverted_near (r : ℕ) : dual (near α r) = nearRow α r := by
  unfold dual nearRow
  congr 1
  funext p
  have h₂ : rev 2 = 2 := map_ofNat rev 2
  by_cases h : 1 ∈ p.parts <;>
    simp [inverted,near,lower,second,timesOne,h,h₂,rev_alpha,inverted_elem]

theorem signed_eval (F G : Power.Sym Q n) :
    scalar α F (dual G) = α^n * (-1:Q)^n * scalar (-1) F (inverted G) := by
  unfold scalar
  rw [mul_sum]
  refine sum_congr rfl fun ρ _ => ?_
  have he : signEval α⁻¹ ρ * α^ρ.parts.card = (-1:Q)^n * (-1:Q)^ρ.parts.card := by
    unfold signEval
    rw [mul_assoc,← mul_pow,inv_mul_cancel₀ alpha_generic.nonzero,one_pow,mul_one,pow_add]
  unfold dual Power.transpose
  calc
    _ = α^n * F ρ * inverted G ρ * z ρ.parts * (signEval α⁻¹ ρ * α^ρ.parts.card) := by ring
    _ = _ := by rw [he]; ring

theorem inverted_scaled (n : ℕ) (q : Rows N) :
    inverted (scaled n q) = fun ρ => rev (H q) *
      encode n (fun s => rev (cycles q s)) ρ := by
  funext ρ
  simp only [inverted,scaled,monic,encode,map_mul,inverted_elem]

end
end StanleyJackNearPieri.Exchange
