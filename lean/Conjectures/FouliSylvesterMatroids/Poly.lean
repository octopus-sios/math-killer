import Conjectures.FouliSylvesterMatroids.Base
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace FouliSylvesterMatroids
noncomputable section
open MvPolynomial

def mon (m : Multiset Point) : MvPolynomial Point ℚ := monomial m.toFinsupp 1

@[simp] theorem mon_empty : mon 0 = 1 := by rw [mon, Multiset.toFinsupp_zero]; rfl

@[simp] theorem mon_point (a : Point) : mon {a} = X a := by simp [mon, X]

theorem mon_add (m n : Multiset Point) : mon (m+n) = mon m * mon n := by
  simp [mon, Multiset.toFinsupp_add]

/-- Linear extension of values on the ordinary commutative monomials. -/
def onMon {V : Type*} [AddCommMonoid V] [Module ℚ V] (f : Multiset Point → V) :
    MvPolynomial Point ℚ →ₗ[ℚ] V :=
  (basisMonomials Point ℚ).constr ℚ (fun d => f d.toMultiset)

@[simp] theorem onMon_mon {V : Type*} [AddCommMonoid V] [Module ℚ V]
    (f : Multiset Point → V) (m : Multiset Point) : onMon f (mon m) = f m := by
  change onMon f (basisMonomials Point ℚ m.toFinsupp) = f m
  exact ((basisMonomials Point ℚ).constr_basis ℚ (fun d => f d.toMultiset) m.toFinsupp).trans (by simp)

theorem poly_induction {P : MvPolynomial Point ℚ → Prop}
    (hm : ∀ (q : ℚ) (m : Multiset Point), P (q • mon m))
    (ha : ∀ x y, P x → P y → P (x+y)) (p) : P p := by
  refine induction_on' (P := P) p ?_ ha
  intro d q
  simpa [mon, smul_monomial, smul_eq_mul] using hm q d.toMultiset

private def two (a b : Point) : Multiset Point := {a} + {b}

private theorem two_congr {V : Type*} {f : Point → Point → V} (hs : ∀ i j, f i j = f j i)
    {a b c d : Point} (h : two a b = two c d) : f a b = f c d := by
  unfold two at h
  by_cases hac : a = c
  · subst c
    have hb := add_left_cancel h
    simp only [Multiset.singleton_inj] at hb
    rw [hb]
  have had : a = d := by
    have ha : a ∈ ({c} + {d} : Multiset Point) := h ▸ (by simp)
    simpa [hac] using ha
  subst d
  rw [add_comm ({c} : Multiset Point) {a}] at h
  have hb := add_left_cancel h
  simp only [Multiset.singleton_inj] at hb
  rw [hb, hs]

/-- Extend a symmetric function on pairs by zero off degree two. -/
def onPair (f : Point → Point → ℚ) (m : Multiset Point) : ℚ := by
  classical
  exact if h : ∃ a b, m = two a b then f h.choose h.choose_spec.choose else 0

@[simp] theorem onPair_two (f : Point → Point → ℚ) (hs : ∀ i j, f i j = f j i) (a b : Point) :
    onPair f ({a}+{b}) = f a b := by
  unfold onPair
  split
  next h => exact two_congr hs h.choose_spec.choose_spec.symm
  next h => exact (h ⟨a,b,rfl⟩).elim

theorem onPair_other (f : Point → Point → ℚ) (m : Multiset Point) (hc : m.card ≠ 2) :
    onPair f m = 0 := by
  unfold onPair
  split
  next h =>
    obtain ⟨a,b,rfl⟩ := h
    exact (hc (by simp [two])).elim
  next => rfl

end
end FouliSylvesterMatroids
