import Conjectures.SolusStableHypersimplex.Dimension
import Conjectures.SolusStableHypersimplex.Series
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Solus 3.4.5 / Braun–Solus 4.16

The Ehrhart numerator of the convex hull of stable pairs is log-concave
with no internal zeros, hence unimodal. See `hStar_spec` for the
normalization using the actual affine dimension, and `hStar_coeff` for
the shift from pair distance r to window width r+1.
-/

noncomputable section
namespace SolusStableHypersimplex

open Transfer Finset PowerSeries

variable {n r : ℕ}

def ehrhartSeries (p : Set (Space n)) : ℤ⟦X⟧ := mk fun t => ehrhart p t

/-- Retain degrees 0 through the ambient dimension. The specification
below proves that this loses no coefficients for the polytopes here. -/
def hStar (p : Set (Space n)) : Polynomial ℤ :=
  trunc (n+1) ((1-X)^(affineDim p + 1) * ehrhartSeries p)

private theorem full_identity (hr : 0<r) (hn : 2*r≤n) :
    (1-X)^(affineDim (stable n r) + 1) * ehrhartSeries (stable n r) =
    (mk fun k => ↑(windowCount n r k) : ℤ⟦X⟧) := by
  have E : ehrhartSeries (stable n r) = series n r false := by
    apply PowerSeries.ext
    intro k; simp only [ehrhartSeries,series,coeff_mk,ehrhart_tokens hr hn]
  rw [E,stable_dimension hr hn,numerator hr hn]
  apply PowerSeries.ext
  intro k; simp only [series,coeff_mk,count_windows (by omega : r+1≤n)]

private theorem vanish (n r k : ℕ) (hk : n < 2*k) : windowCount n r k = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨b,e,_⟩ := mem_filter.mp hp
  have H := card_le_card (mem_powerset.mp b)
  rw [card_range,e] at H
  omega

/-- Coefficients count labelled 2k-subsets meeting every cyclic
(r+1)-window in at most k sites. -/
theorem hStar_coeff (hr : 0<r) (hn : 2*r≤n) (k : ℕ) :
    (hStar (stable n r)).coeff k = (windowCount n r k : ℤ) := by
  rw [hStar,full_identity hr hn,coeff_trunc,coeff_mk]
  split
  · rfl
  · rw [vanish n r k (by omega),Nat.cast_zero]

/-- Equality as full formal power series, not just modulo a power of X. -/
theorem hStar_spec (hr : 0<r) (hn : 2*r≤n) :
    (hStar (stable n r) : ℤ⟦X⟧) =
      (1-X)^(affineDim (stable n r) + 1) * ehrhartSeries (stable n r) := by
  rw [full_identity hr hn]
  apply PowerSeries.ext
  intro k
  rw [Polynomial.coeff_coe,coeff_mk,hStar_coeff hr hn]

theorem hStar_logConcave (hr : 0<r) (hn : 2*r≤n) (k : ℕ) :
    (hStar (stable n r)).coeff k * (hStar (stable n r)).coeff (k+2) ≤
      (hStar (stable n r)).coeff (k+1) ^ 2 := by
  simp only [hStar_coeff hr hn]
  exact_mod_cast windowCount_logConcave n r k (by omega)

theorem hStar_no_internal_zeros (hr : 0<r) (hn : 2*r≤n) {j k : ℕ} (hj : j≤k)
    (h : 0 < (hStar (stable n r)).coeff k) : 0 < (hStar (stable n r)).coeff j := by
  rw [hStar_coeff hr hn] at h ⊢
  exact_mod_cast windowCount_pos_of_le n r j k (by omega) hj (by exact_mod_cast h)

def Unimodal (f : ℕ → ℤ) : Prop :=
  ∃ j : ℕ, (∀ a b, a ≤ b → b ≤ j → f a ≤ f b) ∧
           (∀ a b, j ≤ a → a ≤ b → f b ≤ f a)

private theorem shape (f : ℕ → ℕ)
    (lc : ∀ i, f i * f (i+2) ≤ f (i+1)^2)
    (supp : ∀ i k, i≤k → 0<f k → 0<f i)
    (endpt : ∃ k, f k = 0) : Unimodal (fun k => f k) := by
  have H : ∃ k, f (k+1) ≤ f k := by
    obtain ⟨k,h⟩ := endpt
    exact ⟨k,by by_contra! e; have := supp k (k+1) (by omega) (by omega); omega⟩
  let j := Nat.find H
  have dec (k : ℕ) (hk : j ≤ k) : f (k+1) ≤ f k := by
    induction k,hk using Nat.le_induction with
    | base => exact Nat.find_spec H
    | succ k _ ih =>
      by_cases h : 0 < f (k+1)
      · apply Nat.le_of_mul_le_mul_left _ h
        have h' := lc k
        rw [sq] at h'
        exact (Nat.mul_le_mul_right _ ih).trans h'
      · by_contra! e
        exact h (supp (k+1) (k+2) (by omega) (Nat.zero_lt_of_lt e))
  simp only [Unimodal,Nat.cast_le]
  refine ⟨j,?_,?_⟩
  · intro a b hab hb
    induction b,hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih =>
      have q := Nat.find_min H (show b < Nat.find H from hb)
      have := ih (by omega)
      omega
  · intro a b ha hab
    induction b,hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b h ih => have := dec b (ha.trans h); omega

/-- The conjecture of Solus: all coefficients up to a peak weakly
increase and all subsequent coefficients weakly decrease. -/
theorem hStar_unimodal (hr : 0<r) (hn : 2*r≤n) :
    Unimodal (hStar (stable n r)).coeff := by
  have eq : (hStar (stable n r)).coeff = fun k => (windowCount n r k : ℤ) :=
    funext (hStar_coeff hr hn)
  rw [eq]
  exact shape _ (fun k => windowCount_logConcave n r k (by omega))
    (fun j k => windowCount_pos_of_le n r j k (by omega))
    ⟨n+1,vanish n r _ (by omega)⟩

end SolusStableHypersimplex
