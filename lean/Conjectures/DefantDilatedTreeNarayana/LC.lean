import Conjectures.DefantDilatedTreeNarayana.Symbol
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # Specializing a bivariate DL output -/
noncomputable section
namespace TreeNarayana
open Polynomial Finset

def dehom : Bi →+* Polynomial ℝ := mapRingHom (evalRingHom 1)

def LC (p : Polynomial ℝ) : Prop :=
  (∀ a, 0 ≤ p.coeff a) ∧
  ∀ a, p.coeff a * p.coeff (a+2) ≤ (p.coeff (a+1))^2

variable {F : Kernel} {d : ℕ}

theorem Good.coeff (hf : Good F d) (a : ℕ) :
    (dehom (F 0 0)).coeff a = cf (F 0 0) a (d-a) := by
  have E : (F 0 0).coeff a = monomial (d-a) (cf (F 0 0) a (d-a)) := by
    ext b
    rw [coeff_monomial]
    split
    · subst b; rfl
    change cf (F 0 0) a b = 0
    exact le_antisymm (le_of_not_gt fun h => by have := hf.deg h; omega) (hf.nn ..)
  change ((F 0 0).map (evalRingHom 1)).coeff a = _
  rw [coeff_map,E]
  change eval (1:ℝ) (monomial (d-a) (cf (F 0 0) a (d-a))) = _
  rw [eval_monomial,one_pow,mul_one]

theorem Good.pos (hf : Good F d) (h : Full (F 0 0) d) (a : ℕ) :
    0 < (dehom (F 0 0)).coeff a ↔ a ≤ d := by
  rw [hf.coeff]
  exact ⟨fun hp => by have := hf.deg hp; omega, fun ha => h _ _ (by omega)⟩

theorem det (f : Arr V) (hf : DL f) (p : V → ℕ) :
    Hess f p 0 0 * Hess f p 1 1 ≤ Hess f p 0 1 ^ 2 := by
  let H := Hess f p
  have h0 : 0 ≤ H 0 0 := hf.nn _
  change H 0 0 * H 1 1 ≤ H 0 1 ^ 2
  rcases h0.eq_or_lt with hz|hz
  · rw [← hz, zero_mul]; exact sq_nonneg _
  have hn : Hess f p 0 ≠ 0 := fun h => hz.ne' (congrFun h 0)
  let v : V → ℝ := ![H 0 1,-H 0 0,0,0]
  have hv : H 0 ⬝ᵥ v = 0 := by
    simp [V,dotProduct,Fin.sum_univ_succ,v]
    ring
  have hq : bil H v v ≤ 0 := hf.row hn hv
  have hh : H 1 0 = H 0 1 := symmH _ _ _ _
  simp [bil,dotProduct,Fin.sum_univ_succ,V,v,hh] at hq
  apply le_of_mul_le_mul_left _ hz
  linarith only [hq]

theorem Good.lc (hf : Good F d) : LC (dehom (F 0 0)) := by
  constructor
  · intro a; rw [hf.coeff]; exact hf.nn ..
  intro a
  rw [hf.coeff,hf.coeff,hf.coeff]
  by_cases ha : a+2 ≤ d
  · let b := d-(a+2)
    have h := det _ (hf 0).1 ![a,b,0,0]
    change cf (F 0 0) (a+2) b * cf (F 0 0) a (b+2) ≤ cf (F 0 0) (a+1) (b+1) ^ 2 at h
    rw [show d-a = b+2 by unfold b;omega,show d-(a+1) = b+1 by unfold b;omega,mul_comm]
    exact h
  have hz : cf (F 0 0) (a+2) (d-(a+2)) = 0 :=
    le_antisymm (le_of_not_gt fun h => by have := hf.deg h;omega) (hf.nn ..)
  rw [hz,mul_zero]
  exact sq_nonneg _

theorem LC.shift {P} (hp : LC P) (r : ℕ) : LC (X^r * P) := by
  constructor
  · intro a; rw [coeff_X_pow_mul']; split; exact hp.1 _; exact le_rfl
  · intro a
    by_cases h : r ≤ a
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [add_comm r i,add_right_comm i r 2,add_right_comm i r 1]
      rw [coeff_X_pow_mul,coeff_X_pow_mul,coeff_X_pow_mul]
      exact hp.2 i
    rw [coeff_X_pow_mul',ite_eq_right h,zero_mul]; exact sq_nonneg _

end TreeNarayana
