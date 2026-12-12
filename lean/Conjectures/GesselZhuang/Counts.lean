import Conjectures.GesselZhuang.Alphabet
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The joint identities in finite coefficient form

Every matrix entry contributes either the geometric series or 1+X.
Multiplying by the vertical denominator (1-z)^(n+1) recovers a polynomial
of degree at most n, so the kernel transform uses only finite coefficients.
-/

namespace GesselZhuang.Joint
open Finset PowerSeries
noncomputable section

def geom : PowerSeries ℝ := PowerSeries.mk 1
def ratio := (1 + PowerSeries.X) * geom

theorem geom_cancel : geom * (1-X) = 1 := PowerSeries.mk_one_mul_one_sub_eq_one ℝ

theorem pair_prod {R : Type} [CommMonoid R] (b : Bool) (k : ℕ) (u : Bool → R) :
    (∏ i : Letter b k, u (sign b k i)) =
    (u true * u false)^k * (if b then 1 else u false) := by
  induction k with
  | zero =>
    cases b
    · change (∏ i : Fin 1, u (decide ((i.val + 0) % 2 = 1))) = _
      simp
    · change (∏ i : Fin 0, u (decide ((i.val + 1) % 2 = 1))) = _
      simp
  | succ k ih =>
    let F (i : Fin (size b k + 1 + 1)) := u (decide ((i.val + b.toNat) % 2 = 1))
    have he : (∏ i : Letter b (k+1), u (sign b (k+1) i)) = ∏ i, F i := by
      let e := finCongr (show size b (k+1) = size b k + 1 + 1 by unfold size; omega)
      exact Fintype.prod_equiv e _ _ (by intro i; rfl)
    rw [he, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hs (i : Letter b k) : F i.succ.succ = u (sign b k i) := by
      simp only [F, sign, Fin.val_succ]
      simp only [show (i.val+1+1+b.toNat)%2 = (i.val+b.toNat)%2 by omega]
    simp only [hs, ih]
    cases b <;> simp [F, pow_succ] <;> ac_rfl

def factors (u v : Bool) : PowerSeries ℝ :=
  if u = v then geom else 1 + X

def series (b : Bool) (k : ℕ) (c : Bool) (j : ℕ) : PowerSeries ℝ :=
  (ratio ^ size b k)^j * (if c then 1 else ratio^k * (if b then 1 else geom))

theorem factors_prod (b : Bool) (k : ℕ) (c : Bool) (j : ℕ) :
    (∏ u : Cell (size b k) (size c j), factors (sign b k u.1) (sign c j u.2)) =
      series b k c j := by
  rw [Fintype.prod_prod_type, Finset.prod_comm]
  have e (i : Letter c j) := pair_prod b k (fun x => factors x (sign c j i))
  simp only [e]
  rw [pair_prod c j (fun y => (factors true y * factors false y)^k *
    (if b then 1 else factors false y))]
  cases b <;> cases c <;> simp [series, ratio, factors, size, pow_add, two_mul, mul_pow]
    <;> ac_rfl

theorem prod_card {α : Type} [DecidableEq α] [Fintype α] (n : ℕ)
    (F : α → PowerSeries ℝ) (P : α → ℕ → Prop) [∀ i, DecidablePred (P i)]
    (hp : ∀ i k, coeff k (F i) = if P i k then 1 else 0) :
    coeff n (∏ i, F i) =
      (Nat.card {M : α → ℕ // (∑ i, M i) = n ∧ ∀ i, P i (M i)} : ℝ) := by
  classical
  let S := (univ.finsuppAntidiag n : Finset (α →₀ ℕ)).filter (fun M => ∀ i, P i (M i))
  have e : (↥S) ≃ {M : α → ℕ // (∑ i, M i) = n ∧ ∀ i, P i (M i)} :=
    Equiv.subtypeEquiv Finsupp.equivFunOnFinite (by
      intro M
      simp [S, Finset.mem_finsuppAntidiag])
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, PowerSeries.coeff_prod]
  simp only [hp, Finset.prod_ite_zero, Finset.prod_const_one, mem_univ, forall_const]
  unfold S
  rw [Finset.card_filter, Nat.cast_sum]
  simp

theorem matrix_coeff {r s : ℕ} (f : Word r) (g : Word s) (n : ℕ) :
    coeff n (∏ u : Cell r s, factors (f u.1) (g u.2)) =
      (Nat.card (Mat n f g) : ℝ) := by
  classical
  refine prod_card n (fun u : Cell r s => factors (f u.1) (g u.2)) (fun u i => f u.1 ≠ g u.2 → i ≤ 1) ?_
  intro u i
  by_cases h : f u.1 = g u.2
  · simp [factors, h, geom]
  · simp only [factors, h, ite_false, ne_eq, not_false_eq_true, true_implies, map_add,
      coeff_one, coeff_X]
    split_ifs <;> first | omega | norm_num

/-- Count by permutation on the left and simultaneously by matrix on the right. -/
theorem joint_identity (m : ℕ) (b : Bool) (k : ℕ) (c : Bool) (j : ℕ) :
    (∑ p : Perm m, (Nat.card (Lab (sign b k) p) : ℝ) *
      Nat.card (Lab (sign c j) p.symm)) =
    coeff (m+1) (series b k c j) := by
  rw [← factors_prod, matrix_coeff, ← Nat.card_congr (correspondence m _ _)]
  unfold Pair
  rw [Nat.card_sigma]
  simp [Nat.card_prod]

theorem geom_card (n k : ℕ) : coeff k (geom ^ n) =
    (Nat.card {g : Fin n → ℕ // ∑ i, g i = k} : ℝ) := by
  have h := prod_card k (fun _ : Fin n => geom) (fun _ _ => True) (by simp [geom])
  simpa using h

end
end GesselZhuang.Joint
