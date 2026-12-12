import Conjectures.GesselZhuang.Counts
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# From matrix coefficients to the signed kernel expansion

The vertical geometric factors are canceled formally, so no convergence
or analytic interpretation of a power series is needed. The resulting
kernel is a polynomial; evaluating it uses a finite number of coefficients.
-/

namespace GesselZhuang.Joint
open PowerSeries Labels Finset
noncomputable section

abbrev Gaps (n d k : ℕ) := {g : Fin n → ℕ // d + ∑ i, g i ≤ k}

private instance gapsFinite (n d k : ℕ) : Finite (Gaps n d k) := by
  let f : Gaps n d k → Fin n → Fin (k+1) :=
    fun g i => ⟨g.val i, by
      have hh := Finset.single_le_sum (f := g.val) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have := g.property
      omega⟩
  apply Finite.of_injective f
  intro a b h
  exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

private def slack (n d k : ℕ) (h : d ≤ k) :
    Gaps n d k ≃ {g : Fin (n+1) → ℕ // ∑ i, g i = k-d} where
  toFun g := ⟨Fin.cons (α := fun _ => ℕ) (k-d-∑ i, g.val i) g.val, by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have := g.property
    omega⟩
  invFun x := ⟨fun i => x.val i.succ, by
    change d + (∑ i : Fin n, x.val i.succ) ≤ k
    have := x.property
    rw [Fin.sum_univ_succ] at this
    omega⟩
  left_inv g := by
    apply Subtype.ext
    funext i
    simp
  right_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
      have := x.property
      rw [Fin.sum_univ_succ] at this
      omega
    · simp

theorem gaps_card (n d k : ℕ) :
    (Nat.card (Gaps n d k) : ℝ) = coeff k (geom^(n+1) * X^d) := by
  rw [coeff_mul_X_pow']
  split
  next h => rw [Nat.card_congr (slack n d k h), geom_card]
  next h =>
    let _ : IsEmpty (Gaps n d k) := ⟨fun g => by have := g.property; omega⟩
    simp

private theorem coe_sum {α : Type} [Fintype α] (f : α → Polynomial ℝ) :
    ((∑ i, f i : Polynomial ℝ) : PowerSeries ℝ) = ∑ i, (f i : PowerSeries ℝ) := by
  ext j
  simp only [map_sum, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]

theorem label_card {m : ℕ} (p : Perm m) (b : Bool) (k : ℕ) :
    (Nat.card (Lab (sign b k) p) : ℝ) =
    coeff k (geom^(m+2) * (numerator b (desc p) : PowerSeries ℝ)) := by
  rw [Nat.card_congr (parameters p b k)]
  change (Nat.card (Σ s : Word (m+1), Gaps (m+1) (cost b (desc p) s) k) : ℝ) = _
  rw [Nat.card_sigma, Nat.cast_sum]
  simp only [gaps_card, numerator, coe_sum, Polynomial.coe_pow, Polynomial.coe_X,
    Finset.mul_sum, map_sum]

/-- Row weights in the triangular system, with r the unshifted number of
peaks (b=true) or left peaks (b=false). -/
def weight (m : ℕ) (b : Bool) (k r : ℕ) : ℝ :=
  coeff k (geom^(m+2) * ((if b then 2*X else 1) * (4*X)^r *
    (1+X)^(m+1-2*r-b.toNat)))

theorem weight_eq {m : ℕ} (p : Perm m) (b : Bool) (k : ℕ) :
    (Nat.card (Lab (sign b k) p) : ℝ) = weight m b k (rises b (desc p)) := by
  rw [label_card, (factor _ _).2]
  unfold weight
  have h2 : ((2 : Polynomial ℝ) : PowerSeries ℝ) = 2 := by
    rw [← one_add_one_eq_two, Polynomial.coe_add, Polynomial.coe_one, one_add_one_eq_two]
  have h4 : ((4 : Polynomial ℝ) : PowerSeries ℝ) = 4 := by
    rw [show (4:Polynomial ℝ) = 2+2 by norm_num, Polynomial.coe_add, h2]
    norm_num
  cases b <;> simp [h2, h4, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
    Polynomial.coe_add]

/-- Geometric series in the column index. Its coefficient j is exactly
[x^(m+1)] in the matrix product for j vertical letter pairs. -/
def raw (m : ℕ) (b : Bool) (k : ℕ) (c : Bool) : PowerSeries ℝ :=
  mk fun j => coeff (m+1) (series b k c j)

def cleared (m : ℕ) (b : Bool) (k : ℕ) (c : Bool) :=
  raw m b k c * (1-X)^(m+2)

theorem signed_series (m : ℕ) (b : Bool) (k : ℕ) (c : Bool) :
    cleared m b k c =
      ∑ p : Perm m, C (weight m b k (rises b (desc p))) *
        (numerator c (desc p.symm) : PowerSeries ℝ) := by
  let F (p : Perm m) := C (weight m b k (rises b (desc p))) *
    (numerator c (desc p.symm) : PowerSeries ℝ)
  have he : raw m b k c = (∑ p : Perm m, F p) * geom^(m+2) := by
    ext j
    rw [raw, coeff_mk, ← joint_identity, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro p _
    unfold F
    rw [mul_assoc, coeff_C_mul, weight_eq p, label_card p.symm, mul_comm (geom^(m+2))]
  unfold cleared
  rw [he, mul_assoc, ← mul_pow, geom_cancel, one_pow, mul_one]

/-- The order-(m+1) polynomial specified entirely by matrix coefficients. -/
def kernel (m : ℕ) (b : Bool) (k : ℕ) (c : Bool) : Polynomial ℝ :=
  trunc (m+2) (cleared m b k c)

private theorem num_deg {m : ℕ} (a : Word m) (b : Bool) :
    (numerator b a).natDegree ≤ m+1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s _
  rw [Polynomial.natDegree_X_pow, cost]
  have h : start b (s 0) ≤ 1 := by cases b <;> cases e : s 0 <;> simp [start]
  have hh : ∑ i : Fin m, inc (a i) (s i.castSucc) (s i.succ) ≤ ∑ _ : Fin m, 1 := by
    apply Finset.sum_le_sum
    intro i _
    exact (show ∀ x y z, inc x y z ≤ 1 by decide) _ _ _
  simp at hh
  omega

theorem finite_expansion (m : ℕ) (b : Bool) (k : ℕ) (c : Bool) :
    kernel m b k c =
      ∑ p : Perm m, Polynomial.C (weight m b k (rises b (desc p))) *
        numerator c (desc p.symm) := by
  let P := ∑ p : Perm m, Polynomial.C (weight m b k (rises b (desc p))) *
        numerator c (desc p.symm)
  have he : cleared m b k c = (P : PowerSeries ℝ) := by
    rw [signed_series]
    unfold P
    simp [coe_sum, Polynomial.coe_mul]
  have hd : P.natDegree ≤ m+1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro p _
    exact (Polynomial.natDegree_C_mul_le _ _).trans (num_deg _ _)
  rw [kernel, he, trunc_coe_eq_self (by omega)]

theorem kernel_coe (m : ℕ) (b : Bool) (k : ℕ) (c : Bool) :
    (kernel m b k c : PowerSeries ℝ) = raw m b k c * (1-X)^(m+2) := by
  rw [← cleared, signed_series, finite_expansion]
  simp [coe_sum, Polynomial.coe_mul]

end
end GesselZhuang.Joint
