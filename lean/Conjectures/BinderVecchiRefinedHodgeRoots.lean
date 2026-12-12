import Conjectures.BinderVecchiRefinedHodgeRoots.Result
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
Two results for ordinary positive-degree refined Hodge polynomials.

* The imported `BinderVecchiRefinedHodgeRoots.Example.counterexample`
  constructs a simple matroid by its graded flats and proves the failure
  for index one, using the homology of the explicit Koszul matrices.
* The `rank_seven` theorem below treats the stronger simultaneous range
  of the first construction in PROOF.md. For that family only, the geometry
  and identification of selected rows remain on paper. The other coordinates
  and both differentials can have arbitrary size.

All matrix ranks are over ℚ.
-/

namespace BinderVecchiRefinedHodgeRoots

open Polynomial

noncomputable section

/-- Two consecutive differentials, with the selected coordinates listed first.
The incoming rows there are sums of lookups in a table. For each of d deleted
layers there are two terms, indexed by a full flag, a deleted flag, and a wedge.
The unselected rows need not admit such a description. -/
structure Strand (d t z w : ℕ) where
  good : ℕ
  rest : ℕ
  src : ℕ
  tgt : ℕ
  prev : Matrix (Fin good ⊕ Fin rest) (Fin src) ℚ
  nextD : Matrix (Fin tgt) (Fin good ⊕ Fin rest) ℚ
  complex : nextD * prev = 0
  cycles : ∀ a g, nextD a (.inl g) = 0
  key : Fin good → (Fin d ⊕ Fin d) → Fin (2*d*t*z*w)
  table : Matrix (Fin (2*d*t*z*w)) (Fin src) ℚ
  lookup : ∀ g u, prev (.inl g) u = ∑ j, table (key g j) u
  many : 7*w*t^2 ≤ 8*good

variable {d t z w : ℕ}

/-- Homology dimension via rank-nullity. -/
def Strand.betti (s : Strand d t z w) : ℕ :=
  s.good + s.rest - (s.prev.rank + s.nextD.rank)

/-- Replace the selected rows by their shared table, including combinations
with repetitions. The outgoing differential is zero on this new block.
This proves the bound even if most table entries cannot be set independently. -/
theorem Strand.compression (s : Strand d t z w) :
    s.good ≤ s.betti + 2*d*t*z*w := by
  let P : Matrix (Fin (2*d*t*z*w) ⊕ Fin s.rest) (Fin s.src) ℚ :=
    Matrix.of (fun a b => Sum.elim (fun c => s.table c b) (fun u => s.prev (.inr u) b) a)
  let Q : Matrix (Fin s.tgt) (Fin (2*d*t*z*w) ⊕ Fin s.rest) ℚ :=
    Matrix.of (fun a => Sum.elim (fun _ => 0) (fun b => s.nextD a (.inr b)))
  have hz : Q * P = 0 := by
    ext a b
    have h := congrArg (fun U : Matrix (Fin s.tgt) (Fin s.src) ℚ => U a b) s.complex
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, Q, P, s.cycles] using h
  have hp : s.prev.rank ≤ P.rank := by
    let L : Matrix (Fin s.good ⊕ Fin s.rest) (Fin (2*d*t*z*w) ⊕ Fin s.rest) ℚ :=
      Matrix.of (Sum.elim
        (fun g => Sum.elim
          (fun c => ∑ j, if s.key g j = c then (1 : ℚ) else 0)
          (fun _ => 0))
        (fun a => Sum.elim (fun _ => 0) (fun b => if a = b then 1 else 0)))
    have e : s.prev = L * P := by
      ext (g | a) u
      · rw [Matrix.mul_apply, Fintype.sum_sum_type, s.lookup]
        simp only [L, P, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
          Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        simp
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, L, P]
    rw [e]
    exact Matrix.rank_mul_le_right L P
  have hq : s.nextD.rank ≤ Q.rank := by
    let R : Matrix (Fin (2*d*t*z*w) ⊕ Fin s.rest) (Fin s.good ⊕ Fin s.rest) ℚ :=
      Matrix.of (Sum.elim (fun _ _ => 0)
        (fun a => Sum.elim (fun _ => 0) (fun b => if b = a then 1 else 0)))
    have e : s.nextD = Q * R := by
      ext a (g | b) <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Q, R, s.cycles]
    rw [e]
    exact Matrix.rank_mul_le_left Q R
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  unfold Strand.betti
  omega

theorem Strand.half (s : Strand d t z w) (h : 16*d*z ≤ 3*t) :
    w*t^2 ≤ 2*s.betti := by
  have he : 8*(2*d*t*z*w) ≤ 3*w*t^2 := by
    calc
      _ = 16*d*z * (t*w) := by ring
      _ ≤ 3*t * (t*w) := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  have hm := s.many
  have hc := s.compression
  rw [show 7*w*t^2 = 7*(w*t^2) by ring] at hm
  rw [show 3*w*t^2 = 3*(w*t^2) by ring] at he
  omega

/-- Six times the count of weak pairs, in expanded form. -/
def sixPairs (q : ℕ) : ℕ :=
  36 + 24*q + 63*q^2 + 87*q^3 + 186*q^4 + 162*q^5 + 183*q^6 +
  84*q^7 + 45*q^8

theorem pairs_bound {q z : ℕ} (hq : 1024 ≤ q) (hz : 6*z = sixPairs q) :
    z ≤ 8*q^8 := by
  have h0 : 1 ≤ q := by omega
  have step (k : ℕ) : q^k ≤ q^(k+1) := Nat.pow_le_pow_right h0 (by omega)
  have he : 1024 * q^7 ≤ q^8 := by
    rw [show q^8 = q * q^7 by ring]
    exact Nat.mul_le_mul_right _ hq
  have a1 : q ≤ q^2 := by simpa using step 1
  have a2 : q^2 ≤ q^3 := step 2
  have a3 : q^3 ≤ q^4 := step 3
  have a4 : q^4 ≤ q^5 := step 4
  have a5 : q^5 ≤ q^6 := step 5
  have a6 : q^6 ≤ q^7 := step 6
  unfold sixPairs at hz
  omega

/-- Uniform in the wedge multiplicity w. No higher Betti numbers are used. -/
theorem obstruction {q a c b : ℕ}
    (hq : 1024 ≤ q) (hz : 6*z = sixPairs q) (hw : 0 < w)
    (ha : q^8 ≤ 2*a) (hc : q^9 ≤ c)
    (s : Strand 1 a 1 w) (u : Strand 3 c z w)
    (hb : b ≤ 3*z^2*w) : b^2 < s.betti * u.betti := by
  have hq0 : 0 < q := by omega
  have h8 : 1024^8 ≤ q^8 := Nat.pow_le_pow_left hq _
  have h1 := s.half (by omega)
  have he := pairs_bound hq hz
  have h9 : 1024*q^8 ≤ q^9 := by
    rw [show q^9 = q*q^8 by ring]
    exact Nat.mul_le_mul_right _ hq
  have h3 := u.half (by omega)
  have hlow : q^34 * w^2 ≤ 16 * (s.betti * u.betti) := by
    calc
      _ = (w*(q^8)^2)*(w*(q^9)^2) := by ring
      _ ≤ (w*(2*a)^2)*(w*c^2) := by gcongr
      _ = 4*((w*a^2)*(w*c^2)) := by ring
      _ ≤ 4*((2*s.betti)*(2*u.betti)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h3)
      _ = _ := by ring
  have hhigh : 16*b^2 < q^34 * w^2 := by
    calc
      _ ≤ 16*(3*(8*q^8)^2*w)^2 := by
        have h : b ≤ 3*(8*q^8)^2*w := hb.trans (by gcongr)
        gcongr
      _ = (16*192^2)*(q^32*w^2) := by ring
      _ < q^2*(q^32*w^2) := by
        have h : 16*192^2 < q^2 :=
          lt_of_lt_of_le (by norm_num : (16:ℕ)*192^2 < 1024^2)
            (Nat.pow_le_pow_left hq 2)
        exact Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = _ := by ring
  omega

private def laguerre (p : ℝ[X]) : ℝ :=
  p.coeff 1 ^ 2 - 2 * p.coeff 0 * p.coeff 2

private theorem laguerre_mul (p : ℝ[X]) (a : ℝ) :
    laguerre ((X - C a)*p) = p.coeff 0 ^ 2 + a^2 * laguerre p := by
  unfold laguerre
  simp [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul]
  ring

private theorem laguerre_prod (c : ℝ) (s : Multiset ℝ) :
    0 ≤ laguerre (C c * (s.map (fun a => X - C a)).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp [laguerre, coeff_C]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, laguerre_mul]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ih)

/-- The polynomial has zero constant coefficient; p is its quotient by X. -/
theorem not_split {q a c b : ℕ}
    (hq : 1024 ≤ q) (hz : 6*z = sixPairs q) (hw : 0 < w)
    (ha : q^8 ≤ 2*a) (hc : q^9 ≤ c)
    (s : Strand 1 a 1 w) (u : Strand 3 c z w)
    (hb : b ≤ 3*z^2*w) (p : ℝ[X])
    (p0 : p.coeff 0 = s.betti) (p1 : p.coeff 1 = b) (p2 : p.coeff 2 = u.betti) :
    ¬ (X*p).Splits := by
  intro hs
  have h : 0 ≤ laguerre p := by
    rw [hs.of_X_mul.eq_prod_roots]
    exact laguerre_prod _ _
  have hlt : (b : ℝ)^2 < (s.betti : ℝ) * (u.betti : ℝ) := by
    exact_mod_cast obstruction hq hz hw ha hc s u hb
  unfold laguerre at h
  rw [p0, p1, p2] at h
  nlinarith [sq_nonneg (b : ℝ)]

/-- A pair of adjacent maps at exterior degree i, monomial degree d.
We retain exactly choose(D-h,i) admissible wedge coordinates per pair
of t flags. Flags and columns may be numbered in any order.
Only the entries of the incoming map on this block are prescribed.
The last argument of `contract` is the ray, in a *fixed* ambient basis:
for fixed deleted flags, source column and output wedge, the component
of contraction of the source vector is linear in this ray. -/
structure FlagComplex (d t z D h i : ℕ) where
  rest : ℕ
  src : ℕ
  tgt : ℕ
  prev : Matrix (Fin (t^2 * (D-h).choose i) ⊕ Fin rest) (Fin src) ℚ
  nextD : Matrix (Fin tgt) (Fin (t^2 * (D-h).choose i) ⊕ Fin rest) ℚ
  complex : nextD * prev = 0
  cycles : ∀ a g, nextD a (.inl g) = 0
  left : Fin (t^2 * (D-h).choose i) → Fin t
  right : Fin (t^2 * (D-h).choose i) → Fin t
  wedge : Fin (t^2 * (D-h).choose i) → Fin (D.choose i)
  erase : Fin d → Fin t → Fin z
  rayL : Fin d → Fin t → Fin D → ℚ
  rayR : Fin d → Fin t → Fin D → ℚ
  contract : Fin z → Fin z → Fin src → Fin (D.choose i) → (Fin D → ℚ) →ₗ[ℚ] ℚ
  incoming : ∀ g u, prev (.inl g) u = ∑ j : Fin d,
    contract (erase j (left g)) (erase j (right g)) u (wedge g)
      (rayL j (left g) + rayR j (right g))

variable {D h i : ℕ}

def FlagComplex.betti (s : FlagComplex d t z D h i) :=
  t^2 * (D-h).choose i + s.rest - (s.prev.rank + s.nextD.rank)

/-- The factorisation does not require the admissible wedge sets in
different rows to agree. The table stores all ambient wedge coordinates. -/
def FlagComplex.strand (s : FlagComplex d t z D h i)
    (hw : 7 * D.choose i ≤ 8 * (D-h).choose i) : Strand d t z (D.choose i) := by
  let e : ((Fin d ⊕ Fin d) × Fin t × Fin z × Fin (D.choose i)) ≃
      Fin (2*d*t*z*D.choose i) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum]; ring)
  refine {
    good := t^2 * (D-h).choose i
    rest := s.rest
    src := s.src
    tgt := s.tgt
    prev := s.prev
    nextD := s.nextD
    complex := s.complex
    cycles := s.cycles
    key := fun g => Sum.elim
      (fun j => e (.inl j, s.left g, s.erase j (s.right g), s.wedge g))
      (fun j => e (.inr j, s.right g, s.erase j (s.left g), s.wedge g))
    table := Matrix.of fun r u =>
      let k := e.symm r
      Sum.elim
        (fun j => s.contract (s.erase j k.2.1) k.2.2.1 u k.2.2.2 (s.rayL j k.2.1))
        (fun j => s.contract k.2.2.1 (s.erase j k.2.1) u k.2.2.2 (s.rayR j k.2.1))
        k.1
    lookup := ?_
    many := ?_ }
  · intro g u
    rw [s.incoming, Fintype.sum_sum_type]
    simp [Finset.sum_add_distrib]
  · calc
      _ ≤ 8 * (D-h).choose i * t^2 := Nat.mul_le_mul_right _ hw
      _ = _ := by ring

private theorem loss (n k h : ℕ) (hh : h ≤ n + 1) :
    (n+1).choose (k+1) ≤ (n+1-h).choose (k+1) + h * n.choose k := by
  induction h with
  | zero => simp
  | succ h ih =>
    have h₀ := ih (by omega)
    have h₁ : (n+1-h).choose (k+1) =
        (n-h).choose k + (n-h).choose (k+1) := by
      rw [show n+1-h = n-h+1 by omega, Nat.choose_succ_succ]
    have h₂ := Nat.choose_le_choose k (Nat.sub_le n h)
    rw [show n+1-h.succ = n-h by omega, Nat.succ_mul]
    omega

/-- Losing h possible basis vectors removes at most hi/D of the wedges. -/
theorem wedge_bound (hi : 0 < i) (hd : 8*h*i ≤ D) (hh : h ≤ D)
    (hD : 0 < D) : 7 * D.choose i ≤ 8 * (D-h).choose i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  simp only [Nat.succ_eq_add_one] at *
  have hb : 8*(h*n.choose k) ≤ (n+1).choose (k+1) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n+1)
    calc
      _ = 8*h*((n+1)*n.choose k) := by ring
      _ = 8*h*(k+1)*(n+1).choose (k+1) := by
        rw [Nat.add_one_mul_choose_eq]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hd
  have ha := loss n k h hh
  omega

def spreads (q : ℕ) := q^2 + q + 1
def ambient (q : ℕ) := 2*(q^4 + spreads q)
def omitted (q : ℕ) := 2*(q^2+1)
def planes (q : ℕ) := q^2*(q^2+1)*spreads q
def shortFlags (q : ℕ) := q^4*(spreads q).choose 2
def longFlags (q : ℕ) := planes q * (q^2+q) * q

private def pairsAux (q r s : ℕ) :=
  let L := q^3*(q^3+q^2+q+1)
  let Y := q^4*spreads q + r
  let U := q^4*r + s
  3 + 3*(q^4 + spreads q + L + Y + planes q + U) +
    q*L + 2*Y + (3*q^2+q+1)*planes q + 6*U

def weakPairs (q : ℕ) := pairsAux q ((spreads q).choose 2) ((spreads q).choose 3)

private theorem twice_choose (q : ℕ) :
    2 * (spreads q).choose 2 = (q^2+q+1)*(q^2+q) := by
  rw [mul_comm 2, show 2 = 1+1 by rfl, Nat.choose_succ_right_eq, Nat.choose_one_right]
  simp [spreads]

private theorem triple_choose (q : ℕ) :
    3 * (spreads q).choose 3 + (spreads q).choose 2 =
      (q^2+q)*(spreads q).choose 2 := by
  by_cases h : q = 0
  · subst q; decide
  rw [mul_comm 3, show 3 = 2+1 by rfl, Nat.choose_succ_right_eq, ← Nat.mul_succ]
  rw [show ((spreads q - 2).succ) = q^2+q by unfold spreads; omega, mul_comm]

private theorem pairs_expansion (q : ℕ) :
    6 * weakPairs q = sixPairs q := by
  let r := (spreads q).choose 2
  let s := (spreads q).choose 3
  have hr : 2*r = (q^2 + q + 1)*(q^2 + q) := twice_choose q
  have hs : 3*s + r = (q^2 + q)*r := triple_choose q
  change 6 * pairsAux q r s = _
  calc
    _ = 6 * pairsAux q 0 0 + 2*r*(6+27*q^4) + 18*(3*s + r) := by
      unfold pairsAux
      ring
    _ = 6 * pairsAux q 0 0 + 2*r*(6+27*q^4+9*(q^2+q)) := by rw [hs]; ring
    _ = _ := by
      rw [hr]
      unfold pairsAux planes spreads sixPairs
      ring

private theorem short_bound (q : ℕ) : q^8 ≤ 2*shortFlags q := by
  unfold shortFlags
  rw [mul_left_comm, twice_choose]
  ring_nf
  omega

private theorem long_bound (q : ℕ) : q^9 ≤ longFlags q := by
  unfold longFlags planes spreads
  ring_nf
  omega

private theorem multiplicity {q i : ℕ} (hi : 0 < i) (hi' : 8*i ≤ q^2) :
    0 < (ambient q).choose i ∧
    7*(ambient q).choose i ≤ 8*(ambient q - omitted q).choose i := by
  have hd : 8*omitted q*i ≤ ambient q := by
    calc
      _ = 2*(q^2+1)*(8*i) := by unfold omitted; ring
      _ ≤ 2*(q^2+1)*q^2 := Nat.mul_le_mul_left _ hi'
      _ ≤ _ := by unfold ambient spreads; ring_nf; omega
  constructor
  · apply Nat.choose_pos
    unfold ambient spreads
    omega
  · apply wedge_bound hi hd
    · unfold ambient omitted spreads; omega
    · unfold ambient spreads; omega

/-- Combinatorial certificate for the ordinary refined polynomial.
The inputs are the selected-row differential formulas for d = 1,3
(in `FlagComplex`), the dimension bound in d = 2 and the identification
of the low coefficients. The geometry producing them is in PROOF.md. -/
theorem rank_seven {q b : ℕ} (hq : 1024 ≤ q) (hi : 0 < i) (hi' : 8*i ≤ q^2)
    (s : FlagComplex 1 (shortFlags q) 1 (ambient q) (omitted q) i)
    (u : FlagComplex 3 (longFlags q) (weakPairs q) (ambient q) (omitted q) i)
    (hb : b ≤ 3*(weakPairs q)^2*(ambient q).choose i)
    (p : ℝ[X]) (p0 : p.coeff 0 = 0)
    (p1 : p.coeff 1 = s.betti) (p2 : p.coeff 2 = b) (p3 : p.coeff 3 = u.betti) :
    b^2 < s.betti * u.betti ∧ ¬ p.Splits := by
  obtain ⟨hw, hh⟩ := multiplicity hi hi'
  have hz := pairs_expansion q
  have ha := short_bound q
  have hc := long_bound q
  constructor
  · exact obstruction hq hz hw ha hc (s.strand hh) (u.strand hh) hb
  · have eq : X*p.divX = p := by simpa [p0] using X_mul_divX_add p
    have ns := not_split hq hz hw ha hc (s.strand hh) (u.strand hh) hb p.divX
      (by rw [coeff_divX]; exact p1) (by rw [coeff_divX]; exact p2)
      (by rw [coeff_divX]; exact p3)
    rwa [eq] at ns

end

end BinderVecchiRefinedHodgeRoots
