import Conjectures.StanleyJackProduct

/-!
# Integral duality on power coordinates

The transformation below is αⁿ times the signed power-sum automorphism
at 1/α. We verify its action on products and scalar products, and
identify the images of both bottom Gram rows independently, using
the top two monomial coordinates.
-/

namespace StanleyJackNearPieri.Power

open Finset
variable {R : Type*} [Field R] {n m : ℕ}

def transpose (a : R) (F : Sym R n) : Sym R n :=
  fun p => a^n * signEval a⁻¹ p * F p

theorem transpose_mul (a : R) (F : Sym R n) (G : Sym R m) :
    transpose a (mul F G) = mul (transpose a F) (transpose a G) := by
  funext t
  unfold transpose mul
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases h : join p q = t
  · subst t
    rw [ite_eq_left rfl, ite_eq_left rfl, sign_join, pow_add]
    ring
  · simp [h]

private theorem signs (a : R) (ha : a ≠ 0) (p : Nat.Partition n) :
    signEval a⁻¹ p * signEval a p = 1 := by
  unfold signEval
  rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, inv_mul_cancel₀ ha]
  simp

theorem transpose_inv (a : R) (ha : a ≠ 0) (F : Sym R n) :
    transpose a⁻¹ (transpose a F) = F := by
  funext p
  unfold transpose
  rw [inv_inv]
  calc
    _ = ((a⁻¹)^n*a^n) * (signEval a⁻¹ p * signEval a p) * F p := by ring
    _ = _ := by rw [signs a ha, ← mul_pow, inv_mul_cancel₀ ha]; simp

theorem transpose_ones (a : R) (ha : a ≠ 0) (F : Sym R n) :
    transpose a F (ones n) = F (ones n) := by
  unfold transpose signEval
  rw [show (ones n).parts.card = n from Multiset.card_replicate .., pow_add, ← mul_pow]
  simp [ha]

theorem transpose_scalar (a : R) (ha : a ≠ 0) (F G : Sym R n) :
    scalar a (transpose a F) (transpose a G) = a^(2*n)*scalar a⁻¹ F G := by
  unfold scalar
  rw [Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have h : signEval a⁻¹ p * a^p.parts.card = (-1:R)^(n+p.parts.card) := by
    unfold signEval
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, mul_one]
  have k : signEval a⁻¹ p * (signEval a⁻¹ p * a^p.parts.card) = (a⁻¹)^p.parts.card := by
    rw [h]
    unfold signEval
    rw [mul_right_comm, ← mul_pow]; simp
  unfold transpose
  rw [two_mul, pow_add, ← k]
  ring

theorem transpose_structure (a : R) (ha : a ≠ 0)
    (F : Sym R n) (G : Sym R m) (H : Sym R (n+m)) :
    scalar a (mul (transpose a F) (transpose a G)) (transpose a H) =
      a^(2*(n+m))*scalar a⁻¹ (mul F G) H := by
  rw [← transpose_mul, transpose_scalar a ha]

def row (a : R) (n : ℕ) := transpose a (column R n)
def nearRow (a : R) (r : ℕ) := transpose a (near a⁻¹ r)

/-- The coefficient of m_(n) is the sum of all the power coordinates.
The second top coefficient, of m_(n-1,1), is their weighted sum with
weights m₁(ρ) (one part 1 has to supply the second variable). The
functional of a second-top Jack must be a linear combination of these
two extractors, and the first coefficient must vanish. -/
def IsNearRow (a : R) (r : ℕ) (F : Sym R (r+2)) : Prop :=
  F (ones (r+2)) = 1 ∧ (∑ p, F p) = 0 ∧
  ∃ u v : R, ∀ p, F p * (z p.parts : R) * a^p.parts.card = u*(p.parts.count 1 : R)+v

theorem top_orthogonal (a : R) (r : ℕ) (F G : Sym R (r+2))
    (hf : IsNearRow a r F) (hg : ∑ p, G p = 0)
    (hh : ∑ p, G p * (p.parts.count 1 : R) = 0) : scalar a F G = 0 := by
  obtain ⟨_,_,u,v,he⟩ := hf
  calc
    _ = u*(∑ p, G p * (p.parts.count 1 : R)) + v*(∑ p, G p) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      calc
        _ = G p * (F p * (z p.parts : R) * a^p.parts.card) := by ring
        _ = _ := by rw [he]; ring
    _ = _ := by rw [hg, hh]; ring

variable [CharZero R]

private theorem top_sum (a : R) (F : Sym R n) :
    ∑ p, transpose a F p = a^n * scalar a⁻¹ F (elem R n) := by
  rw [← test_elem]
  unfold test
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by unfold transpose; ring

private theorem top_entry (a : R) (ha : a ≠ 0) (F : Sym R n) (p : Nat.Partition n) :
    transpose a F p * (z p.parts : R) * a^p.parts.card =
      a^n * (-1:R)^(n+p.parts.card) * F p * (z p.parts : R) := by
  unfold transpose signEval
  calc
    _ = (a^n * (-1:R)^(n+p.parts.card) * F p * (z p.parts : R)) *
          ((a⁻¹)^p.parts.card*a^p.parts.card) := by ring
    _ = _ := by rw [← mul_pow, inv_mul_cancel₀ ha, one_pow, mul_one]

private theorem entry_test (a : R) (ha : a ≠ 0) (F : Sym R n)
    (p : Nat.Partition n) (v : R) :
    transpose a F p * (z p.parts : R) * a^p.parts.card = a^n*v ↔
      F p = v*elem R n p := by
  rw [top_entry a ha]
  have hz : (z p.parts : R) ≠ 0 := z_ne p
  have hs : (-1:R)^(n+p.parts.card)*(-1:R)^(n+p.parts.card) = 1 := by
    rw [← mul_pow]; simp
  have ht : (-1:R)^(n+p.parts.card) ≠ 0 := pow_ne_zero _ (by simp)
  have he : a^n * (-1:R)^(n+p.parts.card) *
      (v*elem R n p) * (z p.parts : R) = a^n*v := by
    unfold elem
    calc
      _ = a^n*v*((-1:R)^(n+p.parts.card)*(-1:R)^(n+p.parts.card)) *
          ((z p.parts : R)/(z p.parts : R)) := by ring
      _ = _ := by rw [hs, div_self hz]; ring
  constructor
  · intro h
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ ha) ht)
      (mul_right_cancel₀ hz (h.trans he.symm))
  · intro h
    rw [h]; exact he

theorem row_entry (a : R) (ha : a ≠ 0) (n : ℕ) (p : Nat.Partition n) :
    row a n p * (z p.parts : R) * a^p.parts.card = a^n*(Nat.factorial n : R) :=
  (entry_test a ha (column R n) p _).mpr rfl

theorem nearRow_iff (a : R) (ha : a ≠ 0) (r : ℕ) (F : Sym R (r+2)) :
    IsNearRow a r (transpose a F) ↔ IsNear a⁻¹ r F := by
  unfold IsNearRow IsNear
  have hn : a^(r+2) ≠ 0 := pow_ne_zero _ ha
  rw [transpose_ones a ha, top_sum, mul_eq_zero, or_iff_right hn]
  constructor
  · rintro ⟨hs,hg,u,v,he⟩
    refine ⟨⟨u / a^(r+2), v / a^(r+2), fun p => ?_⟩,hs,hg⟩
    rw [second, timesOne_elem, ← mul_assoc, ← add_mul, ← entry_test a ha F p, he]
    field_simp
  · rintro ⟨⟨u,v,he⟩,hs,hg⟩
    refine ⟨hs,hg,a^(r+2)*u,a^(r+2)*v,fun p => ?_⟩
    rw [mul_assoc (a^(r+2)) u, ← mul_add, entry_test a ha F p, he, second, timesOne_elem]
    ring

theorem isNearRow (a : R) (ha : a ≠ 0) (r : ℕ) :
    IsNearRow a r (nearRow a r) := (nearRow_iff a ha r _).mpr (isNear ..)

theorem row_product (a : R) (ha : a ≠ 0) (n r : ℕ) :
    scalar a (mul (row a n) (nearRow a r)) (nearRow a (n+r)) =
      a^(2*(n+(r+2))) * (lower a⁻¹ (n+r) * (rising a⁻¹ n * upper a⁻¹ r)) := by
  let G := near a⁻¹ (n+r)
  have he := transpose_structure a ha (column R n) (near a⁻¹ r) G
  unfold G at he
  rw [column_near] at he
  exact he


private theorem mass_inv_ne (r : ℕ) : mass (RatFunc.X⁻¹ : RatFunc ℚ) r ≠ 0 := by
  have h : rising (RatFunc.X⁻¹ : RatFunc ℚ) r ≠ 0 := by
    unfold rising
    apply prod_ne_zero_iff.mpr
    intro i _
    have hi : 1 + (Polynomial.X : Polynomial ℚ) * (i : Polynomial ℚ) ≠ 0 := by
      intro he
      have hh := congrArg (Polynomial.eval (0:ℚ)) he
      simp at hh
    have hh : 1 + (RatFunc.X : RatFunc ℚ) * (i : RatFunc ℚ) ≠ 0 := by
      simpa only [map_add, map_one, map_mul, map_natCast, RatFunc.algebraMap_X]
        using RatFunc.algebraMap_ne_zero hi
    intro he
    have hx := congrArg (fun x : RatFunc ℚ => RatFunc.X*x) he
    exact hh (by simpa only [mul_add, mul_inv_cancel₀ (show (RatFunc.X : RatFunc ℚ) ≠ 0 from RatFunc.X_ne_zero), mul_zero] using hx)
  intro he
  rw [← mass_fact, he, mul_zero] at h
  exact h rfl

theorem top_iff (r : ℕ) (F : Sym (RatFunc ℚ) (r+2)) :
    IsNearRow RatFunc.X r F ↔ F = nearRow RatFunc.X r := by
  let a := (RatFunc.X : RatFunc ℚ)
  have ha : a ≠ 0 := RatFunc.X_ne_zero
  have he : transpose a (transpose a⁻¹ F) = F := by
    simpa only [inv_inv] using transpose_inv a⁻¹ (inv_ne_zero ha) F
  constructor
  · intro hf
    have ht := (nearRow_iff a ha r (transpose a⁻¹ F)).mp (by rw [he]; exact hf)
    have hu := near_unique _ _ _ ht (mass_inv_ne _)
    exact he.symm.trans (congrArg (transpose a) hu)
  · rintro rfl
    exact isNearRow _ ha r

def revRise (a : R) (n : ℕ) := ∏ i ∈ range n, (1+a*i)

omit [CharZero R] in
theorem revRise_eq (a : R) (ha : a ≠ 0) (n : ℕ) :
    a^n*rising a⁻¹ n = revRise a n := by
  induction n with
  | zero => simp [rising, revRise]
  | succ n ih =>
    unfold rising revRise at *
    rw [prod_range_succ, prod_range_succ, pow_succ]
    calc
      _ = (a^n * ∏ i ∈ range n, (a⁻¹+i)) * (a*(a⁻¹+n)) := by ring
      _ = _ := by rw [ih, mul_add a, mul_inv_cancel₀ ha]

noncomputable def rowAnswer (n r : ℕ) : Polynomial ℕ :=
  let X := (Polynomial.X : Polynomial ℕ)
  let rise (j : ℕ) := ∏ i ∈ range j, (1+X*i)
  X^(n+r+1) * (Nat.factorial (n+r) : Polynomial ℕ) *
    (1+X*(↑(n+r)+1)) * rise n * (2+X*r) * rise r

omit [CharZero R] in
private theorem reverse (a : R) (ha : a ≠ 0) (n r : ℕ) :
    a^(2*(n+(r+2))) * (lower a⁻¹ (n+r) * (rising a⁻¹ n * upper a⁻¹ r)) =
      a^(n+r+1) * (Nat.factorial (n+r) : R) *
        (1+a*(↑(n+r)+1)) * revRise a n * (2+a*r) * revRise a r := by
  rw [← revRise_eq a ha n, ← revRise_eq a ha r, lower, upper,
    show 2*(n+(r+2)) = (n+r+1)+n+r+3 by omega, pow_add, pow_add, pow_add]
  field_simp
  ring

/-- Transposed family with a polynomial, not just a Laurent expression. -/
theorem integral_row_product (n r : ℕ) (F : Sym (RatFunc ℚ) (r+2))
    (G : Sym (RatFunc ℚ) (n+r+2)) (hf : IsNearRow RatFunc.X r F)
    (hg : IsNearRow RatFunc.X (n+r) G) :
    scalar RatFunc.X (mul (row RatFunc.X n) F) G =
      Polynomial.eval₂RingHom (Nat.castRingHom (RatFunc ℚ)) RatFunc.X (rowAnswer n r) := by
  rw [(top_iff ..).mp hf, (top_iff ..).mp hg, row_product _ RatFunc.X_ne_zero,
    reverse _ RatFunc.X_ne_zero]
  simp only [rowAnswer, revRise, map_prod, map_add, map_mul, map_one, map_natCast,
    map_ofNat, map_pow]
  simp

end StanleyJackNearPieri.Power
