import Conjectures.GesselZhuang.Rational
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# A finite root-of-unity filter for the rational kernel

All identities are formal. The coefficient index m here is one below
the permutation size, as throughout these files.
-/
namespace GesselZhuang.Joint
open PowerSeries Finset
noncomputable section

def cayley (w : ℂ) := (1+w)/(1-w)

private def G : PowerSeries ℂ := mk 1
private def R := (1 + X) * G

private theorem g_cancel : G * (1-X) = 1 := mk_one_mul_one_sub_eq_one ℂ

private def pole (w : ℂ) (h : Bool) : PowerSeries ℂ :=
  C (1/(1-w)) * (mk (fun n => cayley w ^ n)) * (if h then 1 else 1-X)

private theorem cancel_linear (a : ℂ) :
    (1-C a*X) * mk (fun n => a^n) = 1 := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_mk, pow_succ',
      sub_self, coeff_one]
    simp

private theorem pole_identity (w : ℂ) (h : Bool) (hw : 1-w ≠ 0) :
    (1 - C w * R) * pole w h = if h then G else 1 := by
  have he : 1 - C w * R = G * C (1-w) * (1-C (cayley w)*X) := by
    have hc : C (1-w) * C (cayley w) = (C (1+w) : PowerSeries ℂ) := by
      rw [← map_mul, cayley]
      congr 1
      field_simp
    calc
      _ = G*(1-X) - C w * ((1+X)*G) := by rw [g_cancel]; rfl
      _ = G*C (1-w) - G*C (1+w)*X := by simp only [map_add, map_sub, map_one]; ring
      _ = _ := by rw [← hc]; ring
  have hi : C (1-w) * C (1/(1-w)) = (1 : PowerSeries ℂ) := by
    rw [← map_mul, mul_one_div_cancel hw, map_one]
  rw [he, pole]
  calc
    _ = G * (C (1-w) * C (1/(1-w))) *
        ((1-C (cayley w)*X) * mk (fun n => cayley w ^ n)) *
        (if h then 1 else 1-X) := by ring
    _ = _ := by rw [hi, cancel_linear]; cases h <;> simp [g_cancel]

def term (w : ℂ) (m : ℕ) (h : Bool) : ℂ :=
  if h then cayley w^(m+1)/(1-w)
  else 2*w*cayley w^m/(1-w)^2

private theorem pole_coeff (w : ℂ) (m : ℕ) (h : Bool) (hw : 1-w ≠ 0) :
    coeff (m+1) (pole w h) = term w m h := by
  cases h
  · simp only [pole, term, Bool.false_eq_true, ite_false, mul_sub, mul_one,
      map_sub, coeff_succ_mul_X, coeff_C_mul, coeff_mk, pow_succ]
    unfold cayley
    field_simp
    ring
  · simp [pole, term, div_eq_mul_inv, mul_comm]

private theorem ortho {s : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ s)
    (w : ℂ) (hw : w ≠ 0) {a j : ℕ} (ha : a < s) (hj : j < s) :
    ∑ i ∈ range s, (1/(w*ζ^i)^a) * (w*ζ^i)^j = if j = a then (s : ℂ) else 0 := by
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  by_cases e : j = a
  · subst j
    have h (i : ℕ) : 1/(w*ζ^i)^a * (w*ζ^i)^a = 1 := by
      rw [one_div, inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero hw (pow_ne_zero _ hz)))]
    simp only [h, ite_true]
    simp
  have hne : ζ^j / ζ^a ≠ 1 := by
    intro he
    have he' := (div_eq_one_iff_eq (pow_ne_zero _ hz)).mp he
    exact e (hζ.pow_inj hj ha he')
  have hp : (ζ^j / ζ^a)^s = 1 := by
    rw [div_pow, ← pow_mul ζ j s, Nat.mul_comm j s, pow_mul, hζ.pow_eq_one, ← pow_mul ζ a s, Nat.mul_comm a s,
      pow_mul, hζ.pow_eq_one]
    simp
  have h0 : ∑ i ∈ range s, (ζ^j / ζ^a)^i = 0 := by
    have hh := geom_sum_mul (ζ^j / ζ^a) s
    rw [hp, sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne)
  rw [ite_eq_right e]
  calc
    _ = (w^j / w^a) * ∑ i ∈ range s, (ζ^j / ζ^a)^i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_pow, mul_pow, mul_pow, ← pow_mul ζ i a, ← pow_mul ζ i j,
        ← pow_mul ζ j i, ← pow_mul ζ a i, Nat.mul_comm i a, Nat.mul_comm i j]
      ring
    _ = _ := by rw [h0,mul_zero]

private theorem filtered {s : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ s)
    (w : ℂ) (hw : w ≠ 0) {a : ℕ} (ha : a < s) (h : Bool) (hz : 1 - w^s ≠ 0)
    (U : PowerSeries ℂ)
    (hu : (1-C (w^s)*R^s) * U = R^a * (if h then G else 1)) :
    C (s:ℂ) * U = ∑ i ∈ range s, C (1/(w*ζ^i)^a) * pole (w*ζ^i) h := by
  let D := 1-C (w^s)*R^s
  let P := if h then G else 1
  have hd : IsUnit D := by
    rw [isUnit_iff_constantCoeff]
    simp [D, R, G, hz]
  have hs (i : ℕ) : (w*ζ^i)^s = w^s := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hm (i : ℕ) : 1-w*ζ^i ≠ 0 := by
    intro he
    apply hz
    rw [← hs i, ← sub_eq_zero.mp he, one_pow, sub_self]
  have hD (i : ℕ) : D * pole (w*ζ^i) h =
      ∑ j ∈ range s, C ((w*ζ^i)^j) * (R^j * P) := by
    let x := C (w*ζ^i) * R
    have eq : D = (∑ j ∈ range s, x^j) * (1-x) := by
      rw [geom_sum_mul_neg]
      simp only [x, D, mul_pow, ← map_pow, hs]
    rw [eq, mul_assoc]
    have h' : (1-x)*pole (w*ζ^i) h = P := pole_identity _ _ (hm i)
    rw [h', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_pow, ← mul_assoc, ← mul_pow]
  apply hd.mul_right_inj.mp
  rw [mul_left_comm, hu, Finset.mul_sum]
  calc
    _ = ∑ j ∈ range s, C (∑ i ∈ range s, 1/(w*ζ^i)^a * (w*ζ^i)^j) * (R^j*P) := by
      rw [Finset.sum_eq_single_of_mem a (mem_range.mpr ha)]
      · rw [ortho hζ w hw ha ha, ite_eq_left rfl]
      · intro j hj he
        rw [ortho hζ w hw ha (mem_range.mp hj), ite_eq_right he, map_zero, zero_mul]
    _ = _ := by
      simp only [map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_comm D, hD, Finset.mul_sum]
      simp only [map_mul, mul_assoc]

def shift (_b : Bool) (k : ℕ) (c : Bool) : ℕ := if c then 0 else k
def extra (b c : Bool) := (!b && !c)

/-- Formula (2), after clearing the column denominator, for every
positive alphabet size. -/
theorem finite_filter (m : ℕ) (b : Bool) (k : ℕ) (c : Bool)
    {ζ w : ℂ} {z : ℝ} (hζ : IsPrimitiveRoot ζ (size b k)) (hw : w ≠ 0)
    (hs : 0 < size b k) (hz : 1-z ≠ 0) (hroot : w^(size b k) = z) :
    (size b k : ℂ) * Complex.ofReal ((kernel m b k c).eval z) =
    (1-(z:ℂ))^(m+2) * ∑ i ∈ range (size b k),
      1/(w*ζ^i)^(shift b k c) * term (w*ζ^i) m (extra b c) := by
  have ha : shift b k c < size b k := by
    cases b <;> cases c <;> simp [size,shift] at hs ⊢ <;> omega
  have hne : 1 - w^(size b k) ≠ 0 := by rw [hroot]; exact_mod_cast hz
  let U := PowerSeries.map Complex.ofRealHom (rational b k c z)
  have he : PowerSeries.map Complex.ofRealHom geom = G := by
    ext i
    simp [geom,G, coeff_map]
  have hR : PowerSeries.map Complex.ofRealHom ratio = R := by
    simp [ratio, he, R]
  have hu : (1-C (w^(size b k))*R^(size b k))*U =
      R^(shift b k c) * (if extra b c then G else 1) := by
    have h := congrArg (PowerSeries.map Complex.ofRealHom) (rational_identity b k c hz)
    rw [hroot]
    cases b <;> cases c <;> simpa [U, hR, he, front, shift, extra] using h
  have hc := congrArg (coeff (m+1)) (filtered hζ w hw ha (extra b c) hne U hu)
  simp only [coeff_C_mul, map_sum, U, coeff_map, show ∀ x, Complex.ofRealHom x = Complex.ofReal x from fun _ => rfl] at hc
  rw [kernel_eval _ _ _ _ hz, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one, mul_left_comm, hc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pole_coeff]
  intro eq
  apply hne
  have he' : (w*ζ^i)^size b k = w^(size b k) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  rw [← he', ← sub_eq_zero.mp eq, one_pow, sub_self]

end
end GesselZhuang.Joint
