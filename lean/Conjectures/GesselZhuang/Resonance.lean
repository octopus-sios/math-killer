import Conjectures.GesselZhuang.Ratios
import Conjectures.GesselZhuang.Orbit
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The centered exponential on the odd rays

The weight is u^(1-p), where p = b+1. Filter **before** estimating:
after deletion of the constant mode, the surviving indices start
at r+p-1, also when p = 0.
-/

namespace GesselZhuang.Joint
noncomputable section
open Real Finset Filter
open scoped Topology

def oddRay (r i : ℕ) := turn ((1+2*i:ℝ)*(π/r))

def wave (p : ℕ) (x : ℝ) (u : ℂ) := u/u^p * Complex.exp (x*u)

def lowMode (p : ℕ) (x : ℝ) := if p = 0 then 0 else eTerm x (p-1)

def resonance (r p : ℕ) (x : ℝ) :=
  (∑ i ∈ range r, (wave p x (oddRay r i)).re) / r - lowMode p x

private def harmonic (r p k : ℕ) :=
  ∑ i ∈ range r, oddRay r i / oddRay r i ^ p * oddRay r i ^ k

theorem odd_ne (r i : ℕ) : oddRay r i ≠ 0 :=
  norm_pos_iff.mp (by simp [oddRay])

private theorem harmonic_hit {r p k l : ℕ} (hr : 0 < r)
    (he : k+1 = l*r+p) : harmonic r p k = (r:ℂ)*(-1)^l := by
  have hp : (r:ℝ) ≠ 0 := by positivity
  have eq (i : ℕ) : oddRay r i ^ r = -1 := by
    rw [oddRay, turn_pow,
      show (r:ℝ)*((1+2*i)*(π/r)) = π+i*(π+π) by field_simp; ring,
      turn_add, ← turn_pow, turn_add, turn_pi]
    simp
  unfold harmonic
  calc
    _ = ∑ _i ∈ range r, (-1:ℂ)^l := by
      apply sum_congr rfl
      intro i _
      rw [div_mul_eq_mul_div, ← pow_succ', he, pow_add, Nat.mul_comm l r, pow_mul,
        eq, mul_div_cancel_right₀ _ (pow_ne_zero _ (odd_ne r i))]
    _ = _ := by simp

private theorem harmonic_miss {r p k : ℕ} (hr : 0 < r) (hp : p < r)
    (hne : ∀ l : ℕ, k+1 ≠ l*r+p) : harmonic r p k = 0 := by
  let ζ := turn (2*(π/r))
  let a := turn (π/r)
  have hz : IsPrimitiveRoot ζ r := turn_primitive r hr
  have hu : ζ^(k+1)/ζ^p ≠ 1 := by
    intro he
    have hh := (div_eq_one_iff_eq (pow_ne_zero _ (hz.ne_zero hr.ne'))).mp he
    have hd := Nat.mod_add_div (k+1) r
    rw [← hd, pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one] at hh
    have ha := hz.pow_inj (Nat.mod_lt _ hr) hp hh
    exact hne ((k+1)/r) (by rw [Nat.mul_comm]; omega)
  have hv : (ζ^(k+1)/ζ^p)^r = 1 := by
    rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (k+1), Nat.mul_comm p r,
      pow_mul, pow_mul, hz.pow_eq_one]
    simp
  have hg := geom_sum_mul (ζ^(k+1)/ζ^p) r
  rw [hv, sub_self] at hg
  have hg' := (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hu)
  calc
    _ = (a^(k+1)/a^p) * ∑ i ∈ range r, (ζ^(k+1)/ζ^p)^i := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      have h : oddRay r i = a * ζ^i := by
        unfold oddRay a ζ
        rw [turn_pow, ← turn_add]
        congr 1
        ring
      rw [h, div_mul_eq_mul_div, ← pow_succ', mul_pow, mul_pow, div_pow,
        ← pow_mul ζ i (k+1), ← pow_mul ζ i p, Nat.mul_comm i (k+1), Nat.mul_comm i p,
        pow_mul, pow_mul, div_mul_div_comm]
    _ = _ := by rw [hg', mul_zero]

private theorem wave_expansion (r p : ℕ) (x : ℝ) :
    HasSum (fun k => (harmonic r p k).re / r * eTerm x k)
      ((∑ i ∈ range r, (wave p x (oddRay r i)).re) / r) := by
  let f := fun i k => (oddRay r i / oddRay r i ^ p * oddRay r i ^ k) *
    (eTerm x k : ℂ)
  have he (i : ℕ) (_ : i ∈ range r) : HasSum (f i) (wave p x (oddRay r i)) := by
    rw [wave, Complex.exp_eq_exp_ℂ]
    apply ((NormedSpace.expSeries_div_hasSum_exp ((x:ℂ)*oddRay r i)).mul_left
      (oddRay r i / oddRay r i ^ p)).congr_fun
    intro k
    unfold f eTerm
    push_cast
    rw [mul_pow]
    ring
  have hh := (Complex.hasSum_re (hasSum_sum he)).div_const (r:ℝ)
  rw [Complex.re_sum] at hh
  apply hh.congr_fun
  intro k
  unfold f
  rw [← sum_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  unfold harmonic
  ring

/-- At every x this series represents the *centered* real filter. -/
theorem resonance_series {r p : ℕ} (hr : 0 < r) (hp : p < r) (x : ℝ) :
    HasSum (fun i : ℕ => (-1:ℝ)^(i+1) * eTerm x ((i+1)*r+p-1))
      (resonance r p x) := by
  let f := fun k => (harmonic r p k).re / r * eTerm x k
  have hit {k l : ℕ} (he : k+1 = l*r+p) : f k = (-1:ℝ)^l * eTerm x k := by
    unfold f
    rw [harmonic_hit hr he, show (r:ℂ)*(-1)^l = ↑((r:ℝ)*(-1:ℝ)^l) by simp,
      Complex.ofReal_re, mul_div_cancel_left₀ _ (show (r:ℝ) ≠ 0 by positivity)]
  have miss {k : ℕ} (hne : ∀ l : ℕ, k+1 ≠ l*r+p) : f k = 0 := by
    simp [f, harmonic_miss hr hp hne]
  have low : (∑ k ∈ range (r+p-1), f k) = lowMode p x := by
    have hu {k : ℕ} (hk : k ∈ range (r+p-1)) (h : k+1 ≠ p) : f k = 0 := by
      apply miss
      intro l
      have := mem_range.mp hk
      cases l with
      | zero => simpa using h
      | succ l => rw [Nat.succ_mul]; omega
    by_cases h : p = 0
    · simp only [lowMode, h, ite_true]
      subst p
      apply sum_eq_zero
      exact fun _ hk => hu hk (by omega)
    rw [sum_eq_single_of_mem (p-1) (mem_range.mpr (by omega))]
    · rw [hit (l := 0) (by simp; omega)]
      simp [lowMode, h]
    exact fun _ hk hne => hu hk (by omega)
  have ht := (hasSum_nat_add_iff' (f := f) (r+p-1)).mpr (wave_expansion r p x)
  rw [low] at ht
  have hi : Function.Injective (fun i : ℕ => i*r) := fun _ _ e => Nat.eq_of_mul_eq_mul_right hr e
  have vanish (n : ℕ) (hn : n ∉ Set.range (fun i : ℕ => i*r)) :
      f (n+(r+p-1)) = 0 := by
    apply miss
    intro l hl
    cases l with
    | zero => simp at hl; omega
    | succ l =>
      rw [Nat.succ_mul] at hl
      exact hn ⟨l, by change l*r = n; omega⟩
  apply ((hi.hasSum_iff (f := fun n => f (n+(r+p-1))) vanish).mpr ht).congr_fun
  intro i
  simp only [Function.comp_apply, Nat.succ_mul]
  rw [hit (l := i+1) (by rw [Nat.succ_mul]; omega)]
  congr 2
  omega

end
end GesselZhuang.Joint
