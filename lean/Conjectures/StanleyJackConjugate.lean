import Conjectures.StanleyJackReciprocal
import Conjectures.StanleyJackComplete
import Conjectures.StanleyJackCrossing

/-! Jack duality for arbitrary diagrams. The cross pairing is triangular
by signed exchange, and both bases are orthogonal. Its diagonal is
fixed by the coefficient at the all-ones cycle type. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Power

variable {n : ℕ} {p q : Rows N}

theorem flip_shape (hp : p ∈ shapes N n) (hn : n ≤ N) : flipRows p ∈ shapes N n := by
  obtain ⟨_,he⟩ := mem_shapes.mp hp
  exact mem_shapes.mpr ⟨flip_mono p,(flip_boxes p (by omega)).trans he⟩

theorem flip_twice_shape (hp : p ∈ shapes N n) (hn : n ≤ N) :
    flipRows (flipRows p) = p := by
  obtain ⟨hm,he⟩ := mem_shapes.mp hp
  exact flip_twice _ hm (by omega)

theorem cross_dominance (hp : p ∈ shapes N n) (hq : q ∈ shapes N n)
    (h : scalar α (scaled n p) (dual (scaled n q)) ≠ 0) :
    Dominated (flipRows p) q := by
  refine signed_dominance (cycles_triangular _ (mem_shapes.mp hp).1)
    (cycles_triangular _ (mem_shapes.mp hq).1) rev ?_
  intro hz
  apply h
  rw [signed_eval,inverted_scaled]
  unfold scaled
  rw [scalar_scale,scalar_swap,scalar_scale,scalar_swap,monic,scalar_encode]
  rw [signed,(mem_shapes.mp hp).2] at hz
  rw [hz]; ring

theorem pin (hn : n+n ≤ N) (hp : p ∈ shapes N n) (g : Power.Sym Q n)
    (hg : g (ones n) = 1)
    (ho : ∀ t ∈ shapes N n, t ≠ p → scalar α (scaled n t) g = 0) :
    g = scaled n p := by
  let c := scalar α (scaled n p) g / (H p * H' p)
  have he : g = fun ρ => c * scaled n p ρ := by
    refine scalar_ext n hn fun t ht => ?_
    conv_rhs => rw [scalar_swap,scalar_scale,scalar_swap]
    by_cases h : t = p
    · subst t
      rw [scaled_norm n hn hp]
      exact (div_mul_cancel₀ _ (mul_ne_zero (H_ne _) (H'_ne _))).symm
    · rw [ho t ht h,scalar_scaled n hn ht hp (Ne.symm h),mul_zero]
  have hc := congrFun he (ones n)
  simp only [hg,integral_normalization n hn hp,mul_one] at hc
  rw [he,← hc]
  simp

/-- Literal equality of integral Jack vectors in the defining power
basis; there are no hypotheses about spectra or multiplicities. -/
theorem jack_dual (n : ℕ) (hn : n+n ≤ N) {q : Rows N} (hq : q ∈ shapes N n) :
    dual (scaled n q) = scaled n (flipRows q) := by
  induction q using (measure (score (N := N))).wf.induction with
  | h q ih =>
    refine pin hn (flip_shape hq (by omega)) _ ?_ ?_
    · rw [dual,transpose_ones _ alpha_generic.nonzero,inverted,
        integral_normalization n hn hq,map_one]
    intro p hp hne
    by_contra h
    have hd := cross_dominance hp hq h
    have ht : flipRows p ≠ q := by
      intro he
      exact hne (by rw [← he,flip_twice_shape hp (by omega)])
    have hf := flip_shape hp (by omega)
    have he := ih _ (score_lt_of_dom hd ht) hf
    rw [flip_twice_shape hp (by omega)] at he
    apply h
    rw [← he,dual_scalar,scalar_scaled n hn hf hq ht.symm,map_zero,mul_zero]

theorem near_dual (r n : ℕ) (hn : r+2+n+(r+2+n) ≤ N)
    (hp : p ∈ shapes N n) (hq : q ∈ shapes N (r+2+n)) :
    scalar α (Power.mul (nearRow α r) (scaled n (flipRows p)))
        (scaled (r+2+n) (flipRows q)) =
      α^(2*(r+2+n)) * rev (scalar α (Power.mul (near α r) (scaled n p))
        (scaled (r+2+n) q)) := by
  rw [← inverted_near,← jack_dual n (by omega) hp,← jack_dual _ hn hq,dual_structure]

end
end StanleyJackNearPieri.Exchange
