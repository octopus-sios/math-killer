import Conjectures.NbKShape

/-!
# Nonbacktracking Kemeny extrema: Li–Sun–Yang, §6

See results/nonbacktracking-kemeny-extrema/{SOURCE.tex,PROOF.md}.

* `Clock.quadratic`: explicit quadratic error at each order n ≥ 12.
* `Net.shape_of_deficit` and `Net.Shape.deficit`: uniform finite stability
  with the same scale for either clock.
* `rate`: sequence-level iff for *every* eventually ≥ 1 scale, so in
  particular for 1 ≤ h = o(n).
* `qualitative`: asymptotic extremality iff the structural errors vanish
  on the appropriate scales. No modification of the graph is allowed.

Order may vary arbitrarily along the sequence. `Clock.edge` and
`Clock.vertex` use the two original first-hit laws (NbKHit, NbKReduction).
A Net gives the neighbor sets of a finite connected simple graph. The
hypotheses of admissibility are degree ≥ 2 and some degree ≥ 3.
-/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false


open Filter Topology Net

namespace Extremal

variable {V : ℕ → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Deficit O(n²h) from the actual order-n maximum of the chosen clock. -/
def Near (G : ∀ i, Net (V i)) (c : Clock) (h : ℕ → ℝ) :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ i in atTop,
    c.maximum (Fintype.card (V i)) - c.read (G i) ≤ order (V i)^2 * (D*h i)

/-- Size errors O(√(nh)), missing O(nh) incidences, O(h) missed by
each chosen port and O(h) uncovered outside the two sets. -/
def Structured (G : ∀ i, Net (V i)) (h : ℕ → ℝ) :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ i in atTop, (G i).Shape (D*h i)

variable (G : ∀ i, Net (V i)) (adm : ∀ i, (G i).Admissible)
  (grow : Tendsto (fun i => order (V i)) atTop atTop)

include grow in
theorem large : ∀ᶠ i in atTop, 12 ≤ Fintype.card (V i) := by
  filter_upwards [grow.eventually (eventually_ge_atTop (12:ℝ))] with i hi
  unfold order at hi
  exact_mod_cast hi

include adm grow in
theorem rate (c : Clock) (h : ℕ → ℝ) (hh : ∀ᶠ i in atTop, 1 ≤ h i) :
    Near G c h ↔ Structured G h := by
  constructor
  · rintro ⟨D,hD,he⟩
    refine ⟨10^45*D, by linarith,?_⟩
    filter_upwards [large grow,he,hh] with i hn hi hu
    rw [mul_assoc]
    exact shape_of_deficit (adm i) hn c (one_le_mul_of_one_le_of_one_le hD hu) hi
  · rintro ⟨D,hD,he⟩
    refine ⟨10^45*D, by linarith,?_⟩
    filter_upwards [large grow,he,hh] with i hn hi hu
    rw [mul_assoc ((10:ℝ)^45)]
    exact Shape.deficit (adm i) hn c (one_le_mul_of_one_le_of_one_le hD hu) hi

include grow in
theorem maxima_limit (c : Clock) :
    Tendsto (fun i => c.maximum (Fintype.card (V i)) / order (V i)^3) atTop
      (𝓝 (1/297:ℝ)) := by
  have sm : Tendsto (fun i => 10^26 * (order (V i))⁻¹) atTop (𝓝 (0:ℝ)) := by
    simpa using (tendsto_inv_atTop_zero.comp grow).const_mul ((10:ℝ)^26)
  have both : ∀ᶠ i in atTop,
      |c.maximum (Fintype.card (V i)) / order (V i)^3 - 1/297| ≤
        10^26 * (order (V i))⁻¹ := by
    filter_upwards [large grow,grow.eventually (eventually_gt_atTop (0:ℝ))] with i hi hp
    let n := order (V i)
    have hn : 0 < n := hp
    let M := c.maximum (Fintype.card (V i))
    have q : |M - n^3/297| ≤ 10^26*n^2 := c.quadratic _ hi
    change |M/n^3-1/297| ≤ 10^26*n⁻¹
    rw [show M/n^3-1/297 = (M - n^3/297)/n^3 by field_simp,
      abs_div,abs_of_pos (pow_pos hn _),div_le_iff₀ (pow_pos hn _)]
    exact q.trans (le_of_eq (by field_simp))
  have lo := (tendsto_const_nhds (x := (1/297:ℝ))).sub sm
  have hi := (tendsto_const_nhds (x := (1/297:ℝ))).add sm
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [both] with i he
    linarith only [(abs_le.mp he).1]
  · filter_upwards [both] with i he
    linarith only [(abs_le.mp he).2]

/-- A common sublinear bound on all normalized structure errors.
This requires actual separating bridges and distinct clique ports. -/
def ShapeLimit (G : ∀ i, Net (V i)) :=
  ∃ h : ℕ → ℝ, Tendsto (fun i => h i / order (V i)) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, 1 ≤ h i ∧ (G i).Shape (h i)

include adm grow in
theorem qualitative (c : Clock) :
    Tendsto (fun i => c.read (G i) / order (V i)^3) atTop (𝓝 (1/297:ℝ)) ↔
      ShapeLimit G := by
  let n (i : ℕ) := order (V i)
  let M (i : ℕ) := c.maximum (Fintype.card (V i))
  let K (i : ℕ) := c.read (G i)
  have pos (i : ℕ) : 0 < n i := order_pos (adm i)
  have lim : Tendsto (fun i => M i / n i^3) atTop (𝓝 (1/297:ℝ)) := maxima_limit grow c
  constructor
  · intro l
    let h (i : ℕ) := 1 + (M i - K i) / n i^2
    have hh (i : ℕ) : 1 ≤ h i :=
      le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (c.le_maximum (adm i))) (sq_nonneg _))
    refine ⟨fun i => 10^45*h i,?_,?_⟩
    · have diff : Tendsto (fun i => M i / n i^3 - K i / n i^3) atTop (𝓝 0) := by
        simpa using lim.sub l
      have inv : Tendsto (fun i => (n i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp grow
      have zero := (inv.add diff).const_mul ((10:ℝ)^45)
      simp only [add_zero,mul_zero] at zero
      apply zero.congr'
      filter_upwards with i
      change 10^45*((n i)⁻¹ + (M i / n i^3 - K i / n i^3)) = 10^45*h i / n i
      unfold h
      field_simp [(pos i).ne']
      <;> ring
    · filter_upwards [large grow] with i hi
      refine ⟨by linarith [hh i], shape_of_deficit (adm i) hi c (hh i) ?_⟩
      change M i-K i ≤ n i^2 * (1+(M i-K i)/n i^2)
      rw [mul_add,mul_one,mul_div_cancel₀ _ (pow_ne_zero _ (pos i).ne')]
      linarith [sq_nonneg (n i)]
  · rintro ⟨h,lh,hs⟩
    have low : Tendsto (fun i => M i/n i^3 - 10^45*(h i/n i)) atTop (𝓝 (1/297:ℝ)) := by
      simpa using lim.sub (lh.const_mul ((10:ℝ)^45))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low lim ?_ ?_
    · filter_upwards [large grow,hs] with i hi he
      have q : M i - K i ≤ n i^2 * (10^45 * h i) := Shape.deficit (adm i) hi c he.1 he.2
      change M i/n i^3 - 10^45*(h i/n i) ≤ K i/n i^3
      apply le_of_mul_le_mul_right _ (pow_pos (pos i) 3)
      rw [sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ (pos i).ne'),
        div_mul_cancel₀ _ (pow_ne_zero _ (pos i).ne'),
        show 10^45*(h i/n i)*n i^3 = n i^2*(10^45*h i) by field_simp [(pos i).ne']]
      linarith only [q]
    · filter_upwards with i
      exact div_le_div_of_nonneg_right (c.le_maximum (adm i)) (pow_pos (pos i) 3).le

end Extremal
end NbK
