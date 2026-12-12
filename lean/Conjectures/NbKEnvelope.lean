import Conjectures.NbKProfile

/-! Quantitative necessity in the finite mass optimization, keeping
track of the linear toll per uncovered vertex. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false


namespace Profile

variable {ι : Type*} [Fintype ι] {p : Profile ι} {n b c E ε : ℝ}

/-- n is the order, b the number of uncovered vertices outside the
regions, c the price per such vertex in scaled resistance, E the
deficit from n³/297 plus the uniform quadratic allowance. -/
structure Envelope (p : Profile ι) (n b c E : ℝ) : Prop where
  order : 0 < n
  size : p.T ≤ n
  uncovered : 0 ≤ b
  count : b ≤ n
  price : 0 < c
  cheap : c ≤ 1
  bound : n^3/297 - E ≤ ((2*(n-p.T) - c*b)/11)*p.F + c*b*n^2/2200

namespace Envelope

theorem sparse (e : p.Envelope n b c E) (hs : p.F ≤ n^2/100) : n^3/1000 ≤ E := by
  have hc : c*b ≤ n := (mul_le_of_le_one_left e.uncovered e.cheap).trans e.count
  have hn := e.order.le
  linarith only [e.bound, mul_le_mul_of_nonneg_right hc (sq_nonneg n),
    mul_le_mul_of_nonneg_left hs hn, mul_nonneg p.T_nn p.F_nn,
    mul_nonneg (mul_nonneg e.price.le e.uncovered) p.F_nn, pow_nonneg hn 3]

theorem dense (e : p.Envelope n b c E) (hd : n^2/100 ≤ p.F) :
    n*(p.T - 2*n/3)^2/132 + 2*(n-p.T)*p.gap/11 + c*b*n^2/2200 ≤ E := by
  unfold gap
  linarith only [e.bound, mul_le_mul_of_nonneg_left hd (mul_nonneg e.price.le e.uncovered),
    mul_nonneg p.T_nn (sq_nonneg (p.T - 2*n/3))]

theorem nonneg (e : p.Envelope n b c E) : 0 ≤ E := by
  rcases le_total p.F (n^2/100) with h | h
  · exact (div_nonneg (pow_nonneg e.order.le _) (by norm_num)).trans (e.sparse h)
  · linarith only [e.dense h, mul_nonneg e.order.le (sq_nonneg (p.T - 2*n/3)),
      mul_nonneg (sub_nonneg.mpr e.size) p.gap_nn,
      mul_nonneg (mul_nonneg e.price.le e.uncovered) (sq_nonneg n)]

/-- Necessary inequalities away from the sparse regime. -/
structure Tight (p : Profile ι) (n b c E : ℝ) : Prop extends p.Envelope n b c E where
  positive : 0 < p.F
  toll : c*b*n^2 ≤ 2200*E
  region : n*(p.T - 2*n/3)^2 ≤ 132*E
  below : 0 < p.T
  above : p.T ≤ 3*n/4
  mix : n*p.gap ≤ 22*E

theorem tight (e : p.Envelope n b c E) (he : 100000 * E ≤ n^3) :
    Tight p n b c E := by
  have hn := e.order
  have hd : n^2/100 < p.F := by
    by_contra! hle
    linarith only [e.sparse hle, he, pow_pos hn 3]
  have hb := e.dense hd.le
  have hn1 := mul_nonneg hn.le (sq_nonneg (p.T - 2*n/3))
  have hn2 := mul_nonneg (sub_nonneg.mpr e.size) p.gap_nn
  have hn3 := mul_nonneg (mul_nonneg e.price.le e.uncovered) (sq_nonneg n)
  have ht : n*(p.T-2*n/3)^2 ≤ 132*E := by linarith only [hb, hn2, hn3]
  have hhi : p.T ≤ 3*n/4 := by
    by_contra! hh
    have hu : (n/12)^2 ≤ (p.T-2*n/3)^2 := by
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    linarith only [ht, he, mul_le_mul_of_nonneg_left hu hn.le, pow_pos hn 3]
  have hlo : 0 < p.T := by
    by_contra! hh
    have hz := le_antisymm hh p.T_nn
    rw [hz] at ht
    linarith only [ht, he, pow_pos hn 3]
  refine ⟨e, by linarith [sq_nonneg n], ?_, ht, hlo, hhi, ?_⟩
  · linarith only [hb, hn1, hn2]
  · linarith only [hb, hn1, hn3, mul_le_mul_of_nonneg_right hhi p.gap_nn]

theorem Tight.missing (e : Tight p n b c E) (i : ι) :
    n*(p.k i ^ 2 - p.w i) ≤ 1760*E := by
  have hl : p.k i ^ 2 - p.w i ≤ 80*p.gap := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos e.below)
    linarith only [p.stability i,
      mul_nonneg (mul_nonneg (p.kn i) e.below.le) (sq_nonneg (p.k i - p.T/2))]
  linarith only [e.mix, mul_le_mul_of_nonneg_left hl e.order.le]

theorem Tight.sizes (e : Tight p n b c E) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (i : ι) (hi : ε*n ≤ p.k i) :
    ε*n*(p.k i - n/3)^2 ≤ 3600*E := by
  have hl : p.k i * (p.k i - p.T/2)^2 ≤ 80*p.T*p.gap := by
    apply le_of_mul_le_mul_left _ e.below
    linarith only [p.stability i, mul_nonneg (sq_nonneg p.T) (sub_nonneg.mpr (p.cap i))]
  have hh : ε*n*(p.k i-p.T/2)^2 ≤ 1760*E := by
    linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg (p.k i-p.T/2)), hl, e.mix,
      mul_le_mul_of_nonneg_right e.size p.gap_nn]
  have ht := mul_le_mul_of_nonneg_left e.region he
  have hu : (p.k i - n/3)^2 ≤ 2*(p.k i-p.T/2)^2 + (p.T-2*n/3)^2/2 := by
    linarith only [sq_nonneg (p.k i-p.T+n/3)]
  have hn := e.toEnvelope.nonneg
  linarith only [hh, ht, mul_le_mul_of_nonneg_left hu (mul_nonneg he e.order.le),
    mul_le_mul_of_nonneg_right he' hn, hn]

theorem Tight.pair (e : Tight p n b c E) : ∃ i j : ι, i ≠ j := by
  by_contra! h
  have he (i : ι) : p.S = p.w i :=
    sum_eq_single_of_mem i (mem_univ i) (fun j _ hn => (hn (h j i)).elim)
  have hz : p.S^2 = ∑ i, p.w i ^ 2 := by
    calc
      _ = ∑ i, p.w i * p.S := by rw [← sum_mul, sq]; rfl
      _ = _ := sum_congr rfl fun i _ => by rw [he i, sq]
  have hf := e.positive
  simp [F, hz] at hf

/-- Two regions, not merely two regions of non-negligible size. -/
theorem two (e : p.Envelope n b c E) (he : 0 < ε) (he' : ε ≤ 1)
    (hi : ∀ i, ε*n ≤ p.k i) (small : 1000000 * E ≤ ε*n^3) :
    ∃ i j : ι, i ≠ j ∧ ∀ z, z = i ∨ z = j := by
  classical
  have hn := e.order
  have ht := e.tight (by linarith only [small, e.nonneg,
    mul_le_mul_of_nonneg_right he' (pow_nonneg hn.le 3)])
  have hbig (i : ι) : n/4 < p.k i := by
    by_contra! hle
    have hu : (n/12)^2 ≤ (p.k i-n/3)^2 := by
      rw [← neg_sq (p.k i - n/3)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    linarith only [ht.sizes he.le he' i (hi i), small,
      mul_le_mul_of_nonneg_left hu (mul_pos he hn).le,
      mul_pos he (pow_pos hn 3)]
  obtain ⟨i,j,hij⟩ := ht.pair
  refine ⟨i,j,hij,fun z => ?_⟩
  by_contra! hz
  have le : (∑ x ∈ ({z,i,j} : Finset ι), p.k x) ≤ p.T :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => p.kn x)
  simp [hz.1, hz.2, hij] at le
  linarith only [hbig z, hbig i, hbig j, ht.above, le]

end Envelope
end Profile
end NbK
