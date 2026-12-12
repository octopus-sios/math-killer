import Conjectures.NbKLower

/-! Exact finite optimization of the between-region mass in the upper bound.
Using the same quartic polynomial twice yields both the optimum and
individual error bounds with no compactness or subsequences. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false


/-- Region orders k and twice the internal edge counts w. -/
structure Profile (ι : Type*) where
  k : ι → ℝ
  w : ι → ℝ
  kn : ∀ i, 0 ≤ k i
  wn : ∀ i, 0 ≤ w i
  cap : ∀ i, w i ≤ k i ^ 2

namespace Profile
variable {ι : Type*} [Fintype ι] (p : Profile ι)

def T := ∑ i, p.k i
def S := ∑ i, p.w i
def F := (p.S^2 - ∑ i, p.w i ^ 2) / (2 * p.S)
def gap := p.T^2 / 8 - p.F
def cost (q : ℝ) (i : ι) := p.w i ^ 2 - 3*q^2 * p.w i + 2*q^3 * p.k i

theorem T_nn : 0 ≤ p.T := sum_nonneg fun i _ => p.kn i
theorem S_nn : 0 ≤ p.S := sum_nonneg fun i _ => p.wn i
theorem k_le (i : ι) : p.k i ≤ p.T :=
  single_le_sum (f := p.k) (fun j _ => p.kn j) (mem_univ i)
theorem w_le (i : ι) : p.w i ≤ p.S :=
  single_le_sum (f := p.w) (fun j _ => p.wn j) (mem_univ i)

theorem mass_le : p.S ≤ p.T^2 := by
  calc
    _ ≤ ∑ i, p.k i * p.T := sum_le_sum fun i _ => (p.cap i).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_left (p.k_le i) (p.kn i))
    _ = _ := by rw [← sum_mul, sq]; rfl

theorem F_nn : 0 ≤ p.F := by
  apply div_nonneg _ (by linarith [p.S_nn])
  refine sub_nonneg.mpr (le_trans ?_ (show (∑ i, p.w i * p.S) ≤ p.S^2 by
    rw [← sum_mul, sq]; exact le_rfl))
  exact sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (p.w_le i) (p.wn i)

theorem F_eq : 2 * p.S * p.F = p.S^2 - ∑ i, p.w i ^ 2 := by
  rcases p.S_nn.eq_or_lt with h | h
  · have hz (i : ι) : p.w i = 0 := le_antisymm ((p.w_le i).trans h.ge) (p.wn i)
    simp [← h, hz]
  · unfold F
    field_simp

theorem F_le : 2*p.F ≤ p.S := by
  rcases p.S_nn.eq_or_lt with h | h
  · simp [F, ← h]
  apply le_of_mul_le_mul_left _ h
  linarith only [p.F_eq, show 0 ≤ ∑ i, p.w i ^ 2 from sum_nonneg fun _ _ => sq_nonneg _]

theorem root_le (i : ι) : Real.sqrt (p.w i) ≤ p.k i :=
  (Real.sqrt_le_iff).mpr ⟨p.kn i, p.cap i⟩

theorem cost_eq (q : ℝ) (i : ι) :
    let x := Real.sqrt (p.w i)
    p.cost q i = x * (x-q)^2 * (x+2*q) + 2*q^3*(p.k i - x) := by
  dsimp only [cost]
  generalize he : Real.sqrt (p.w i) = x
  have hx : x^2 = p.w i := he ▸ Real.sq_sqrt (p.wn i)
  rw [← hx]
  ring

theorem cost_nn {q : ℝ} (hq : 0 ≤ q) (i : ι) : 0 ≤ p.cost q i := by
  rw [p.cost_eq]
  have hx := Real.sqrt_nonneg (p.w i)
  exact add_nonneg
    (mul_nonneg (mul_nonneg hx (sq_nonneg _)) (by linarith))
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hq 3)) (sub_nonneg.mpr (p.root_le i)))

theorem sum_cost (q : ℝ) :
    (∑ i, p.cost q i) = (p.S^2 - 2*p.S*p.F) - 3*q^2*p.S + 2*q^3*p.T := by
  have he : ∑ i, p.w i ^ 2 = p.S^2 - 2*p.S*p.F := by linarith only [p.F_eq]
  simp only [cost, sum_add_distrib, sum_sub_distrib, ← mul_sum, he]
  rfl

theorem square_bound : (p.S - p.T^2/2)^2 ≤ 2*p.T^2*p.gap := by
  rcases p.S_nn.eq_or_lt with hz | hs
  · simp only [gap, F, ← hz, mul_zero, div_zero, sub_zero]; exact le_of_eq (by ring)
  have ht : 0 < p.T := lt_of_le_of_ne p.T_nn (fun e => by
    have := p.mass_le; rw [← e] at this; linarith)
  let q := p.S / p.T
  have eq : q * p.T = p.S := div_mul_cancel₀ _ ht.ne'
  have hn : 0 ≤ ∑ i, p.cost q i := sum_nonneg fun i _ => p.cost_nn (div_nonneg hs.le ht.le) i
  rw [p.sum_cost] at hn
  have hq : 0 ≤ p.S - 2*p.F - q^2 := by
    apply nonneg_of_mul_nonneg_right _ hs
    linarith only [hn, congrArg (fun z => q^2 * z) eq]
  unfold gap
  linarith only [mul_nonneg (sq_nonneg p.T) hq, congrArg (fun z => z^2) eq]

theorem gap_nn : 0 ≤ p.gap := by
  rcases p.T_nn.eq_or_lt with ht | ht
  · have hs : p.S = 0 := by nlinarith [p.mass_le, p.S_nn]
    simp [gap, F, hs, ← ht]
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans p.square_bound)
    (mul_pos (by norm_num) (sq_pos_of_pos ht))

theorem optimum : p.F ≤ p.T^2/8 := sub_nonneg.mp p.gap_nn

theorem individual (i : ι) : p.cost (p.T/2) i ≤ 4*p.T^2*p.gap := by
  have he := single_le_sum (f := p.cost (p.T/2))
    (fun j _ => p.cost_nn (div_nonneg p.T_nn (by norm_num)) j) (mem_univ i)
  rw [p.sum_cost] at he
  have hm := mul_le_mul_of_nonneg_right p.mass_le p.gap_nn
  have hg := p.square_bound
  unfold gap at hm hg ⊢
  linarith only [he, hm, hg]

private theorem scalar_cost {x k t : ℝ} (hx : 0 ≤ x) (hk : x ≤ k) (ht : k ≤ t) :
    t^2 * (k^2 - x^2) + k*t*(k-t/2)^2 ≤
      20 * (x*(x-t/2)^2*(x+t) + 2*(t/2)^3*(k-x)) := by
  have hn : 0 ≤ t := by linarith
  have hd : 0 ≤ k-x := by linarith
  have h1 : t^2 * (k^2 - x^2) ≤ 2*t^3*(k-x) := by
    linarith only [mul_nonneg (sq_nonneg t) (mul_nonneg hd
      (show 0 ≤ 2*t-k-x by linarith))]
  have h2 : (k-t/2)^2 ≤ t^2 := by
    nlinarith [mul_nonneg (show 0 ≤ k by linarith) (sub_nonneg.mpr ht)]
  have h3 : x*t*(k-x)^2 ≤ t^3*(k-x) := by
    have hh : x*(k-x) ≤ t*t := mul_le_mul (hk.trans ht) (by linarith) hd hn
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hn hd)]
  have h4 : (k-t/2)^2 ≤ 2*(x-t/2)^2 + 2*(k-x)^2 := by
    linarith only [sq_nonneg (x-t/2-(k-x))]
  linarith only [h1, h3, mul_le_mul_of_nonneg_left h2 (mul_nonneg hd hn),
    mul_le_mul_of_nonneg_left h4 (mul_nonneg hx hn),
    mul_nonneg (sq_nonneg x) (sq_nonneg (x-t/2)),
    mul_nonneg (mul_nonneg hx hn) (sq_nonneg (x-t/2))]

/-- Joint error estimate valid also for tiny regions: their squared
size error is weighted by their fraction of the total region size. -/
theorem stability (i : ι) :
    p.T^2 * (p.k i ^ 2 - p.w i) + p.k i * p.T * (p.k i - p.T/2)^2 ≤
      80 * p.T^2 * p.gap := by
  have he := p.individual i
  rw [p.cost_eq] at he
  have hq := scalar_cost (Real.sqrt_nonneg (p.w i)) (p.root_le i) (p.k_le i)
  rw [Real.sq_sqrt (p.wn i)] at hq
  linarith only [he, hq]

end Profile
end NbK
