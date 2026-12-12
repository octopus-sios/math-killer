import Conjectures.RamseyMultiplicityTensor.Blowup
import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
## Independent random blow-ups

An outcome gives one Boolean per unordered pair. Diagonal bits may be
sampled too: they are never read when counting cliques. We prove that the
product law evaluates the expected fraction exactly as in `expected`.
-/
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset

open Filter Topology

section ProductLaw
variable {I : Type} [Fintype I] [DecidableEq I]

def bern (p : I → ℝ) (i : I) (b : Bool) : ℝ := if b then p i else 1 - p i

def law (p : I → ℝ) (ω : I → Bool) : ℝ := ∏ i, bern p i (ω i)

def matchesColour (s : Finset I) (c : Bool) (ω : I → Bool) : ℝ :=
  ∏ i ∈ s, if ω i = c then 1 else 0

theorem law_sum (p : I → ℝ) : ∑ ω, law p ω = 1 := by
  unfold law
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (bern p)]
  simp [Fintype.sum_bool, bern]

omit [DecidableEq I] in
theorem law_nonneg (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (ω : I → Bool) :
    0 ≤ law p ω := by
  apply prod_nonneg; intro i _
  unfold bern
  split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

theorem independent (p : I → ℝ) (s : Finset I) (c : Bool) :
    ∑ ω, law p ω * matchesColour s c ω = ∏ i ∈ s, bern p i c := by
  have restrict' (f : I → ℝ) : (∏ i, if i ∈ s then f i else 1) = ∏ i ∈ s, f i := by
    rw [← prod_filter]; simp
  let f := fun i b => bern p i b * (if i ∈ s then (if b = c then (1:ℝ) else 0) else 1)
  have he (ω : I → Bool) : law p ω * matchesColour s c ω = ∏ i, f i (ω i) := by
    unfold law matchesColour f
    rw [prod_mul_distrib, restrict' (fun i => if ω i = c then 1 else 0)]
  have hs (i : I) : ∑ b, f i b = if i ∈ s then bern p i c else 1 := by
    by_cases h : i ∈ s <;> cases c <;> simp [f, bern, Fintype.sum_bool, h]
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) f]
  simp_rw [hs]
  exact restrict' _
end ProductLaw

variable {D : Type} [Fintype D] [DecidableEq D]

def edges (a b c d : D) : Finset (Sym2 D) :=
  {s(b,a), s(c,a), s(d,a), s(b,c), s(b,d), s(c,d)}

omit [Fintype D] in
theorem prodEdges (f : Sym2 D → ℝ) (a b c d : D)
    (h : ¬ (a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d)) :
    ∏ i ∈ edges a b c d, f i =
    f s(b,a) * f s(c,a) * f s(d,a) * f s(b,c) * f s(b,d) * f s(c,d) := by
  simp only [not_or] at h
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
  simp [edges, Sym2.eq_iff, ab, ac, ad, bc, bd, cd, Ne.symm ab, Ne.symm ac,
    Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd, mul_assoc]

def successful (ω : Sym2 D → Bool) (a b c d : D) : ℝ :=
  distinct a b c d * (matchesColour (edges a b c d) true ω +
    matchesColour (edges a b c d) false ω)

/-- Both counts order each four-set in all 24 ways and use the same
common normalization by the fourth power of the number of vertices. -/
def density (ω : Sym2 D → Bool) :=
  av4 (successful ω) / av4 (distinct (D:=D))

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

def edgeProb (p : G → ℝ) (hp : Valid p) (k : ℕ) : Sym2 (G × Fin k) → ℝ :=
  Sym2.lift ⟨fun a b => p (a.1-b.1), fun a b => hp.1.rev a.1 b.1⟩

theorem blowupProbability (p : G → ℝ) (hp : Valid p) (k : ℕ) :
    (∀ ω, 0 ≤ law (edgeProb p hp k) ω) ∧ ∑ ω, law (edgeProb p hp k) ω = 1 := by
  refine ⟨law_nonneg _ ?_, law_sum _⟩
  intro i
  induction i using Sym2.inductionOn
  exact hp.2 _

theorem meanSuccess (p : G → ℝ) (hp : Valid p) (k : ℕ) (a b c d : G × Fin k) :
    ∑ ω, law (edgeProb p hp k) ω * successful ω a b c d = sample p k a b c d := by
  unfold successful sample distinct
  split
  · simp
  next h =>
    simp only [one_mul, mul_add, sum_add_distrib, independent]
    rw [prodEdges (fun i => bern (edgeProb p hp k) i true) _ _ _ _ h,
      prodEdges (fun i => bern (edgeProb p hp k) i false) _ _ _ _ h]
    rfl

def randomMean (p : G → ℝ) (hp : Valid p) (k : ℕ) :=
  ∑ ω, law (edgeProb p hp k) ω * density ω

omit [DecidableEq D] in
private theorem averageSum {I : Type} [Fintype I] (w : I → ℝ) (f : I → D → ℝ) :
    (∑ i, w i * A (f i)) = A (fun x => ∑ i, w i * f i x) := by
  simp only [A, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]

theorem expectation (p : G → ℝ) (hp : Valid p) : randomMean p hp = expected p := by
  funext k
  simp only [randomMean, expected, density, ← mul_div_assoc, ← sum_div, av4]
  simp_rw [averageSum, meanSuccess]

theorem randomLimit (p : G → ℝ) (hp : Valid p) :
    Tendsto (randomMean p hp) atTop (𝓝 (rooted p)) := by
  rw [expectation]; exact limit p hp

end RamseyTensor
