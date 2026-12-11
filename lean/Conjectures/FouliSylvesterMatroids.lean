import Conjectures.FouliSylvesterMatroids.GMA
import Conjectures.FouliSylvesterMatroids.Syzygy
import Mathlib.LinearAlgebra.LinearIndependent.Defs

namespace FouliSylvesterMatroids
noncomputable section

/-- The point presentation of §2.4: quotient by all polynomial relations
of the graded flat basis over the rationals. -/
def mobiusIdeal (N : Matroid Point) : Ideal S :=
  Ideal.span (LinearMap.ker (flatEvaluation N) : Set S)

abbrev GradedMobiusAlgebra (N : Matroid Point) := S ⧸ mobiusIdeal N

theorem mobiusIdeal_eq : mobiusIdeal M = quadrics := by
  unfold mobiusIdeal
  rw [← presentation_exact]
  exact Submodule.span_eq _

theorem range_differential : LinearMap.range differential = mobiusIdeal M := by
  rw [mobiusIdeal_eq]
  exact Finsupp.range_linearCombination S

/-- Read the coefficient of the nonstandard monomial that labels a generator. -/
private def columnDual (g : Generator) : S →ₗ[ℚ] ℚ := by
  classical
  exact onMon (onPair (fun a b => if relation a b = g.val then 1 else 0))

private theorem relation_symm (a b : Point) : relation a b = relation b a := by
  unfold relation
  rw [through_comm a b, mul_comm (var a) (var b)]

private theorem columnDual_pair (g : Generator) (a b : Point) :
    columnDual g (var a * var b) = if relation a b = g.val then 1 else 0 := by
  classical
  have e : var a * var b = mon ({a} + {b}) := by simp only [mon_add, mon_point, var]
  rw [e,columnDual,onMon_mon,onPair_two]
  intro i j
  rw [relation_symm i j]

private theorem columnDual_rep (g : Generator) (a b : Point) :
    columnDual g (pairRep (through a b)) = 0 := by
  classical
  by_cases hab : a = b
  · subst b; simp [through,pairRep]
  obtain ⟨hn,_,he⟩ := ends_spec a b hab
  have hz : relation (ends (through a b)).1 (ends (through a b)).2 = 0 := by
    simp [relation,he,pairRep,hn]
  rw [pairRep, if_neg hn,columnDual_pair,hz,if_neg (Ne.symm g.property.1)]

private theorem columnDual_gen (g k : Generator) :
    columnDual g k.val = if k = g then 1 else 0 := by
  classical
  obtain ⟨a,b,hk⟩ := k.property.2
  calc
    columnDual g k.val = columnDual g (var a * var b - pairRep (through a b)) :=
      congrArg (columnDual g) hk
    _ = _ := by
      rw [map_sub,columnDual_pair,columnDual_rep,sub_zero,← hk]
      by_cases h : k = g
      · subst k; simp
      · rw [if_neg h,if_neg (fun hv => h (Subtype.ext hv))]

/-- No degree-zero relation: the distinct quadratic generators are independent in degree two. -/
theorem generators_independent : LinearIndependent ℚ (fun g : Generator => g.val) := by
  classical
  apply linearIndependent_iff'.mpr
  intro t q he g hg
  have h := congrArg (columnDual g) he
  simpa [map_sum,map_smul,columnDual_gen,smul_ite,hg] using h

/-- Linear-coefficient vectors are exactly those whose every coordinate is homogeneous of degree one. -/
theorem mem_linearTerms_iff (s : F) :
    s ∈ linearTerms ↔ ∀ g : Generator, (s g).IsHomogeneous 1 := by
  classical
  let H := MvPolynomial.homogeneousSubmodule Point ℚ 1
  constructor
  · intro h
    apply Submodule.span_induction (p := fun s _ => ∀ g : Generator, s g ∈ H) _ _ _ _ h
    · rintro _ ⟨i,j,rfl⟩ g
      by_cases he : j = g
      · subst g; rw [Finsupp.single_eq_same]; exact MvPolynomial.isHomogeneous_X ℚ i
      · rw [Finsupp.single_eq_of_ne (Ne.symm he)]; exact H.zero_mem
    · intro g; exact H.zero_mem
    · intro x y _ _ hx hy g; exact H.add_mem (hx g) (hy g)
    · intro q x _ hx g; exact H.smul_mem q (hx g)
  · intro hs
    have hs' (g : Generator) : s g ∈ MvPolynomial.homogeneousSubmodule Point ℚ 1 := hs g
    have each (g : Generator) : Finsupp.single g (s g) ∈ linearTerms := by
      have h := hs' g
      rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at h
      apply Submodule.span_induction (p := fun v _ => Finsupp.single g v ∈ linearTerms) _ _ _ _ h
      · rintro _ ⟨i,rfl⟩; exact Submodule.subset_span ⟨i,g,rfl⟩
      · simp
      · intro x y _ _ hx hy; rw [Finsupp.single_add]; exact linearTerms.add_mem hx hy
      · intro q x _ hx; rw [← Finsupp.smul_single]; exact linearTerms.smul_mem q hx
    rw [← Finsupp.sum_single s]
    exact linearTerms.sum_mem (fun g _ => each g)

/-- Even taking *all* homogeneous degree-one coefficient syzygies in the minimal
quadratic presentation does not generate the kernel over the polynomial ring. -/
theorem not_linearly_presented :
    ¬ LinearMap.ker differential ≤ Submodule.span S
      {s : F | (∀ g : Generator, (s g).IsHomogeneous 1) ∧ differential s = 0} := by
  intro h
  obtain ⟨z,_,hz,hn⟩ := nonlinear_syzygy
  apply hn
  have hz' := h (LinearMap.mem_ker.mpr hz)
  simpa only [linearSyzygies,mem_linearTerms_iff] using hz'

/-- Counterexample to Conjecture 4.1, in its first-syzygy formulation:
a simple Sylvester matroid, its quadratic flat-algebra ideal, and a
degree-four relation outside the submodule of linear first syzygies. -/
theorem conjecture_4_1_false :
    M.E = Set.univ ∧ Fintype.card Point = 15 ∧ M.eRank = 3 ∧
    (∀ a b : Point, M.Indep {a,b}) ∧
    (∀ a b : Point, a ≠ b → ∃ c : Point, c ≠ a ∧ c ≠ b ∧ M.IsCircuit {c,a,b}) ∧
    mobiusIdeal M = quadrics ∧
    (∀ g : Generator, g.val.IsHomogeneous 2) ∧
    ∃ z ∈ quadraticTerms, differential z = 0 ∧ z ∉ linearSyzygies :=
  ⟨ground,by decide,rank_three,simple,sylvester,mobiusIdeal_eq,quadratic_generators,nonlinear_syzygy⟩

end
end FouliSylvesterMatroids
