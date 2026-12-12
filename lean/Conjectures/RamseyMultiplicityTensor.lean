import Conjectures.RamseyMultiplicityTensor.Evaluation
import Conjectures.RamseyMultiplicityTensor.Independent

/-!
# Weighted Abelian-Cayley counterexamples

Even-Zohar–Feinstein §8, see results/ramsey-multiplicity-tensor/SOURCE.tex.
This concerns optimality of the specific family W on Abelian groups,
not optimality within a restricted class of splittings or unrestricted c₄.

V n = (X 6 × X n) × Fin 3, with pointwise xor and modular addition.
The edge weights V4, V5 and W are defined on differences. See `rule`
for the tensor-base interpretation and `Rows` for the special rows.
`randomMean` uses the full product law over unordered pairs. `expectation`
and `limit` reduce it to the rooted statistic with repeated block labels.

Proof map:
* `reduction` expands the two colours into signed correlations and evaluates
  the ternary and quadratic-sign factors. `count` converts those correlations
  to sparse sums over binary vectors.
* CertA and CertD check the two numerator tables. For the bivariate identity,
  CertW packs each monomial in the blue variables 1−γ,1−δ at radix 2^40,
  exponent i+7j. CertO measures the sum of coefficients to exclude carries;
  `Terms.unique` justifies decoding. `exactW` is a polynomial identity on ℝ².
* `floor` certifies the tangent lower bound by a rational Taylor expansion.
-/

namespace RamseyTensor
open Filter Topology

theorem counterexamples :
    Fintype.card (V 4) = 3072 ∧ Fintype.card (V 5) = 6144 ∧
    Valid V4 ∧ Valid V5 ∧
    Tendsto (randomMean V4 (validV false)) atTop (𝓝 (679433162988741019 / 22543424343244800000)) ∧
    Tendsto (randomMean V5 (validV true)) atTop (𝓝 (7863804753128183 / 260919263232000000)) ∧
    rooted V4 < 30138863 / 10^9 ∧ rooted V5 < 30138844 / 10^9 ∧
    ∀ (g d : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1),
      Valid (W g d) ∧ Tendsto (randomMean (W g d) (validW hg hd)) atTop (𝓝 (poly g d / 3072^3)) ∧
      30138877991 / 10^12 < rooted (W g d) ∧
      rooted V4 < rooted (W g d) ∧ rooted V5 < rooted (W g d) := by
  have v4 : Valid V4 := validV false
  have v5 : Valid V5 := validV true
  refine ⟨by norm_num [V, Y, Fintype.card_prod], by norm_num [V, Y, Fintype.card_prod],
    v4, v5, exactV4 ▸ randomLimit V4 v4, exactV5 ▸ randomLimit V5 v5, by norm_num [exactV4],
    by norm_num [exactV5], ?_⟩
  intro g d hg hd
  have w := validW hg hd
  have t := randomLimit (W g d) w
  rw [exactW] at t
  have bound : 30138877991 / 10^12 < rooted (W g d) := by
    rw [exactW, lt_div_iff₀ (by norm_num), mul_comm]
    exact floor g d hg hd
  exact ⟨w, t, bound, lt_trans (by norm_num [exactV4]) bound, lt_trans (by norm_num [exactV5]) bound⟩

end RamseyTensor
