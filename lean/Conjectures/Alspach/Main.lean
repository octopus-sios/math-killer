import Conjectures.Alspach.Scale

/-!
# Alspach's orthogonal matching problem with sublogarithmic vertex surplus

See `results/alspach-delcourt-postle-two-factor-rainbow/SOURCE.tex` for the
conjecture and `PROOF.md` for the vertex-surplus theorem. The Lean proof
takes a direct route through the undirected factor system.

* `I` indexes the colours, `V` the vertices, and `e i x y` means that
  the edge xy has colour i. `Factors` imposes symmetry, irreflexivity,
  degree exactly two for each colour at *every* vertex, and uniqueness
  of the colour of any edge. Thus these are precisely the decompositions
  into spanning 2-factors; the union has degree 2 |I| by
  `Factors.neigh_card`.
* `Rainbow` asks for a pair of endpoints of an actual edge from every
  factor with pairwise disjoint endpoint sets.
* The theorem is not a proof of the conjecture without surplus.
-/

open Finset
open scoped Classical
namespace Alspach

theorem sufficient {I V : Type*} [Fintype I] [Fintype V] {e : I → V → V → Prop}
    (h : Factors e) {d N A : ℕ} (di : Fintype.card I = d) (nv : Fintype.card V = N)
    (hA : 10^40 ≤ A) (hd : growth A < d)
    (hn : 2*(d:ℝ) + 10^37 * (Real.log d / Real.log (Real.log d)) ≤ N) :
    Rainbow e := by
  by_cases hi : 4*d ≤ N
  · exact large h (by omega) (by omega)
  obtain ⟨r,ar,low,high⟩ := choose_scale hA hd
  have hr := hA.trans ar
  obtain ⟨_,log⟩ := log_bounds hr low high
  have ord : 2*d + 4*(10^30*(4*(2+2*(16 * (r+1)^8)))) ≤ N := by
    have pr : (1:ℝ) ≤ (r:ℝ)+1 := by simp
    have o : 2*(d:ℝ) + 4*(10^30*(4*(2+2*(16 * ((r:ℝ)+1)^8)))) ≤ N := by
      linarith [show (1:ℝ) ≤ ((r:ℝ)+1)^8 from one_le_pow₀ pr]
    exact_mod_cast o
  have size := (le_of_not_ge hi).trans high
  obtain ⟨i,f,t,a,b,q⟩ := finite_scale (plenty hr low) size ord
  exact finite_rainbow h di nv (le_of_not_ge hi) q

/-- Absolute constants for a *full* rainbow matching. -/
theorem sublog_surplus :
    ∃ (C : ℝ) (d₀ : ℕ), 0 < C ∧
    ∀ (I V : Type*) [Fintype I] [Fintype V] (e : I → V → V → Prop),
      Factors e → d₀ ≤ Fintype.card I →
      2*(Fintype.card I : ℝ) +
        C * (Real.log (Fintype.card I) / Real.log (Real.log (Fintype.card I))) ≤
          Fintype.card V →
      Rainbow e := by
  obtain ⟨A,hA⟩ : ∃ A : ℕ, 10^40 ≤ A := ⟨_,le_rfl⟩
  refine ⟨10^37, growth A + 1, by positivity, ?_⟩
  intro I V _ _ e h hd hn
  exact sufficient h rfl rfl hA (Nat.lt_of_succ_le hd) hn

end Alspach
