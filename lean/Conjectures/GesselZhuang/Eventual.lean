import Conjectures.GesselZhuang.EventualGrid
import Conjectures.GesselZhuang.AllRows

/-!
# Gessel–Zhuang 7.1: eventual real-rootedness at every fixed count

The conditioning count k and the choice among all seven literal
permutation sums are fixed **before** the size threshold is chosen.
The source size n corresponds to the row parameter m=n-1.
-/
namespace GesselZhuang
open Joint Filter
noncomputable section

/-- All non-elementary rows eventually attain the degree bound, with
simple real nonpositive roots, one of them zero. -/
theorem eventual_sharp (fam : Family) (k : ℕ) (hk : 3 ≤ index fam k) :
    ∀ᶠ m : ℕ in atTop,
      Good (row m fam k) ∧ ((row m fam k).map (algebraMap ℝ ℂ)).roots.Nodup ∧
      (row m fam k).natDegree = degBound m fam ∧ (row m fam k).eval 0 = 0 := by
  have hp : 0 < index fam k := by omega
  have hh := eventual_grid fam k hk (all_expansions fam k hp)
  filter_upwards [hh, eventually_ge_atTop (index fam k)] with m grid hm
  have hne := exists_stat fam k hp hm
  obtain ⟨hg,hs,hd⟩ := row_grid_test m fam k hk hne grid
  exact ⟨hg,hs,hd,(simple_origin m fam k hk hne).1⟩

/-- The fixed-count result, stated with the actual size n. The index
condition allows k=0 for peaks and left peaks and requires k≥1 for
runs and biruns. Nonemptiness is an output, not a hypothesis. -/
theorem eventual_real_rooted (fam : Family) (k : ℕ) (hk : 0 < index fam k) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (∃ p : Perm (n-1), stat fam p = k) ∧
      Good (row (n-1) fam k) ∧
      (3 ≤ index fam k →
        ((row (n-1) fam k).map (algebraMap ℝ ℂ)).roots.Nodup ∧
        (row (n-1) fam k).natDegree = degBound (n-1) fam ∧ (row (n-1) fam k).eval 0 = 0) := by
  by_cases h : 3 ≤ index fam k
  · obtain ⟨M,hM⟩ := eventually_atTop.mp (eventual_sharp fam k h)
    refine ⟨max M (index fam k) + 1, by omega, ?_⟩
    intro n hn
    obtain ⟨hg,hu⟩ := hM (n-1) (by omega)
    exact ⟨exists_stat fam k hk (by omega),hg,fun _ => hu⟩
  refine ⟨index fam k + 1, by omega, ?_⟩
  intro n hn
  have hne := exists_stat (m := n-1) fam k hk (by omega)
  exact ⟨hne, elementary_nonempty _ _ _ (by omega) hne, fun hh => (h hh).elim⟩

end
end GesselZhuang
