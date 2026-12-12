import Conjectures.GesselZhuang.Eventual
import Conjectures.GesselZhuang.FirstMixed

/-!
# Gessel–Zhuang: the fixed-count theorem and the all-size rows

One threshold suffices simultaneously for the seven families at a
fixed count. No threshold is needed in the elementary and first mixed
rows, subject only to nonemptiness. In the statements below n is the
actual size, so the permutation type is Perm (n-1).
-/
namespace GesselZhuang
open Filter
noncomputable section

/-- The non-elementary conclusion includes simplicity of every root. -/
def Conclusion (n : ℕ) (fam : Family) (k : ℕ) : Prop :=
  Good (row (n-1) fam k) ∧
  (3 ≤ index fam k →
    ((row (n-1) fam k).map (algebraMap ℝ ℂ)).roots.Nodup ∧ (row (n-1) fam k).eval 0 = 0)

/-- Source count k may be zero for peak and left-peak conditioning;
0 < index requires k ≥ 1 for the three run families. The bound N
depends only on k, not on n or the choice among (a)–(g). -/
theorem published (k : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ fam : Family, 0 < index fam k →
      (∀ n : ℕ, N ≤ n → (∃ p : Perm (n-1), stat fam p = k) ∧ Conclusion n fam k) ∧
      (∀ n : ℕ, 1 ≤ n → (index fam k ≤ 2 ∨ k = firstCount fam) →
        (∃ p : Perm (n-1), stat fam p = k) → Conclusion n fam k) := by
  let families : Finset Family := {.a, .b, .c, .d, .e, .f, .g}
  have hh : ∀ᶠ n : ℕ in atTop, ∀ fam ∈ families, 0 < index fam k →
      (∃ p : Perm (n-1), stat fam p = k) ∧ Conclusion n fam k := by
    apply (eventually_all_finset _).mpr
    intro fam _
    by_cases h : 0 < index fam k
    · obtain ⟨M,_,hm⟩ := eventual_real_rooted fam k h
      filter_upwards [eventually_ge_atTop M] with n hn
      obtain ⟨hne,hg,hs⟩ := hm n hn
      exact fun _ => ⟨hne,hg,fun hk => ⟨(hs hk).1,(hs hk).2.2⟩⟩
    exact Eventually.of_forall (fun _ hk => (h hk).elim)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hh
  refine ⟨max 1 M, le_max_left .., ?_⟩
  intro fam hk
  have hf : fam ∈ families := by cases fam <;> simp [families]
  refine ⟨fun n hn => hM n ((le_max_right ..).trans hn) fam hf hk, ?_⟩
  intro n _ h hne
  rcases h with h | rfl
  · exact ⟨elementary_nonempty _ _ _ h hne, fun ht => by omega⟩
  exact ⟨first_mixed _ _ hne, fun ht =>
    ⟨first_mixed_simple _ _ hne, (simple_origin _ _ _ ht hne).1⟩⟩

end
end GesselZhuang
