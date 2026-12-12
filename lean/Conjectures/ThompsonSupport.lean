import Conjectures.ThompsonLoops

/-! A consecutive-support argument. This includes disjoint supports. -/
namespace ThompsonCyclicMatrix
open Finset Equiv

variable {ι K : Type*} [Field K] [DecidableEq ι] [Fintype ι] {u v : ι → K}

lemma tiny (h : Fintype.card ι ≤ 1) : Good u v :=
  ⟨1, fun _ => h.trans (by omega)⟩

omit [Fintype ι] in
private lemma prepare [Nonempty ι] (v : ι → K) (s : Finset ι) :
    ∃ a : Layout s, ∃ d ≤ #s,
      (∀ i ∈ s, v i ≠ 0 → ∃ t < d, a.atPos t = i) ∧
      (∀ t < d, v (a.atPos t) ≠ 0) := by
  classical
  let t := s.filter (fun i => v i ≠ 0)
  have ht : t ⊆ s := filter_subset _ _
  let a := Layout.any t
  let b := Layout.any (s \ t)
  let c := a.append b disjoint_sdiff_self_right
  have he : t ∪ s \ t = s := union_sdiff_of_subset ht
  suffices ∃ a : Layout (t ∪ s \ t), ∃ d ≤ #(t ∪ s \ t),
      (∀ i ∈ t ∪ s \ t, v i ≠ 0 → ∃ m < d, a.atPos m = i) ∧
      (∀ m < d, v (a.atPos m) ≠ 0) by rwa [he] at this
  refine ⟨c, #t, card_le_card subset_union_left, ?_, ?_⟩
  · intro i hi hv
    rw [he] at hi
    obtain ⟨m, hm, he⟩ := a.covers (mem_filter.mpr ⟨hi,hv⟩)
    exact ⟨m, hm, by simpa [c, Layout.append, hm] using he⟩
  · intro m hm
    simpa [c, Layout.append, hm] using (mem_filter.mp (a.mem m hm)).2

omit [Fintype ι] [DecidableEq ι] in
private lemma fixed {s : Finset ι} (a : Layout s) {d : ℕ}
    (hd : d ≤ #s) (ha : ∀ i ∈ s, v i ≠ 0 → ∃ t < d, a.atPos t = i)
    (hu : ∀ t < d, v (a.atPos t) ≠ 0)
    {σ : Perm ι} (hr : a.Runs σ) {x : ι → K} {z c w : K}
    (hx : Recurs σ u x z c) (hw : ∀ i, v i ≠ 0 → u i = w)
    (he : (z - 1) * x (a.atPos 0) = w * c) :
    ∀ i ∈ s, v i ≠ 0 → x (σ i) = x (a.atPos 0) := by
  have hh (t : ℕ) (ht : t < d) : x (a.atPos t) = x (a.atPos 0) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have h := a.at_step hr hx (show t+1 < #s by omega)
      rw [ih (by omega), hw _ (hu _ (by omega)), ← he] at h
      linear_combination h
  intro i hi hv
  obtain ⟨t, ht, rfl⟩ := ha i hi hv
  have h := hx (a.atPos t)
  rw [hh t ht, hw _ hv, ← he] at h
  linear_combination h

omit [DecidableEq ι] in
private lemma charge_eq {σ : Perm ι} {x : ι → K} {w : K}
    (h : ∀ i, v i ≠ 0 → x (σ i) = w) :
    charge v σ x = (∑ i, v i) * w := by
  rw [charge, sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hv : v i = 0
  · rw [hv, zero_mul, zero_mul]
  · rw [h i hv]

omit [DecidableEq ι] in
private lemma off_resonance {σ : Perm ι} {x : ι → K} {z w : K} {i : ι}
    (hz : z ≠ 1 + w * ∑ i, v i)
    (he : (z-1) * x i = w * charge v σ x)
    (h : ∀ j, v j ≠ 0 → x (σ j) = x i) :
    x i = 0 ∧ charge v σ x = 0 := by
  rw [charge_eq h] at he ⊢
  have hx : x i = 0 := by
    apply (mul_eq_zero.mp (show (z - (1 + w * ∑ i, v i)) * x i = 0 by
      linear_combination he)).resolve_left (sub_ne_zero.mpr hz)
  simp [hx]

theorem supported [Nonempty ι] {w : K} (hw : ∀ i, v i ≠ 0 → u i = w) : Good u v := by
  classical
  by_cases hn : Fintype.card ι ≤ 1
  · exact tiny hn
  let r := 1 + w * ∑ i, v i
  by_cases he : w = 0 ∨ r^Fintype.card ι ≠ 1 ∨ ¬∃ i, v i ≠ 0
  · obtain ⟨a, d, hd, ha, hu⟩ := prepare v univ
    apply good_of_test u v a.cycle
    intro z
    by_cases hz : z^Fintype.card ι = 1
    · by_cases hf : w = 0 ∨ ¬∃ i, v i ≠ 0
      · refine ⟨LinearMap.proj (a.atPos 0), fun x hx hx0 => ?_⟩
        change x (a.atPos 0) = 0 at hx0
        have hc : charge v a.cycle x = 0 := by
          have h : ∀ i, v i ≠ 0 → x (a.cycle i) = x (a.atPos 0) := by
            intro i hi
            have hh := hf.resolve_right (fun h => h ⟨i,hi⟩)
            exact fixed a hd ha hu a.runs hx hw (by rw [hh, hx0, zero_mul, mul_zero]) i
              (mem_univ _) hi
          rw [charge_eq h, hx0, mul_zero]
        exact funext (fun i => a.vanish a.runs hx hc (.inl hx0) _ (mem_univ i))
      have hr : z ≠ r := fun e => by
        rw [e] at hz
        exact hf (he.imp_right fun h => h.resolve_left (not_not.mpr hz))
      refine ⟨(z-1) • LinearMap.proj (a.atPos 0) - w • chargeMap v a.cycle,
        fun x hx hx0 => ?_⟩
      change (z-1) * x (a.atPos 0) - w * charge v a.cycle x = 0 at hx0
      have hh := fixed a hd ha hu a.runs hx hw (sub_eq_zero.mp hx0)
      obtain ⟨h0, hc⟩ := off_resonance hr (sub_eq_zero.mp hx0) (fun i => hh i (mem_univ _))
      exact funext (fun i => a.vanish a.runs hx hc (.inl h0) _ (mem_univ i))
    · exact ⟨chargeMap v a.cycle, fun x hx hc =>
        funext (fun i => a.vanish a.runs hx hc (.inr (by simpa using hz)) _ (mem_univ i))⟩
  push Not at he
  obtain ⟨hw0, hr, i, hi⟩ := he
  let s : Finset ι := {i}
  obtain ⟨a, d, hd, ha, hu⟩ := prepare v sᶜ
  let σ := a.cycle
  have hσ : σ i = i := a.skip (by simp [s])
  apply good_of_test u v σ
  intro z
  have aux {x : ι → K} (hx : Recurs σ u x z (charge v σ x)) :
      (z-1) * x i = w * charge v σ x := by
    have h := hx i
    rw [hσ, hw i hi] at h
    linear_combination -h
  have vanish {x : ι → K} (hx : Recurs σ u x z (charge v σ x))
      (hc : charge v σ x = 0)
      (ht : x (a.atPos 0) = 0 ∨ z^#sᶜ ≠ 1) : x = 0 := by
    have h := a.vanish a.runs hx hc ht
    have hr : ∑ j ∈ sᶜ, v j * x (σ j) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [h _ (mem_compl.mpr (by
        simp only [s, mem_singleton]
        intro e
        exact mem_compl.mp hj (mem_singleton.mpr (σ.injective (e.trans hσ.symm))))), mul_zero]
    unfold charge at hc
    rw [← sum_add_sum_compl s, hr, add_zero, show s = {i} from rfl, sum_singleton, hσ] at hc
    refine by_parts (s := s) ?_ h
    simpa [s] using (mul_eq_zero.mp hc).resolve_left hi
  by_cases hz : z = 1
  · refine ⟨LinearMap.proj (a.atPos 0), fun x hx hx0 => vanish hx ?_ (.inl hx0)⟩
    have h := aux hx
    rw [hz, sub_self, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hw0
  by_cases hzr : z = r
  · have hh : z^#sᶜ ≠ 1 := by
      intro h
      rw [← hzr] at hr
      have hn' : Fintype.card ι = #sᶜ + 1 := by
        rw [card_compl, show s = {i} from rfl, card_singleton]
        omega
      rw [hn', pow_succ, h, one_mul] at hr
      exact hz hr
    exact ⟨chargeMap v σ, fun x hx hc => vanish hx hc (.inr hh)⟩
  refine ⟨(z-1) • LinearMap.proj (a.atPos 0) - w • chargeMap v σ, fun x hx hx0 => ?_⟩
  change (z-1) * x (a.atPos 0) - w * charge v σ x = 0 at hx0
  have hh := fixed a hd ha hu a.runs hx hw (sub_eq_zero.mp hx0)
  have allv : ∀ j, v j ≠ 0 → x (σ j) = x (a.atPos 0) := by
    intro j hj
    by_cases e : j = i
    · rw [e, hσ]
      exact mul_left_cancel₀ (sub_ne_zero.mpr hz) ((aux hx).trans (sub_eq_zero.mp hx0).symm)
    · exact hh _ (by simp [s,e]) hj
  obtain ⟨h0, hc⟩ := off_resonance hzr (sub_eq_zero.mp hx0) allv
  exact vanish hx hc (.inl h0)

end ThompsonCyclicMatrix
