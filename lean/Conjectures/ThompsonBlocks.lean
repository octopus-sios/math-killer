import Conjectures.ThompsonLoops

/-! Arrange zero-sum blocks by residue class. -/
namespace ThompsonCyclicMatrix
open Finset

variable {ι K : Type*} [Field K]

def Admits (u : ι → K) (s : Finset ι) : Prop :=
  ∃ a : Layout s, ∀ z : K, z^#s = 1 → a.fourier u z ≠ 0

def PureLength (K : Type*) [Field K] (h : ℕ) : Prop :=
  ∀ z : K, z^h = 1 → z = 1

lemma pure_one : PureLength K 1 := fun z h => by simpa using h

lemma pure_pow (p b : ℕ) [ExpChar K p] : PureLength K (p^b) := by
  intro z hz
  have h : (z - 1)^(p^b) = 0 := by rw [sub_pow_expChar_pow, hz, one_pow, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)

lemma admits_pure [DecidableEq ι] [Nonempty ι] {u : ι → K} {s : Finset ι}
    (h : PureLength K #s) (hu : ∑ i ∈ s, u i ≠ 0) : Admits u s := by
  refine ⟨Layout.any s, fun z hz => ?_⟩
  rwa [h z hz, Layout.at_one]

def Peel (u : ι → K) (h : ℕ) : Prop :=
  ∀ s : Finset ι, 2*h ≤ #s → ∑ i ∈ s, u i ≠ 0 →
    ∃ t ⊆ s, #t = h ∧ ∑ i ∈ t, u i = 0

variable [DecidableEq ι] [Nonempty ι] {s : Finset ι} {u : ι → K} {h : ℕ}

private lemma arrange (hp : Peel u h) (k : ℕ) (hk : 0 < k) (hs : #s = h*k)
    (hu : ∑ i ∈ s, u i ≠ 0) :
    ∃ b : ℕ → ℕ → ι,
      (∀ j < k, ∀ i < h, b j i ∈ s) ∧
      (∀ j < k, ∀ i < h, ∀ j' < k, ∀ i' < h, b j i = b j' i' → j = j' ∧ i = i') ∧
      (∀ j < k, 0 < j → ∑ i ∈ range h, u (b j i) = 0) := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [Nat.mul_succ] at hs
    by_cases h0 : k = 0
    · subst k
      simp only [Nat.mul_zero, zero_add] at hs
      let a := Layout.any s
      refine ⟨fun _ => a.atPos, fun _ _ i hi => a.mem i (hs.symm ▸ hi), ?_, fun _ hj hj' => by omega⟩
      intro j hj i hi j' hj' i' hi' e
      exact ⟨by omega, a.inj i (by omega) i' (by omega) e⟩
    obtain ⟨t, ht, hth, ht0⟩ := hp s (by
      have := Nat.mul_le_mul_left h (show 1 ≤ k by omega)
      omega) hu
    obtain ⟨b, hb, hi, hz⟩ := ih (by omega) (s := s \ t)
      (by rw [card_sdiff_of_subset ht]; omega) (by
        have := sum_sdiff ht (f := u)
        rw [ht0, add_zero] at this; rwa [this])
    let a := Layout.any t
    refine ⟨fun j i => if j < k then b j i else a.atPos i, ?_, ?_, ?_⟩
    · intro j hj i hii
      dsimp only
      split
      · exact (mem_sdiff.mp (hb j ‹_› i hii)).1
      · exact ht (a.mem _ (by omega))
    · intro j hj i hii j' hj' i' hii' e
      dsimp only at e
      split at e <;> split at e
      · exact hi j ‹_› i hii j' ‹_› i' hii' e
      · exact False.elim ((mem_sdiff.mp (hb j ‹_› i hii)).2 (e.symm ▸ a.mem _ (by omega)))
      · exact False.elim ((mem_sdiff.mp (hb j' ‹_› i' hii')).2 (e ▸ a.mem _ (by omega)))
      · exact ⟨by omega, a.inj _ (by omega) _ (by omega) e⟩
    · intro j hj hj0
      by_cases hjk : j < k
      · simpa [hjk] using hz j hjk hj0
      · rw [a.sum, hth] at ht0
        simpa [hjk] using ht0

omit [DecidableEq ι] [Nonempty ι] in
lemma grid_sum {k : ℕ} (hk : 0 < k) (f : ℕ → K) :
    ∑ t ∈ range (h*k), f t = ∑ j ∈ range k, ∑ i ∈ range h, f (j+k*i) := by
  rw [← sum_product']
  symm
  apply sum_bij' (fun ji _ => ji.1 + k*ji.2) (fun t _ => (t%k, t/k))
  · rintro ⟨j,i⟩ hji
    simp only [mem_product, mem_range] at *
    rw [← Nat.div_lt_iff_lt_mul hk, Nat.add_mul_div_left _ _ hk,
      Nat.div_eq_of_lt hji.1, zero_add]
    exact hji.2
  · intro t ht
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hk),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hk).mpr (mem_range.mp ht))⟩
  · rintro ⟨j,i⟩ hji
    simp only [mem_product, mem_range] at hji
    simp [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hji.1, Nat.mod_eq_of_lt hji.1]
  · exact fun t _ => Nat.mod_add_div _ _
  · intros; rfl

theorem blocks (hp : Peel u h) (hh : PureLength K h)
    (hs : h ∣ #s) (hu : ∑ i ∈ s, u i ≠ 0) : Admits u s := by
  obtain ⟨k, hk⟩ := hs
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun e => by
    rw [e, mul_zero, card_eq_zero] at hk
    simp [hk] at hu)
  obtain ⟨b,hb,hi,hz⟩ := arrange hp _ hk0 hk hu
  have lt (i : ℕ) (h : i < #s) := (Nat.div_lt_iff_lt_mul hk0).mpr (h.trans_eq hk)
  let a : Layout s := {
    atPos := fun t => b (t%k) (t/k)
    mem := fun i h => hb _ (Nat.mod_lt _ hk0) _ (lt i h)
    inj := by
      intro i hii j hj e
      obtain ⟨he,hf⟩ := hi _ (Nat.mod_lt _ hk0) _ (lt _ hii) _ (Nat.mod_lt _ hk0) _ (lt _ hj) e
      exact (Nat.mod_add_div i k).symm.trans (by rw [he, hf, Nat.mod_add_div]) }
  refine ⟨a, fun z he => ?_⟩
  have he' : z^k = 1 := hh _ (by rw [← pow_mul, Nat.mul_comm, ← hk, he])
  rw [Layout.fourier, hk, grid_sum hk0]
  rw [a.sum, hk, grid_sum hk0] at hu
  refine ne_of_eq_of_ne ?_ hu
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  simp only [a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj', Nat.add_mul_div_left _ _ hk0,
    Nat.div_eq_of_lt hj', zero_add, pow_add, pow_mul, he', one_pow, mul_one, ← sum_mul]
  by_cases h0 : j = 0
  · simp [h0]
  · simp [hz j hj' (by omega)]



section fields
variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [CharP K p]
  (f : F →+* K) (w : ι → F)

omit [Field F] [DecidableEq ι] [Nonempty ι] in
lemma many [DecidableEq F] (s : Finset ι) (n : ℕ)
    (h : Fintype.card F * n < #s) : ∃ a : F, n < #(s.filter (fun i => w i = a)) := by
  by_contra! hh
  have he : Set.MapsTo w s (univ : Finset F) := by simp [Set.MapsTo]
  apply h.not_ge
  rw [card_eq_sum_card_fiberwise he]
  simpa using sum_le_sum (s := (univ : Finset F)) (fun a _ => hh a)

omit [Fintype F] [DecidableEq ι] [Nonempty ι] in
private lemma copies [DecidableEq F] (s : Finset ι) {a : F}
    (h : p ≤ #(s.filter fun i => w i = a)) :
    ∃ t ⊆ s, #t = p ∧ ∑ i ∈ t, (f ∘ w) i = 0 := by
  obtain ⟨t, ht, he⟩ := exists_subset_card_eq h
  refine ⟨t, ht.trans (filter_subset _ _), he, ?_⟩
  simp only [Function.comp_apply]
  rw [sum_congr rfl (g := fun _ => f a) (fun i hi => congrArg f (mem_filter.mp (ht hi)).2)]
  simp [he, nsmul_eq_mul]

omit [DecidableEq ι] [Nonempty ι] in
lemma small_peel (_hp : 0 < p) (h : Fintype.card F * (p-1) ≤ 2*p)
    (hc : 2 < Fintype.card F ∨ Fintype.card F * (p-1) < 2*p) :
    Peel (f ∘ w) p := by
  classical
  intro s hs hu
  by_cases hh : ∃ a : F, p ≤ #(s.filter fun i => w i = a)
  · obtain ⟨a, ha⟩ := hh
    exact copies f w s ha
  push Not at hh
  have he : Set.MapsTo w s (univ : Finset F) := by simp [Set.MapsTo]
  have hb : ∑ a : F, #(s.filter fun i => w i = a) = Fintype.card F * (p-1) := by
    apply le_antisymm
    · simpa using sum_le_sum (s := (univ : Finset F))
        (g := fun _ => p-1) (fun a _ => Nat.le_sub_one_of_lt (hh a))
    · rw [← card_eq_sum_card_fiberwise he]
      omega
  have hq : 2 < Fintype.card F := hc.resolve_right (by
    rw [← hb, ← card_eq_sum_card_fiberwise he]; omega)
  have heq (a : F) : #(s.filter fun i => w i = a) = p-1 := by
    by_contra hn
    have hh' : ∑ a : F, #(s.filter fun i => w i = a) < ∑ _ : F, (p-1) :=
      sum_lt_sum (fun b _ => Nat.le_sub_one_of_lt (hh b))
        ⟨a, mem_univ _, lt_of_le_of_ne (Nat.le_sub_one_of_lt (hh a)) hn⟩
    simp [hb] at hh'
  obtain ⟨a, ha⟩ := exists_mem_notMem_of_card_lt_card
    (show #({0,1} : Finset F) < #(univ : Finset F) by simpa using hq)
  simp at ha
  have hf : (∑ i : F, f i) = 0 := by
    apply (mul_eq_zero.mp (show (f a - 1) * (∑ i : F, f i) = 0 by
      rw [sub_mul, one_mul, sub_eq_zero, mul_sum]
      simpa only [Equiv.mulLeft₀_apply, map_mul] using
        Equiv.sum_comp (Equiv.mulLeft₀ a ha.1) (fun i => f i))).resolve_left
    exact sub_ne_zero.mpr (fun hm => ha.2 (f.injective (hm.trans (map_one f).symm)))
  apply False.elim ∘ hu
  rw [← sum_fiberwise s w]
  calc
    _ = ∑ a : F, (↑(p-1 : ℕ) : K) * f a := by
      apply sum_congr rfl
      intro a _
      simp only [Function.comp_apply]
      rw [sum_congr rfl (g := fun _ => f a) (fun i hi => congrArg f (mem_filter.mp hi).2)]
      simp [heq, nsmul_eq_mul]
    _ = 0 := by rw [← mul_sum, hf, mul_zero]

omit [Nonempty ι] in
lemma large_peel (hp : 0 < p) : Peel (f ∘ w) (Fintype.card F*p) := by
  classical
  have aux (n : ℕ) (s : Finset ι) (hs : Fintype.card F*p + n*p ≤ #s) :
      ∃ t ⊆ s, #t = n*p ∧ ∑ i ∈ t, (f ∘ w) i = 0 := by
    induction n generalizing s with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      rw [Nat.succ_mul] at hs
      obtain ⟨a, ha⟩ := many w s (p-1) (by
        have := Nat.mul_le_mul_left (Fintype.card F) (Nat.sub_le p 1)
        omega)
      obtain ⟨b,hb,hc,hz⟩ := copies f w s (a := a) (by omega : p ≤ _)
      obtain ⟨t,ht,he,hu⟩ := ih (s \ b) (by rw [card_sdiff_of_subset hb, hc]; omega)
      have hd : Disjoint t b := disjoint_of_subset_left ht sdiff_disjoint
      refine ⟨t ∪ b, union_subset (ht.trans sdiff_subset) hb, ?_, ?_⟩
      · rw [card_union_of_disjoint hd, he, hc, Nat.succ_mul]
      · rw [sum_union hd, hu, hz, zero_add]
  exact fun s hs _ => aux _ s (by omega)
end fields
end ThompsonCyclicMatrix
