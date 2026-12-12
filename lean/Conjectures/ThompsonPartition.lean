import Conjectures.ThompsonSupport
import Conjectures.ThompsonBlocks

/-! Simultaneous nonzero sums. The two-axis argument below works without
a characteristic split when at least three indices are omitted. -/
namespace ThompsonCyclicMatrix
open Finset
variable {ι K : Type*} [Field K] [DecidableEq ι] {u v : ι → K}
  {s : Finset ι} {k m : ℕ}

lemma exchange (hk : 0 < k) (hs : k < #s)
    (h : ∀ t ⊆ s, #t = k → ∑ i ∈ t, u i = (0 : K)) :
    ∀ i ∈ s, ∀ j ∈ s, u i = u j := by
  intro i hi j hj
  by_cases e : i = j
  · rw [e]
  obtain ⟨t, ht, he⟩ := exists_subset_card_eq
    (show k-1 ≤ #((s.erase i).erase j) by
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm e, hj⟩), card_erase_of_mem hi]
      omega)
  have hsub := ht.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hi' : i ∉ t := fun hh => notMem_erase i s (mem_of_mem_erase (ht hh))
  have hj' : j ∉ t := fun hh => notMem_erase j _ (ht hh)
  have hh (a) (ha : a ∈ s) (ha' : a ∉ t) : u a + ∑ b ∈ t, u b = 0 := by
    rw [← sum_insert ha']
    exact h _ (insert_subset ha hsub) (by rw [card_insert_of_notMem ha']; omega)
  exact add_right_cancel ((hh i hi hi').trans (hh j hj hj').symm)

omit [Field K] [DecidableEq ι] in
lemma cross (hu : ∃ i j, u i ≠ u j) (hv : ∃ i j, v i ≠ v j) :
    ∃ i j, u i ≠ u j ∧ v i ≠ v j := by
  obtain ⟨i,j,h⟩ := hu
  by_contra! hh
  have he := hh i j h
  have ht (a) : v a = v j := by
    by_cases h' : u a = u j
    · exact (hh a i (h' ▸ Ne.symm h)).trans he
    · exact hh a j h'
  obtain ⟨a,b,hv⟩ := hv
  exact hv ((ht a).trans (ht b).symm)

private lemma axis (hu : ∃ i j, u i ≠ u j) (hv : ∃ i j, v i ≠ v j)
    [Fintype ι] (hk : 2 ≤ k) (hn : k+2 < Fintype.card ι) (hc : (k : K) = 0) :
    ∃ t : Finset ι, #t = k ∧ (∑ i ∈ t, u i) ≠ 0 ∧ (∑ i ∈ t, v i) ≠ 0 := by
  obtain ⟨i,j,hi,hj⟩ := cross hu hv
  have hnij : i ≠ j := fun e => hi (by rw [e])
  by_contra! hh
  let s := ((univ : Finset ι).erase i).erase j
  have hs : k < #s := by
    rw [show s = (univ.erase i).erase j from rfl, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hnij, mem_univ _⟩),
      card_erase_of_mem (mem_univ i), card_univ]
    omega
  have hno (t : Finset ι) (ht : t ⊆ s) : i ∉ t ∧ j ∉ t :=
    ⟨fun h => notMem_erase i _ (mem_of_mem_erase (ht h)), fun h => notMem_erase j _ (ht h)⟩
  have hp (t : Finset ι) (he : #t = k) : (∑ a ∈ t, u a) * (∑ a ∈ t, v a) = 0 :=
    mul_eq_zero.mpr (or_iff_not_imp_left.mpr (hh t he))
  let du := u i - u j
  let dv := v i - v j
  let w (a : ι) := dv * u a + du * v a
  let c := u j * v j - u i * v i
  have hw (t : Finset ι) (ht : t ⊆ s) (he : #t = k-1) : ∑ a ∈ t, w a = c := by
    obtain ⟨hai,haj⟩ := hno t ht
    have h1 := hp (insert i t) (by rw [card_insert_of_notMem hai]; omega)
    have h2 := hp (insert j t) (by rw [card_insert_of_notMem haj]; omega)
    rw [sum_insert hai, sum_insert hai] at h1
    rw [sum_insert haj, sum_insert haj] at h2
    simp only [w, sum_add_distrib, ← mul_sum, du, dv, c]
    linear_combination h1 - h2
  have hzero (t : Finset ι) (ht : t ⊆ s) (he : #t = k) : ∑ a ∈ t, u a = 0 := by
    have hf (a) (ha : a ∈ t) : w a = (∑ b ∈ t, w b) - c := by
      have heq := add_sum_erase t w ha
      rw [hw _ ((erase_subset _ _).trans ht) (by rw [card_erase_of_mem ha, he])] at heq
      exact eq_sub_of_add_eq heq
    have hz : ∑ a ∈ t, w a = 0 := by
      refine (sum_congr rfl hf).trans ?_
      rw [sum_const, nsmul_eq_mul, he, hc, zero_mul]
    by_contra hn
    simp only [w, sum_add_distrib, ← mul_sum, hh t he hn, mul_zero, add_zero] at hz
    exact mul_ne_zero (sub_ne_zero.mpr hj) hn hz
  have huc := exchange (by omega : 0 < k) hs hzero
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < #s)
  have hvc (a) (ha : a ∈ s) : v a = v b := by
    have hw' (t : Finset ι) (ht : t ⊆ s) (he : #t = k-1) : ∑ x ∈ t, (w x + c) = 0 := by
      rw [sum_add_distrib, hw t ht he, sum_const, he, nsmul_eq_mul,
        Nat.cast_sub (by omega), hc, Nat.cast_one]
      ring
    have hwa := add_right_cancel (exchange (u := fun x => w x + c) (by omega : 0 < k-1)
      (by omega) hw' a ha b hb)
    dsimp [w] at hwa
    rw [huc a ha b hb] at hwa
    exact mul_left_cancel₀ (sub_ne_zero.mpr hi) (add_left_cancel hwa)
  have flat (t : Finset ι) (ht : t ⊆ s) :
      ∑ a ∈ t, u a = (#t : K) * u b ∧ ∑ a ∈ t, v a = (#t : K) * v b := by
    constructor
    · rw [sum_congr rfl (g := fun _ => u b) (fun a ha => huc a (ht ha) b hb),
        sum_const, nsmul_eq_mul]
    · rw [sum_congr rfl (g := fun _ => v b) (fun a ha => hvc a (ht ha)),
        sum_const, nsmul_eq_mul]
  obtain ⟨t, ht, he⟩ := exists_subset_card_eq (show k-1 ≤ #s by omega)
  have eq (a : ι) (ha : a ∉ t) : (u a-u b)*(v a-v b) = 0 := by
    have h := hp (insert a t) (by rw [card_insert_of_notMem ha]; omega)
    rw [sum_insert ha, sum_insert ha, (flat t ht).1, (flat t ht).2, he, Nat.cast_sub (by omega),
      hc, Nat.cast_one] at h
    linear_combination h
  obtain ⟨t', ht', he'⟩ := exists_subset_card_eq (show k-2 ≤ #s by omega)
  obtain ⟨h1,h2⟩ := hno _ ht'
  have h3 : i ∉ insert j t' := by simp [hnij,h1]
  have h := hp (insert i (insert j t')) (by
    rw [card_insert_of_notMem h3, card_insert_of_notMem h2]; omega)
  rw [sum_insert h3, sum_insert h3, sum_insert h2, sum_insert h2, (flat t' ht').1,
    (flat t' ht').2, he', Nat.cast_sub hk, hc, Nat.cast_ofNat] at h
  have h4 : (u i-u j)*(v i-v j) = 0 := by
    linear_combination 2 * eq i (hno t ht).1 + 2 * eq j (hno t ht).2 - h
  exact mul_ne_zero (sub_ne_zero.mpr hi) (sub_ne_zero.mpr hj) h4



variable [Fintype ι] [Nonempty ι]

lemma varies (h : ¬Good u v) (a : K) : ∃ i, v i ≠ 0 ∧ u i ≠ a := by
  by_contra! hh
  exact h (supported hh)

lemma changes (h : ¬Good u v) : ∃ i j, u i ≠ u j := by
  let j := Classical.arbitrary ι
  obtain ⟨i,_,hi⟩ := varies h (u j)
  exact ⟨i, j, hi⟩

omit [Nonempty ι] in
lemma reversed (h : ¬Good u v) : ¬Good v u := fun h' => h h'.flip

omit [Nonempty ι] in
lemma nz_both {s : Finset ι} (h : ∑ i, u i = 0) :
    (∑ i ∈ sᶜ, u i) ≠ 0 ↔ (∑ i ∈ s, u i) ≠ 0 := by
  have he := sum_compl_add_sum s u
  rw [h] at he
  rw [eq_neg_of_add_eq_zero_left he, neg_ne_zero]

private lemma partition (h : ¬Good u v) (ht : ∑ i, v i = 0 → ∑ i, u i = 0)
    (hn : Fintype.card ι = k + m) (hk : 0 < k) (hm : 0 < m)
    (hc : k = 1 ∨ (k : K) = 0) (hc' : m = 2 → (2 : K) = 0) :
    ∃ s : Finset ι, #s = k ∧ (∑ i ∈ sᶜ, u i) ≠ 0 ∧
      ((∑ i ∈ s, v i) ≠ 0 ∨ (∑ i ∈ sᶜ, v i) ≠ 0) := by
  by_cases hv : ∑ i, v i = 0
  · have hu := ht hv
    obtain ⟨i,hi,hi'⟩ := varies h 0
    by_cases h1 : k = 1
    · exact ⟨{i}, by simpa using h1.symm, (nz_both hu).mpr (by simpa using hi'),
        .inl (by simpa using hi)⟩
    by_cases h2 : m = 1
    · refine ⟨({i} : Finset ι)ᶜ, by rw [card_compl, card_singleton]; omega, ?_, .inr ?_⟩
      · simpa using hi'
      · simpa using hi
    by_cases h3 : m = 2
    · obtain ⟨a,b,ha,hb⟩ := cross (changes h) (changes (reversed h))
      have hab : a ≠ b := fun he => ha (by rw [he])
      have hh (w : ι → K) (hw : w a ≠ w b) : ∑ i ∈ ({a,b} : Finset ι), w i ≠ 0 := by
        rw [sum_pair hab]
        intro e
        apply hw
        linear_combination e - w b * hc' h3
      refine ⟨({a,b} : Finset ι)ᶜ, by rw [card_compl, card_pair hab]; omega,
        by rw [compl_compl]; exact hh _ ha, .inr ?_⟩
      rw [compl_compl]; exact hh _ hb
    obtain ⟨s,hs,hsu,hsv⟩ := axis (changes h) (changes (reversed h)) (by omega)
      (by omega) (hc.resolve_left h1)
    exact ⟨s, hs, (nz_both hu).mpr hsu, .inl hsv⟩
  have H : ∃ t : Finset ι, #t = m ∧ ∑ i ∈ t, u i ≠ 0 := by
    by_contra! he
    obtain ⟨a,b,ha⟩ := changes h
    exact ha (exchange hm (show m < #(univ : Finset ι) by rw [card_univ]; omega)
      (fun t _ => he t) a (mem_univ _) b (mem_univ _))
  obtain ⟨t,ht,hu⟩ := H
  refine ⟨tᶜ, by rw [card_compl]; omega, by rwa [compl_compl], ?_⟩
  by_contra! hh
  exact hv (by rw [← sum_add_sum_compl tᶜ, hh.1, hh.2, zero_add])

def Works (u : ι → K) (m : ℕ) : Prop :=
  ∀ s : Finset ι, #s = m → (∑ i ∈ s, u i) ≠ 0 → Admits u s

omit [Fintype ι] in
lemma works_pure (hm : PureLength K m) : Works u m :=
  fun _ hs => admits_pure (hs.symm ▸ hm)

omit [Fintype ι] in
lemma works_blocks {p : ℕ} (h : Peel u p) (hp : PureLength K p) (hm : p ∣ m) : Works u m :=
  fun _ hs => blocks h hp (hs.symm ▸ hm)

theorem split_good (hn : Fintype.card ι = k + m) (hk : 0 < k) (hm : 0 < m)
    (hc : k = 1 ∨ (k : K) = 0) (hc' : m = 2 → (2 : K) = 0)
    (hpk : PureLength K k) (hu : Works u m) (hv : Works v m) : Good u v := by
  have step {u v : ι → K} (hu : Works u m)
      (ht : ∑ i, v i = 0 → ∑ i, u i = 0) : Good u v := by
    by_contra h
    obtain ⟨s,hs,hsu,hsv⟩ := partition h ht hn hk hm hc hc'
    have hB : #sᶜ = m := by rw [card_compl]; omega
    obtain ⟨b,hb⟩ := hu sᶜ hB hsu
    refine h (two u v (Layout.any s) b (by omega) (by omega) hb ?_ hsv)
    exact fun z he hn => False.elim (hn (hpk z (hs ▸ he)))
  by_cases h : ∑ i, v i = 0 → ∑ i, u i = 0
  · exact step hu h
  · push Not at h
    exact (step hv (fun _ => h.1)).flip

lemma pure_char (p : ℕ) [ExpChar K p] : PureLength K p := by
  simpa using (pure_pow (K := K) p 1)

theorem binary [CharP K 2] (hu : Peel u 2) (hv : Peel v 2) : Good u v := by
  by_cases h : Fintype.card ι ≤ 1
  · exact tiny h
  by_cases h' : Fintype.card ι = 2
  · exact split_good (k := 1) (m := 1) h' (by decide) (by decide) (.inl rfl) (by simp)
      pure_one (works_pure pure_one) (works_pure pure_one)
  have he : (2 : K) = 0 := by simpa using (CharP.cast_eq_zero K 2)
  have hp := pure_char (K := K) 2
  by_cases hh : 2 ∣ Fintype.card ι
  · exact split_good (k := 2) (m := Fintype.card ι - 2) (by omega) (by decide) (by omega)
      (.inr (by simpa using he)) (fun _ => he) hp
      (works_blocks hu hp (by omega)) (works_blocks hv hp (by omega))
  · exact split_good (k := 1) (m := Fintype.card ι - 1) (by omega) (by decide) (by omega)
      (.inl rfl) (fun _ => he) pure_one (works_blocks hu hp (by omega))
      (works_blocks hv hp (by omega))



section conclusions
open Matrix Equiv

variable {F : Type*} [Field F]

/-- A column permutation has Thompson's requested polynomial equality. -/
def Ordered (A : Matrix ι ι F) : Prop :=
  ∃ σ : Perm ι, minpoly F (A * σ.permMatrix F) = (A * σ.permMatrix F).charpoly

omit [Nonempty ι] in
theorem rank_one_powers {p : ℕ} [Fact p.Prime] [CharP F p] (a b : ℕ)
    (hn : Fintype.card ι = p^a + p^b)
    (A : Matrix ι ι F) (Q : Perm ι) {c : F} (hc : c ≠ 0)
    (hr : (A - c • Q.permMatrix F).rank ≤ 1) : Ordered A := by
  let K := AlgebraicClosure F
  have hp := (Fact.out : p.Prime).pos
  have : CharP K p := CharP.of_ringHom_of_ne_zero (algebraMap F K) p hp.ne'
  apply rank_one_reduction (K := K) A Q hc hr
  intro u v
  have : Nonempty ι := Fintype.card_pos_iff.mp
    (hn.symm ▸ Nat.add_pos_left (pow_pos hp _) _)
  have he (a : ℕ) : p^a = 1 ∨ (↑(p^a) : K) = 0 := by
    cases a with
    | zero => simp
    | succ a => right; rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega)]
  exact split_good hn (pow_pos hp _) (pow_pos hp _) (he a)
    (fun h => by simpa [h] using he b) (pure_pow p a)
    (works_pure (pure_pow p b)) (works_pure (pure_pow p b))

omit [Nonempty ι] in
/-- The order-two and order-four cases, including zero and singular updates. -/
theorem rank_one_binary [Fintype F] (hq : Fintype.card F = 2 ∨ Fintype.card F = 4)
    (A : Matrix ι ι F) (Q : Perm ι) {c : F} (hc : c ≠ 0)
    (hr : (A - c • Q.permMatrix F).rank ≤ 1) : Ordered A := by
  let K := AlgebraicClosure F
  have h := FiniteField.cast_card_eq_zero F
  have : CharP F 2 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    rcases hq with hq | hq
    · rwa [hq] at h
    · rw [hq, show (4 : ℕ) = 2*2 from rfl, Nat.cast_mul] at h
      exact or_self_iff.mp (mul_eq_zero.mp h)
  have : CharP K 2 := CharP.of_ringHom_of_ne_zero (algebraMap F K) 2 (by decide)
  apply rank_one_reduction (K := K) A Q hc hr
  intro u v
  rcases isEmpty_or_nonempty ι with h | h
  · exact tiny (by simp)
  exact binary (small_peel _ u (by decide) (by omega) (by omega))
    (small_peel _ v (by decide) (by omega) (by omega))

end conclusions
end ThompsonCyclicMatrix
