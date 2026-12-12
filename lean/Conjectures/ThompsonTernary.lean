import Conjectures.ThompsonFive

/-! The ternary case: short cycles of length two or five in the remaining
residue class. -/
namespace ThompsonCyclicMatrix
open Finset
variable {ι K : Type*} [Field K] [DecidableEq ι] [Fintype ι] [Nonempty ι]
  {u v : ι → K}

private lemma full (hp : PureLength K (Fintype.card ι)) (hu : ∑ i, u i ≠ 0) : Good u v := by
  let a := Layout.any (univ : Finset ι)
  apply good_of_test u v a.cycle
  intro z
  by_cases hz : z^Fintype.card ι = 1
  · have he := hp z hz
    refine ⟨LinearMap.proj (a.atPos 0), fun x hx hx0 => ?_⟩
    have hc := a.force a.runs hx (by rwa [card_univ]) (by simpa [he] using hu)
    exact funext fun i => a.vanish a.runs hx hc (.inl hx0) _ (mem_univ i)
  · exact ⟨chargeMap v a.cycle, fun x hx hc =>
      funext fun i => a.vanish a.runs hx hc (.inr (by rwa [card_univ])) _ (mem_univ i)⟩

private lemma three [CharP K 3] (hn : Fintype.card ι = 3) : Good u v := by
  by_contra h
  have hp : PureLength K (Fintype.card ι) := hn.symm ▸ pure_char 3
  have hu : ∑ i, u i = 0 := Classical.byContradiction (fun he => h (full hp he))
  obtain ⟨i,hi,hi'⟩ := varies h 0
  let s : Finset ι := {i}
  have hs : #sᶜ = 2 := by rw [card_compl, hn, show s = {i} from rfl, card_singleton]
  obtain ⟨j,k,hjk,hjk'⟩ := card_eq_two.mp hs
  have hj : u j ≠ u k := by
    intro e
    obtain ⟨x,y,hxy,hx,hy⟩ := notThin h (u k)
    have he (a) (ha : u a ≠ u k) : a = i := by
      by_contra hn
      have hm : a ∈ sᶜ := by simp [s,hn]
      rw [hjk'] at hm
      rcases mem_insert.mp hm with he|he
      · exact ha (he ▸ e)
      · exact ha (congrArg u (mem_singleton.mp he))
    exact hxy ((he x hx).trans (he y hy).symm)
  apply h
  refine two u v (Layout.any s) (Layout.any sᶜ) (by simp [s]) (by omega) ?_
    (fun z hz h => False.elim (h (by simpa [s] using hz))) (.inl (by simpa [s] using hi))
  intro z hz
  by_cases h1 : z = 1
  · rw [h1, Layout.at_one]
    exact (nz_both hu).mpr (by simpa [s] using hi')
  · refine one_defect _ (by rw [hjk']; simp : j ∈ sᶜ) hj ?_ z hz h1
    intro a ha he
    rw [hjk'] at ha
    exact congrArg u (mem_singleton.mp ((mem_insert.mp ha).resolve_left he))

private lemma noPair (h : ¬Good u v) (hw : Works u (Fintype.card ι - 2))
    (i j : ι) (hv : v i ≠ v j) (hv' : ∑ i, v i ≠ 0 ∨ v i + v j ≠ 0) :
    u i + u j = ∑ i, u i := by
  have hij : i ≠ j := fun e => hv (by rw [e])
  let s : Finset ι := {i,j}
  have hs : #s = 2 := card_pair hij
  by_contra he
  have hu : ∑ a ∈ sᶜ, u a ≠ 0 := by
    intro hh
    apply he
    rw [← sum_add_sum_compl s, hh, add_zero, show s = {i,j} from rfl, sum_pair hij]
  obtain ⟨b,hb⟩ := hw _ (by rw [card_compl, hs]) hu
  have hp : 0 < #sᶜ := card_pos.mpr (nonempty_of_ne_empty (fun e => hu (by rw [e, sum_empty])))
  apply h
  refine two u v (Layout.any s) b (by omega) hp hb ?_ ?_
  · intro z hz h1
    apply one_defect _ (by simp [s] : i ∈ s) hv _ z hz h1
    intro a ha he
    exact congrArg v (mem_singleton.mp ((mem_insert.mp ha).resolve_left he))
  · by_contra! hh
    rcases hv' with hv'|hv'
    · exact hv' (by rw [← sum_add_sum_compl s, hh.1, hh.2, zero_add])
    · exact hv' (by simpa [s,hij] using hh.1)

def Ternary (v : ι → K) := ∀ i, v i ≠ 0 → v i = 1 ∨ v i = -1

private lemma total (h : ¬Good u v) (hw : Works u (Fintype.card ι - 2))
    (hn : (↑(Fintype.card ι) : K) = 2) (hv : Ternary v) : ∑ i, v i = 0 := by
  by_contra he
  have aux (i j) (hij : v i ≠ v j) := noPair h hw i j hij (.inl he)
  have hnz (i) : v i ≠ 0 := by
    intro h0
    obtain ⟨j,hj,hj'⟩ := varies h ((∑ i, u i) - u i)
    exact hj' (eq_sub_of_add_eq (aux j i (by rwa [h0])))
  obtain ⟨i,j,hi,hj⟩ := cross (changes h) (changes (reversed h))
  have hd (x) : v x = v i ∨ v x = v j := by
    rcases hv x (hnz x) with hx|hx <;> rcases hv i (hnz i) with ha|ha <;>
      rcases hv j (hnz j) with hb|hb <;> simp_all only [ne_eq, not_true_eq_false, or_true,
        true_or]
  have ho : v i + v j = 0 := by
    rcases hv i (hnz i) with ha|ha <;> rcases hv j (hnz j) with hb|hb <;>
      simp [ha,hb] at hj ⊢
  let U := ∑ x, u x
  have hf (x) : (u i - u j) * v x = v i * (2 * u x - U) := by
    have hU : u i + u j = U := aux i j hj
    rcases hd x with hx|hx
    · have h' : u x = u i := add_right_cancel ((aux x j (hx ▸ hj)).trans hU.symm)
      rw [h',hx,← hU]
      ring
    · have h' : u x = u j := add_left_cancel ((aux i x (hx ▸ hj)).trans hU.symm)
      rw [h',hx,← hU, eq_neg_of_add_eq_zero_right ho]
      ring
  apply mul_ne_zero (sub_ne_zero.mpr hi) he
  rw [mul_sum, sum_congr rfl (fun x _ => hf x), ← mul_sum, sum_sub_distrib,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hn]
  exact by rw [show (∑ x, u x) = U from rfl, sub_self, mul_zero]

private lemma nonzero (h : ¬Good u v) (hw : Works u (Fintype.card ι - 2))
    (hv : Ternary v) : Signed v := by
  intro i
  apply hv
  intro h0
  obtain ⟨j,hj,hj'⟩ := varies h ((∑ i, u i) - u i)
  exact hj' (eq_sub_of_add_eq (noPair h hw j i (by rwa [h0]) (.inr (by simpa [h0] using hj))))

private lemma ternary [CharP K 3] (hu : Peel u 3) (hv : Peel v 3)
    (hu' : Ternary u) (hv' : Ternary v) : Good u v := by
  let n := Fintype.card ι
  have hp := pure_char (K := K) 3
  have hc : (↑(3:ℕ) : K) = 0 := CharP.cast_eq_zero K 3
  by_cases h : n ≤ 1
  · exact tiny h
  by_cases h2 : n = 2
  · exact split_good (k := 1) (m := 1) h2 (by decide) (by decide) (.inl rfl) (by simp)
      pure_one (works_pure pure_one) (works_pure pure_one)
  by_cases h3 : n = 3
  · exact three h3
  by_cases h0 : 3 ∣ n
  · exact split_good (k := 3) (m := n-3) (by change n = _; omega) (by decide) (by omega)
      (.inr hc) (by omega) hp (works_blocks hu hp (by omega)) (works_blocks hv hp (by omega))
  by_cases h1 : 3 ∣ n-1
  · exact split_good (k := 1) (m := n-1) (by change n = _; omega) (by decide) (by omega)
      (.inl rfl) (by omega) pure_one (works_blocks hu hp h1) (works_blocks hv hp h1)
  have he : (↑n : K) = 2 := by
    obtain ⟨j,hj⟩ := show 3 ∣ n-2 by omega
    rw [show n = 3*j+2 from by omega, Nat.cast_add, Nat.cast_mul, hc, zero_mul,
      zero_add, Nat.cast_ofNat]
  have h2' : (2 : K) ≠ 0 := by
    simpa using (show (↑(2:ℕ) : K) ≠ 0 from fun e =>
      (by decide : ¬ 3 ∣ 2) ((CharP.cast_eq_zero_iff K 3 2).mp e))
  have wu := works_blocks hu hp (show 3 ∣ n-2 by omega)
  have wv := works_blocks hv hp (show 3 ∣ n-2 by omega)
  by_contra hb
  exact hb (signed_good h2' he (show 5 ≤ n by omega) (nonzero (reversed hb) wv hu')
    (nonzero hb wu hv') (total (reversed hb) wv he hu') (total hb wu he hv')
    (works_blocks hu hp (show 3 ∣ n-5 by omega)))

open Matrix Equiv

omit [Nonempty ι] in
theorem rank_one_ternary {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F = 3)
    (A : Matrix ι ι F) (Q : Perm ι) {c : F} (hc : c ≠ 0)
    (hr : (A - c • Q.permMatrix F).rank ≤ 1) : Ordered A := by
  let K := AlgebraicClosure F
  let f := algebraMap F K
  have : CharP F 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr
    (by rw [← hq]; exact FiniteField.cast_card_eq_zero F)
  have : CharP K 3 := CharP.of_ringHom_of_ne_zero f 3 (by decide)
  apply rank_one_reduction (K := K) A Q hc hr
  intro u v
  rcases isEmpty_or_nonempty ι with h | h
  · exact tiny (by simp)
  have ht (w : ι → F) : Ternary (f ∘ w) := by
    intro i hi
    have hz : (f (w i))^3 = f (w i) := by rw [← map_pow, ← hq, FiniteField.pow_card]
    have he : f (w i) * ((f (w i) - 1) * (f (w i) + 1)) = 0 := by linear_combination hz
    simpa [sub_eq_zero, add_eq_zero_iff_eq_neg] using (mul_eq_zero.mp he).resolve_left hi
  exact ternary (small_peel f u (by decide) (by omega) (by omega))
    (small_peel f v (by decide) (by omega) (by omega)) (ht u) (ht v)

end ThompsonCyclicMatrix
