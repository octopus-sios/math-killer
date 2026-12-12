import Conjectures.ThompsonPacket
import Conjectures.ThompsonLow
import Conjectures.ThompsonTernary

/-! Uniform rank-one theorem for finite fields. -/
namespace ThompsonCyclicMatrix
open Finset Matrix Equiv

variable {ι K F : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [DecidableEq ι] [Fintype ι] [Nonempty ι]

omit [Fintype F] [Nonempty ι] in
private lemma padding {s t : Finset ι} (w : ι → F) (a : F)
    (hw : ∑ i ∈ sᶜ, (w i - a) ≠ 0) (ht : ∀ i ∈ t, w i = a)
    (hc : (↑(#(s ∪ t)ᶜ) : F) = 0) :
    ∑ i ∈ (s ∪ t)ᶜ, (algebraMap F K ∘ w) i ≠ 0 := by
  let d (i : ι) := w i - a
  have he : ∑ i ∈ sᶜ, d i = ∑ i ∈ (s ∪ t)ᶜ, d i := by
    symm
    refine sum_subset (by intro i hi; simp at hi ⊢; exact hi.1) ?_
    intro i hi hi'
    have h : i ∈ t := (mem_union.mp (not_not.mp (fun h => hi' (mem_compl.mpr h)))).resolve_left
      (mem_compl.mp hi)
    exact sub_eq_zero.mpr (ht i h)
  simp only [d, sum_sub_distrib (s := (s ∪ t)ᶜ), sum_const, nsmul_eq_mul, hc, zero_mul,
    sub_zero] at he
  simp only [Function.comp_apply, ← map_sum, map_ne_zero]
  rwa [← he]

private lemma large {p : ℕ} [Fact p.Prime] [CharP F p]
    (hpq : ∃ a : ℕ, Fintype.card F = p^a)
    (hq : 5 ≤ Fintype.card F)
    (hn : Fintype.card F ^ 2 * period (Fintype.card F) (Fintype.card F ^ 2 + 1) ≤
      Fintype.card ι)
    (u v : ι → F) : Good (algebraMap F K ∘ u) (algebraMap F K ∘ v) := by
  classical
  let f := algebraMap F K
  let q := Fintype.card F
  let D := q^2+1
  let H := period q D
  have hp := (Fact.out : p.Prime)
  have : CharP K p := CharP.of_ringHom_of_ne_zero f p hp.pos.ne'
  have hd : p ∣ q := (CharP.cast_eq_zero_iff F p q).mp (FiniteField.cast_card_eq_zero F)
  obtain ⟨k, hk, hkH, hkn, hm, hk'⟩ := choose_length hq hp hd hpq hn
  have hH : 0 < H := period_pos (show 1 < q by omega) _
  let w (i : ι) := (u i,v i)
  have hm' : Fintype.card (F × F) * (H-1) < #(univ : Finset ι) := by
    rw [Fintype.card_prod, ← sq, card_univ]
    exact (Nat.mul_lt_mul_of_pos_left (show H-1 < H by omega)
      (pow_pos (show 0 < q by omega) 2)).trans_le hn
  obtain ⟨⟨a,b⟩,hab⟩ := many w univ _ hm'
  by_contra h
  have aux {x y : ι → F} (h : ¬Good (f ∘ x) (f ∘ y)) (d : F) :
      ∃ i j, i ≠ j ∧ x i - d ≠ 0 ∧ x j - d ≠ 0 := by
    obtain ⟨i,j,hij,hi,hj⟩ := notThin h (f d)
    exact ⟨i,j,hij,sub_ne_zero.mpr (fun e => hi (congrArg f e)),
      sub_ne_zero.mpr (fun e => hj (congrArg f e))⟩
  obtain ⟨s,hs,hsu,hsv,hu,hv⟩ := packet (fun i => u i-a) (fun i => v i-b)
    (aux h a) (aux (reversed h) b)
  let T := univ.filter (fun i => w i = (a,b))
  have hT : k ≤ #T := by change H-1 < #T at hab; change k < H at hkH; omega
  have ht : k-#s ≤ #(T \ s) := by
    exact (Nat.sub_le_sub_right hT _).trans (le_card_sdiff _ _)
  obtain ⟨t,htt,hc⟩ := exists_subset_card_eq ht
  have hst : Disjoint s t :=
    disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (htt hi')).2 hi
  have ht' (i) (hi : i ∈ t) : (u i, v i) = (a,b) :=
    (mem_filter.mp (mem_sdiff.mp (htt hi)).1).2
  have htu (i) (hi : i ∈ t) := congrArg Prod.fst (ht' i hi)
  have htv (i) (hi : i ∈ t) := congrArg Prod.snd (ht' i hi)
  have hc' : #(s ∪ t) = k := by rw [card_union_of_disjoint hst, hc]; omega
  have hd' : q*p ∣ #(s ∪ t)ᶜ := by rwa [card_compl, hc']
  have hc0 : (↑(#(s ∪ t)ᶜ) : F) = 0 :=
    (CharP.cast_eq_zero_iff F p _).mpr ((dvd_mul_left _ _).trans hd')
  have ph : PureLength K (q*p) := by
    obtain ⟨d,hq'⟩ := hpq
    unfold q
    rw [hq', ← pow_succ]
    exact pure_pow p _
  obtain ⟨B,hB⟩ := blocks (large_peel f u hp.pos) ph hd'
    (padding u a hu htu hc0)
  let A := (Layout.any s).append (Layout.any t) hst
  have ha (z : K) (hz : z^#(s ∪ t) = 1) (hz' : z ≠ 1) : A.fourier (f ∘ v) z ≠ 0 := by
    obtain ⟨i,hi,hvi⟩ := hsv
    exact short _ _ hst hs (by rwa [hc']) v b ⟨i,hi,sub_ne_zero.mp hvi⟩ htv z hz hz'
  exact h (two _ _ A B (by omega) (by rw [card_compl]; omega) hB ha
    (.inr (padding v b hv htv hc0)))

omit [Nonempty ι] in
theorem rank_one_large (h : ℕ) (hh : 0 < h)
    (hn : cutoff (Fintype.card F) h ≤ Fintype.card ι)
    (A : Matrix ι ι F) (Q : Perm ι) {c : F} (hc : c ≠ 0)
    (hr : (A - c • Q.permMatrix F).rank ≤ 1) : Ordered A := by
  by_cases hq : 5 ≤ Fintype.card F
  · have h' : Fintype.card F ^ 2 * period (Fintype.card F) (Fintype.card F ^ 2 + 1) ≤
        Fintype.card ι := by
      refine le_trans (Nat.mul_le_mul_left _ ?_) hn
      exact (Nat.le_mul_of_pos_left _ hh).trans (by omega)
    apply rank_one_reduction (K := AlgebraicClosure F) A Q hc hr
    intro u v
    rcases isEmpty_or_nonempty ι with h | h
    · exact tiny (by simp)
    obtain ⟨a,hp,ha⟩ := FiniteField.card F (ringChar F)
    have : Fact (ringChar F).Prime := ⟨hp⟩
    exact large (p := ringChar F) ⟨_,ha⟩ hq h' u v
  have := Fintype.one_lt_card (α := F)
  by_cases h3 : Fintype.card F = 3
  · exact rank_one_ternary h3 A Q hc hr
  · exact rank_one_binary (by omega) A Q hc hr

end ThompsonCyclicMatrix
