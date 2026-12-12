import Conjectures.ThompsonZeroSum

/-! The general finite-field block length h = p^b, h ≥ d(p−1). -/
namespace ThompsonCyclicMatrix
open Finset Module Matrix Equiv

variable {F K ι : Type*} [Field F] [Fintype F] [Field K] {p b d : ℕ}
  [Fact p.Prime] [CharP F p]

namespace ZeroSum

omit [Fintype F] [CharP F p] in
private lemma generate [Module (ZMod p) F] {h : ℕ} [NeZero h]
    (e : Basis (Fin d) (ZMod p) F) :
    Generates (fun i : Option (Fin d) => match i with
      | none => ((0 : F), (1 : ZMod h))
      | some j => (e j,0)) := by
  intro P zero add gen x
  have sm (v) (hv : P v) (n : ℕ) : P (n • v) := by
    induction n with
    | zero => rwa [zero_smul]
    | succ n ih => rw [succ_nsmul]; exact add _ _ ih hv
  have he (j) : P ((e.repr x.1 j) • e j,0) := by
    have t := sm (e j,0) (gen (some j)) (e.repr x.1 j).val
    rw [Prod.smul_mk,smul_zero,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val] at t
    exact t
  have aux (s : Finset (Fin d)) : P (∑ j ∈ s, (e.repr x.1 j) • e j,0) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact zero
    | @insert j s hj ih =>
      rw [sum_insert hj]
      simpa using add _ _ (he j) ih
  have hx := aux univ
  rw [e.sum_repr] at hx
  have hy := sm (0,1) (gen none) x.2.val
  rw [Prod.smul_mk,smul_zero,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at hy
  simpa using add _ _ hx hy

lemma block (hq : Fintype.card F = p^d) (hsize : d*(p-1) ≤ p^b)
    (w : ι → F) (s : Finset ι) (hs : #s = 2*p^b) (hu : ∑ i ∈ s, w i ≠ 0) :
    ∃ t ⊆ s, #t = p^b ∧ ∑ i ∈ t, w i = 0 := by
  let : Algebra (ZMod p) F := (ZMod.castHom (dvd_refl p) F).toAlgebra
  have hp := (Fact.out : p.Prime).pos
  have hd : finrank (ZMod p) F = d := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    have h := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [ZMod.card,hq] at h; exact h.symm
  let e := Module.finBasisOfFinrankEq (R := ZMod p) (M := F) hd
  let h := p^b
  have hh : 0 < h := pow_pos hp b
  let : NeZero h := ⟨hh.ne'⟩
  let a : Option (Fin d) → F × ZMod h := fun i => match i with
    | none => (0,1)
    | some j => (e j,0)
  let n : Option (Fin d) → ℕ := fun i => match i with
    | none => h
    | some _ => p
  have hn (i) : delta F (a i) ^ n i = 0 := by
    cases i with
    | none =>
      apply nil (b := b) (p := p)
      change h • ((0 : F),(1 : ZMod h)) = 0
      rw [Prod.smul_mk,smul_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]; rfl
    | some j =>
      change delta F (e j,(0 : ZMod h)) ^ p = 0
      simpa using nil (F := F) (p := p) (b := 1) (x := (e j,(0 : ZMod h))) (by
        rw [pow_one,Prod.smul_mk,smul_zero,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]; rfl)
  let x := fun i => (w i,(1 : ZMod h))
  have hl : (∑ i, (n i - 1)) < #s := by
    rw [Fintype.sum_option]
    simp only [n,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    change h-1+d*(p-1) < #s
    change #s = 2*h at hs
    change d*(p-1) ≤ h at hsize
    omega
  obtain ⟨t,ht,htn,he⟩ := zero_sum F a (generate e) n hn s x hl
  have hz : ∑ i ∈ t, w i = 0 := by simpa [Prod.fst_sum,x] using congrArg Prod.fst he
  have hdiv : h ∣ #t := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa [Prod.snd_sum,x,nsmul_eq_mul] using congrArg Prod.snd he
  have lt : #t < 2*h := (card_lt_card (show t ⊂ s from ⟨ht,fun h' =>
    hu ((Subset.antisymm h' ht).symm ▸ hz)⟩)).trans_eq hs
  have ge := Nat.le_of_dvd (card_pos.mpr htn) hdiv
  refine ⟨t,ht,?_,hz⟩
  have := Nat.le_of_dvd (m := h) (n := #t-h)
  by_contra e
  have h' := this (by change #t ≠ h at e; omega) (Nat.dvd_sub hdiv (dvd_refl _))
  omega

end ZeroSum

lemma general_peel (hq : Fintype.card F = p^d) (hb : 0 < b) (hsize : d*(p-1) ≤ p^b)
    (f : F →+* K) (w : ι → F) : Peel (f ∘ w) (p^b) := by
  classical
  intro s hs hu
  have aux (t : Finset ι) : ∑ i ∈ t, (f ∘ w) i = f (∑ i ∈ t, w i) := (map_sum f w t).symm
  rw [aux,map_ne_zero] at hu
  suffices ∃ t ⊆ s, #t = p^b ∧ ∑ i ∈ t, w i = 0 by
    obtain ⟨t,ht,hc,hz⟩ := this
    exact ⟨t,ht,hc,by rw [aux,hz,map_zero]⟩
  by_cases he : ∃ t ⊆ s, #t = 2*p^b ∧ ∑ i ∈ t, w i ≠ 0
  · obtain ⟨t,ht,hc,hn⟩ := he
    obtain ⟨u,hut,g⟩ := ZeroSum.block hq hsize w t hc hn
    exact ⟨u,hut.trans ht,g⟩
  push Not at he
  have hp := pow_pos (Fact.out : p.Prime).pos b
  have hl := lt_of_le_of_ne hs (fun e => hu (he s (Subset.refl _) e.symm))
  obtain ⟨t,ht,hc⟩ := exists_subset_card_eq (show p^b ≤ #s by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < #s)
  refine ⟨t,ht,hc,?_⟩
  rw [sum_congr rfl (g := fun _ => w i) (fun j hj => exchange (by omega) hl he j (ht hj) i hi),
    sum_const,hc,nsmul_eq_mul,Nat.cast_pow,CharP.cast_eq_zero,zero_pow hb.ne',zero_mul]

/-- Part 2, at the stated block size, including the equality case
h = d(p−1). No invertibility of the perturbed matrix is needed. -/
theorem rank_one_blocks [Fintype ι] [DecidableEq ι] (hq : Fintype.card F = p^d)
    (hb : 0 < b) (hsize : d*(p-1) ≤ p^b) (a m : ℕ) (hm : 0 < m) (hd : p^b ∣ m)
    (hn : Fintype.card ι = p^a + m) (A : Matrix ι ι F) (Q : Perm ι) {c : F}
    (hc : c ≠ 0) (hr : (A - c • Q.permMatrix F).rank ≤ 1) : Ordered A := by
  let K := AlgebraicClosure F
  have hp := (Fact.out : p.Prime).pos
  have : CharP K p := CharP.of_ringHom_of_ne_zero (algebraMap F K) p hp.ne'
  have : Nonempty ι := Fintype.card_pos_iff.mp
    (hn.symm ▸ Nat.add_pos_left (pow_pos hp _) _)
  apply rank_one_reduction (K := K) A Q hc hr
  intro u v
  have he : p^a = 1 ∨ (↑(p^a) : K) = 0 := by
    cases a with
    | zero => simp
    | succ a => right; rw [Nat.cast_pow,CharP.cast_eq_zero,zero_pow (by omega)]
  have he' : (m : K) = 0 := by
    obtain ⟨r,rfl⟩ := hd
    rw [Nat.cast_mul,Nat.cast_pow,CharP.cast_eq_zero,zero_pow hb.ne',zero_mul]
  exact split_good hn (pow_pos hp _) hm he (fun e => by simpa [e] using he')
    (pure_pow p a) (works_blocks (general_peel hq hb hsize _ u) (pure_pow p b) hd)
    (works_blocks (general_peel hq hb hsize _ v) (pure_pow p b) hd)

end ThompsonCyclicMatrix
