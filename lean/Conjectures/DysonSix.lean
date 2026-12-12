import Conjectures.DysonSix.Bridge
import Conjectures.DysonSix.Checks
import Conjectures.DysonSix.Labels

/-!
## A regular induced six in every graph on 47 vertices

Transpositions generate the two permutation groups on a flag.
Complementation acts on the coordinates by a permutation depending
only on the four root vertices, preserving the Gram products.
-/

namespace DysonSix.Raw

open Search Finset
open scoped Classical
noncomputable section

private def cf (H : SimpleGraph Pattern) (i : ℕ) :=
  if h : i < 15 then abit H ⟨i,h⟩ else 0

private theorem partial_lt (H : SimpleGraph Pattern) (i : ℕ) :
    ∑ j ∈ range i, cf H j * 2^j < 2^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,pow_succ]
    have h : cf H i ≤ 1 := by unfold cf abit; split_ifs <;> decide
    have := Nat.mul_le_mul_right (2^i) h
    omega

private theorem encode_div (H : SimpleGraph Pattern) (i : Bits) :
    encode H / 2^i.val % 2 = abit H i := by
  have t : encode H = ∑ j ∈ range 15, cf H j * 2^j := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => by simp [cf,j.isLt]
  let b := i.val
  have hb : b+1 ≤ 15 := i.isLt
  have low := partial_lt H b
  rw [t,← Nat.mod_mul_right_div_self,← pow_succ]
  have hi : ∀ k, b+1 ≤ k → (∑ j ∈ range k, cf H j * 2^j) % 2^(b+1) =
      (∑ j ∈ range (b+1), cf H j * 2^j) % 2^(b+1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [sum_range_succ,Nat.add_mod,Nat.mod_eq_zero_of_dvd
        (dvd_mul_of_dvd_right (pow_dvd_pow _ hk) _),add_zero,Nat.mod_mod,ih]
  rw [hi _ hb,Nat.mod_eq_of_lt (partial_lt H _),sum_range_succ,mul_comm (cf H b),
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt low,zero_add]
  simp [cf,b,i.isLt]

theorem get_encode (H : SimpleGraph Pattern) (i : Bits) :
    get (encode H) 1 i.val = abit H i := by
  change ((encode H >>> (1*i.val)) &&& (2^1-1)) = _
  rw [one_mul,Nat.shiftRight_eq_div_pow,← encode_div]
  change _ = encode H / 2^i.val % 2^1
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
  exact Bool.and_comm _ _

private theorem move_eq (a d : ℕ) :
    move a d 15 = ∑ i : Bits, get a 1 (get d 4 i.val) * 2^i.val := by
  suffices ∀ n : ℕ, move a d n = ∑ i ∈ range n, get a 1 (get d 4 i) * 2^i by
    rw [this,← Fin.sum_univ_eq_sum_range]
  intro n
  induction n with
  | zero => simp [move]
  | succ n ih =>
    rw [move,ih,sum_range_succ,add_comm]
    exact congrArg (fun x => x + ∑ i ∈ range n, get a 1 (get d 4 i) * 2^i)
      (Nat.shiftLeft_eq (get a 1 (get d 4 n)) n)

variable (cert : Indices 0)

def Key (p : Equiv.Perm (Fin 4)) (q : Equiv.Perm (Fin 2)) : Prop :=
  ∃ k : Fin 8, ∀ i : Bits, get (action k) 4 i =
    (idx6 (Sum.map p q (hi i)) (Sum.map p q (lo i))).val

instance (p : Equiv.Perm (Fin 4)) (q : Equiv.Perm (Fin 2)) : Decidable (Key p q) := by
  unfold Key
  infer_instance

include cert

theorem invariant_one (H : SimpleGraph Pattern) (p : Equiv.Perm (Fin 4))
    (q : Equiv.Perm (Fin 2)) (h : Key p q) :
    idx (encode (H.comap (Sum.map p q))) = idx (encode H) := by
  obtain ⟨k,hk⟩ := h
  have t : encode (H.comap (Sum.map p q)) = move (encode H) (action k) 15 := by
    rw [move_eq,encode]
    apply sum_congr rfl
    intro i _
    rw [hk,get_encode,abit_perm]
  rw [t]
  have a := cert _ (Nat.zero_le _) (enc_lt H)
  simp only [testID,Bool.and_eq_true] at a
  exact Nat.beq_eq.mp (allN_spec _ _ a.2 k k.isLt)

omit cert in
private theorem induction_swaps {α : Type} [Fintype α] [DecidableEq α] (P : Equiv.Perm α → Prop)
    (id : P (Equiv.refl _))
    (step : ∀ (p : Equiv.Perm α) (x y : α), P p → P (p.trans (Equiv.swap x y))) :
    ∀ p, P p := by
  let s (p : Equiv.Perm α) := univ.filter fun i => p i ≠ i
  suffices ∀ n, ∀ p, (s p).card < n → P p from fun p => this _ p (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro p h; omega
  | succ n ih =>
    intro p hp
    by_cases h : ∀ x, p x = x
    · rwa [show p = Equiv.refl _ from Equiv.ext h]
    push Not at h
    obtain ⟨x,hx⟩ := h
    let q := p.trans (Equiv.swap x (p x))
    have sub : s q ⊂ s p := by
      refine ⟨fun i hi => ?_,fun bad => ?_⟩
      · refine mem_filter.mpr ⟨mem_univ _, fun he => (mem_filter.mp hi).2 ?_⟩
        have hn : i ≠ x := by rintro rfl; contradiction
        have hn' : i ≠ p x := by rw [← he]; exact p.injective.ne hn
        simp [q,he,Equiv.swap_apply_of_ne_of_ne hn hn']
      · have t := (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ x,hx⟩))).2
        simp [q] at t
    have eq : q.trans (Equiv.swap x (p x)) = p := by ext; simp [q]
    rw [← eq]
    exact step q x (p x) (ih _ (by have := card_lt_card sub; omega))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem invariant (p : Equiv.Perm (Fin 4)) (q : Equiv.Perm (Fin 2)) (H : SimpleGraph Pattern) :
    idx (encode (H.comap (Sum.map p q))) = idx (encode H) := by
  have e₁ : ∀ x y, Key (Equiv.swap x y) (Equiv.refl _) := by decide +kernel
  have e₂ : ∀ x y, Key (Equiv.refl _) (Equiv.swap x y) := by decide +kernel
  revert H
  induction p using induction_swaps with
  | id =>
    induction q using induction_swaps with
    | id =>
      intro H
      rw [show Sum.map (Equiv.refl (Fin 4)) (Equiv.refl (Fin 2)) = id by
        funext i; cases i <;> rfl]
      rfl
    | step q x y ih =>
      intro H
      refine Eq.trans ?_ (invariant_one cert H _ _ (e₂ x y))
      refine Eq.trans ?_ (ih _)
      congr 2
      ext i j
      cases i <;> cases j <;> rfl
  | step p x y ih =>
    intro H
    refine Eq.trans ?_ (invariant_one cert H _ _ (e₁ x y))
    refine Eq.trans ?_ (ih _)
    congr 2
    ext i j
    cases i <;> cases j <;> rfl

end
end DysonSix.Raw

namespace DysonSix

open Finset Search
open scoped Classical
noncomputable section

namespace Raw

variable (cert : Indices 0) (all : Labels 0)

include cert

theorem id_lt (H : SimpleGraph Pattern) : idOf H < 640 := by
  have t := cert _ (Nat.zero_le _) (enc_lt H)
  simp only [testID,Bool.and_eq_true,Nat.blt_eq] at t
  exact t.1.1

theorem companion (H : SimpleGraph Pattern) :
    idOf Hᶜ = bif swapBlock (encode H % 64) then partner (idOf H) else idOf H := by
  have t := cert _ (Nat.zero_le _) (enc_lt H)
  simp only [testID,Bool.and_eq_true,Nat.beq_eq] at t
  rw [idOf,enc_compl]
  exact t.1.2

theorem symm_forms : Symmetric vectors ∧ Symmetric coded := by
  constructor
  · intro H p q
    simp only [vectors,idOf,invariant cert]
  · intro H p q
    funext u
    simp only [coded,idOf,invariant cert]

def shuffle (b : Bool) : Equiv.Perm (Fin 140) := bif b then exchange else Equiv.refl _

include all

theorem vectors_compl (H : SimpleGraph Pattern) (i : Fin 140) :
    vectors Hᶜ i = vectors H (shuffle (swapBlock (encode H % 64)) i) := by
  have hm := companion cert H
  have ht := id_lt cert Hᶜ
  unfold vectors
  cases h : swapBlock (encode H % 64)
  · rw [h,Bool.cond_false] at hm
    rw [hm]
    rfl
  · rw [h,Bool.cond_true] at hm
    rw [hm] at ht ⊢
    exact label_mate all (id_lt cert H) ht i

omit cert all in
private theorem same_root (A B : SimpleGraph Pattern)
    (h : ∀ i j, A.Adj (.inl i) (.inl j) ↔ B.Adj (.inl i) (.inl j)) :
    encode A % 64 = encode B % 64 := by
  unfold encode
  rw [Finset.sum_nat_mod,Finset.sum_nat_mod (f := fun i => abit B i * 2^i.val)]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases lt : i.val < 6
  · have t : ∀ j : Bits, j.val < 6 →
        ∃ x y : Fin 4, hi j = .inl x ∧ lo j = .inl y := by decide +kernel
    obtain ⟨x,y,hx,hy⟩ := t i lt
    simp [abit,hx,hy,h]
  · have d : 64 ∣ (2:ℕ)^i.val := pow_dvd_pow 2 (show 6 ≤ i.val by omega)
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right d _),
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right d _)]

theorem pair_invariant (H : Graph 8) (R P Q : Finset (Fin 8))
    (hr : R.card = 4) (hp : P.card = 2) (hq : Q.card = 2)
    (dp : P ⊆ univ \ R) (dq : Q ⊆ univ \ R) :
    gram (values vectors Hᶜ) R P Q = gram (values vectors H) R P Q := by
  obtain ⟨r,rfl⟩ := labelling R hr
  obtain ⟨p,rfl⟩ := labelling P hp
  obtain ⟨q,rfl⟩ := labelling Q hq
  have inj (b : Fin 2 ↪ Fin 8) (d : span b ⊆ univ \ span r) :
      Function.Injective (Sum.elim r b) := by
    have ne (i j) : r i ≠ b j := fun e =>
      (mem_sdiff.mp (d (mem_map.mpr ⟨j,mem_univ _,rfl⟩))).2 (mem_map.mpr ⟨i,mem_univ _,e⟩)
    intro x y he
    cases x <;> cases y
    · exact congrArg Sum.inl (r.injective he)
    · exact (ne _ _ he).elim
    · exact (ne _ _ he.symm).elim
    · exact congrArg Sum.inr (b.injective he)
  have cmp (b : Fin 2 ↪ Fin 8) (d : span b ⊆ univ \ span r) :
      Hᶜ.comap (Sum.elim r b) = (H.comap (Sum.elim r b))ᶜ := by
    ext x y
    simp [SimpleGraph.comap_adj,SimpleGraph.compl_adj,ne_eq,(inj b d).eq_iff]
  have e := same_root (H.comap (Sum.elim r p)) (H.comap (Sum.elim r q)) (fun _ _ => Iff.rfl)
  unfold gram
  have hf := (symm_forms cert).1
  rw [values_span hf,values_span hf,values_span hf,values_span hf,cmp p dp,cmp q dq]
  simp_rw [vectors_compl cert all,e]
  exact Equiv.sum_comp _ (fun j => vectors (H.comap (Sum.elim r p)) j *
    vectors (H.comap (Sum.elim r q)) j)

theorem compl_points (H : Graph 8) : points vectors Hᶜ univ = points vectors H univ := by
  unfold points
  rw [show (fun (a b : Fin 8) => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (Fin 8)) from Subsingleton.elim ..]
  unfold score
  refine sum_congr rfl fun R hr => sum_congr rfl fun P hp => sum_congr rfl fun Q hq => ?_
  rw [pair_invariant cert all H R P Q (mem_powersetCard.mp hr).2
    (mem_powersetCard.mp hp).2 (mem_powersetCard.mp hq).2
    (mem_powersetCard.mp hp).1 (mem_powersetCard.mp hq).1]

theorem bound (tests : From 0) {V : Type*} [Fintype V] (G : SimpleGraph V)
    (n : Fintype.card V = 47) : Conclusion G := by
  obtain ⟨hf,hc⟩ := symm_forms cert
  refine of_windows vectors hf (compl_points cert all) ?_ G n
  intro i hi H e
  exact packed_point H hc hf (fun F => label_rep all (id_lt cert F)) e
    (tests i (Nat.zero_le i) hi)

end Raw
end
end DysonSix

open scoped Classical in
/-- Every finite simple graph on exactly 47 vertices has a regular
induced subgraph on exactly six vertices. Thus Dyson's N₆ is at most 47. -/
theorem DysonSix.regular_induced_six {V : Type*} [Fintype V] (G : SimpleGraph V)
    (n : Fintype.card V = 47) :
    ∃ S : Finset V, S.card = 6 ∧ ∃ d : ℕ, (G.induce (↑S : Set V)).IsRegularOfDegree d :=
  DysonSix.Raw.bound DysonSix.Raw.indicesOK DysonSix.Raw.allLabels DysonSix.Raw.checked G n
