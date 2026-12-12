import Conjectures.KettingerMolesRelativeDavenportMonotonicity
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Multiset.Replicate

/-!
# Kettinger–Moles monotonicity with a large cyclic factor

For distinct primes p, q and m = p^(a+1), take a product A of cyclic
p-groups with d*(A) < m. If q < p or d*(A) < p exp(A), prove Conjecture 2.16
and the index-at-least-three deletion theorem on (A × C_m) × C_q.
-/

open KettingerMolesRelativeDavenportMonotonicity

namespace DavenportBeyondPQ

variable {A B G : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup G]
  {p q a b m n r c i j : ℕ}

section Olson

private def diffProd {R : Type} [CommRing R] (f : A → R) (s : Multiset A) :=
  (s.map (fun x => 1 - f x)).prod

omit [AddCommGroup A] in
private lemma dp_cons {R : Type} [CommRing R] (f : A → R) (x : A) (s : Multiset A) :
    diffProd f (x ::ₘ s) = (1 - f x) * diffProd f s := by simp [diffProd]

/-- Augmentation products of length above c vanish, even after mapping
into any commutative ring of characteristic p. -/
private def Kills (p : ℕ) (A : Type) [AddCommGroup A] (c : ℕ) : Prop :=
  ∀ (R : Type) [CommRing R] [CharP R p] (f : A → R), f 0 = 1 →
    (∀ x y, f (x+y) = f x * f y) → ∀ s, c < Multiset.card s → diffProd f s = 0

private lemma fpow {R : Type} [CommRing R] {f : A → R}
    (h0 : f 0 = 1) (hm : ∀ x y, f (x+y) = f x * f y) (x : A) (n : ℕ) :
    f (n • x) = f x ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [succ_nsmul, hm, ih, pow_succ]

private lemma zn (n : ℕ) (x : ZMod n) : n • x = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma kill_cyc (hp : p.Prime) (a : ℕ) : Kills p (ZMod (p^a)) (p^a-1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  intro R _ _ f h0 hm s hs
  have hh : (1 - f 1) ^ (p^a) = 0 := by
    rw [sub_pow_char_pow _ _ a (p := p), one_pow, ← fpow h0 hm, zn, h0, sub_self]
  have hd : (1 - f 1) ^ s.card ∣ diffProd f s := by
    have H := Multiset.prod_dvd_prod_of_dvd (S := s) (fun _ => 1 - f 1)
      (fun x => 1 - f x) (by
        intro x _
        have h := one_sub_dvd_one_sub_pow (f 1) x.val
        rw [← fpow h0 hm, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at h
        exact h)
    simpa [diffProd] using H
  have h := dvd_trans (pow_dvd_pow (1 - f 1) (show p^a ≤ s.card by omega)) hd
  rwa [hh, zero_dvd_iff] at h

private lemma kill_prod (ha : Kills p A a) (hb : Kills p B b) :
    Kills p (A × B) (a+b) := by
  intro R _ _ f h0 hm s hs
  let g := fun x : A => f (x, 0)
  let k := fun y : B => f (0, y)
  have hg := ha R g h0 (fun x y => by simpa [g] using hm (x, 0) (y, 0))
  have hk := hb R k h0 (fun x y => by simpa [k] using hm (0, x) (0, y))
  suffices H : ∀ u v, a+b < s.card + Multiset.card u + Multiset.card v →
      diffProd f s * diffProd g u * diffProd k v = 0 by
    simpa [diffProd] using H 0 0 (by simpa using hs)
  clear hs
  induction s using Multiset.induction_on with
  | empty =>
    intro u v h
    simp only [Multiset.card_zero] at h
    by_cases h' : a < u.card
    · rw [hg u h', mul_zero, zero_mul]
    rw [hk v (by omega), mul_zero]
  | cons z s ih =>
    intro u v h
    rw [Multiset.card_cons] at h
    have h1 := ih (z.1 ::ₘ u) v (by rw [Multiset.card_cons]; omega)
    have h2 := ih u (z.2 ::ₘ v) (by rw [Multiset.card_cons]; omega)
    have he : f z = g z.1 * k z.2 := by simpa [g, k] using hm (z.1, 0) (0, z.2)
    rw [dp_cons] at h1 h2
    rw [dp_cons, he]
    linear_combination h1 + g z.1 * h2

open AddMonoidAlgebra in
private lemma dp_ne (hp : p.Prime) {s : Multiset A} (hs : Free s) :
    diffProd (fun a : A => single a (1 : ZMod p)) s ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let f := fun a : A => single a (1 : ZMod p)
  have outside (t : Multiset A) (x : A) (hx : ∀ u ≤ t, Multiset.sum u ≠ x) :
      (diffProd f t).coeff x = 0 := by
    induction t using Multiset.induction_on generalizing x with
    | empty =>
      have hn : (0 : A) ≠ x := hx 0 le_rfl
      simp [diffProd, one_def, hn]
    | cons a t ih =>
      have h := ih x (fun u hu => hx u (hu.trans (Multiset.le_cons_self t a)))
      have h' := ih (-a+x) (by
        intro u hu he
        apply hx (a ::ₘ u) ((Multiset.cons_le_cons_iff a).mpr hu)
        rw [Multiset.sum_cons, he, add_neg_cancel_left])
      rw [dp_cons, sub_mul, one_mul, coeff_sub, Finsupp.sub_apply]
      simp only [f, coeff_single_mul_apply, one_mul] at h h' ⊢
      rw [h, h', sub_zero]
  suffices (diffProd f s).coeff 0 = 1 by
    intro he
    change diffProd f s = 0 at he
    rw [he] at this
    simp at this
  induction s using Multiset.induction_on with
  | empty => simp [diffProd, one_def]
  | cons a t ih =>
    obtain ⟨ht, ha⟩ := Free.cons_iff.mp hs
    have h' := outside t (-a + 0) (by
      intro u hu he
      apply ha u hu
      rw [he, add_neg_cancel_left])
    rw [dp_cons, sub_mul, one_mul, coeff_sub, Finsupp.sub_apply, ih ht]
    change 1 - (single a 1 * diffProd f t).coeff 0 = 1
    rw [coeff_single_mul_apply, h', mul_zero, sub_zero]

private lemma charAlg (hp : p.Prime) (A : Type) [AddCommGroup A] :
    CharP (AddMonoidAlgebra (ZMod p) A) p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [CharP.charP_iff_prime_eq_zero hp, AddMonoidAlgebra.natCast_def, ZMod.natCast_self]
  simp

private lemma olson (hp : p.Prime) (h : Kills p A c) {s : Multiset A} (hs : Free s) :
    s.card ≤ c := by
  have : Fact p.Prime := ⟨hp⟩
  have := charAlg hp A
  by_contra! h'
  exact dp_ne hp hs (h _ _ AddMonoidAlgebra.one_def.symm
    (by intro x y; rw [AddMonoidAlgebra.single_mul_single, mul_one]) s h')

/-- x is divisible by n in the ambient group. -/
def Deep (n : ℕ) (x : A) : Prop := ∃ y, x = n • y

open AddMonoidAlgebra in
private lemma weighted (hp : p.Prime) (h : Kills p A c)
    {t : Multiset A} {z : A} (hs : Free (z ::ₘ t))
    (he : Deep (p^i) z) : t.card + p^i ≤ c := by
  have : Fact p.Prime := ⟨hp⟩
  have := charAlg hp A
  obtain ⟨x, rfl⟩ := he
  by_contra! hc
  let f := fun a : A => single a (1 : ZMod p)
  have h0 : f 0 = 1 := one_def.symm
  have hm : ∀ x y, f (x+y) = f x * f y := by
    intro x y; simp [f, single_mul_single]
  have hk := h _ f h0 hm (Multiset.replicate (p^i) x + t)
    (by rw [Multiset.card_add, Multiset.card_replicate]; omega)
  apply dp_ne hp hs
  change diffProd f _ = 0
  rw [dp_cons, fpow h0 hm]
  simpa only [diffProd, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, sub_pow_char_pow _ _ i (p := p), one_pow] using hk

private lemma total_bound (hp : p.Prime) (h : Kills p A c) {s : Multiset A} (hs : Free s)
    (hs0 : s ≠ 0) (he : Deep (p^i) s.sum) : s.card + p^i ≤ c+1 := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs0
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨x, hx⟩ := he
  rw [Multiset.sum_cons] at hx
  have := weighted hp h hs.exchange (i := i) ⟨-x, by rw [hx, smul_neg]⟩
  rw [Multiset.card_cons]
  omega

end Olson

section Blocks

omit [AddCommGroup A] in
private lemma split_le {s t u : Multiset A} (h : u ≤ s + t) :
    ∃ a ≤ s, ∃ b ≤ t, u = a + b := by
  induction s using Multiset.induction_on generalizing u with
  | empty => exact ⟨0, le_rfl, u, by simpa using h, by simp⟩
  | cons x s ih =>
    rw [Multiset.cons_add] at h
    by_cases hx : x ∈ u
    · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hx
      obtain ⟨a, ha, b, hb, rfl⟩ := ih ((Multiset.cons_le_cons_iff x).mp h)
      exact ⟨_, (Multiset.cons_le_cons_iff x).mpr ha, b, hb, by simp⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := ih ((Multiset.le_cons_of_notMem hx).mp h)
    exact ⟨a, ha.trans (Multiset.le_cons_self s x), b, hb, rfl⟩

omit [AddCommGroup A] [AddCommGroup B] in
private lemma map_le {s : Multiset A} {t : Multiset B} {f : A → B} (h : t ≤ s.map f) :
    ∃ a ≤ s, t = a.map f := by
  induction s using Multiset.induction_on generalizing t with
  | empty => exact ⟨0, le_rfl, by simpa using h⟩
  | cons x s ih =>
    rw [Multiset.map_cons] at h
    by_cases hx : f x ∈ t
    · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
      obtain ⟨a, ha, rfl⟩ := ih ((Multiset.cons_le_cons_iff (f x)).mp h)
      exact ⟨_, (Multiset.cons_le_cons_iff x).mpr ha, by simp⟩
    obtain ⟨a, ha, rfl⟩ := ih ((Multiset.le_cons_of_notMem hx).mp h)
    exact ⟨a, ha.trans (Multiset.le_cons_self s x), rfl⟩

omit [AddCommGroup A] in
private lemma cut {s : Multiset A} (h : n ≤ s.card) : ∃ t ≤ s, Multiset.card t = n := by
  induction s using Multiset.induction_on generalizing n with
  | empty => exact ⟨0, le_rfl, by simp at h; simp [h]⟩
  | cons x s ih =>
    cases n with
    | zero => exact ⟨0, Multiset.zero_le _, rfl⟩
    | succ n =>
      obtain ⟨a, ha, hh⟩ := ih (n := n) (by rw [Multiset.card_cons] at h; omega)
      exact ⟨_, (Multiset.cons_le_cons_iff x).mpr ha, by simp [hh]⟩

omit [AddCommGroup A] in
private lemma block {s : Multiset A} {f : A → B} (h : ¬ Free (s.map f)) :
    ∃ t ≤ s, t ≠ 0 ∧ (t.map f).sum = 0 := by
  unfold Free at h
  push Not at h
  obtain ⟨t, ht, he, hn⟩ := h
  obtain ⟨a, ha, rfl⟩ := map_le ht
  exact ⟨a, ha, fun H => hn (by simp [H]), he⟩

private lemma ordinary (hp : p.Prime) (h : Kills p B c) (π : A →+ B)
    {s : Multiset A} (hc : c < s.card) :
    ∃ t ≤ s, t ≠ 0 ∧ π t.sum = 0 := by
  obtain ⟨t, ht, hn, he⟩ := block (s := s) (f := π)
    (fun hf => hc.not_ge (by simpa using olson hp h hf))
  exact ⟨t, ht, hn, by rwa [map_multiset_sum]⟩

private lemma properBlock (hp : p.Prime) (h : Kills p B c) (π : A →+ B)
    {s : Multiset A} (hc : c + 1 < s.card) (he : π s.sum = 0) :
    ∃ t u, s = t + u ∧ t ≠ 0 ∧ u ≠ 0 ∧ π t.sum = 0 ∧ π u.sum = 0 := by
  obtain ⟨v, hv, hl⟩ := cut hc.le
  obtain ⟨t, ht, hn, hz⟩ := ordinary hp h π (s := v) (by omega)
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp (ht.trans hv)
  rw [Multiset.sum_add, map_add, hz, zero_add] at he
  refine ⟨t, u, rfl, hn, ?_, hz, he⟩
  intro hu
  rw [hu, add_zero] at hc
  have := Multiset.card_le_card ht
  omega

private lemma one_or_two {m n : ℕ} (hm : m ∣ n) (hn : 0 < n) (hl : n < 3*m) :
    n = m ∨ n = 2*m := by
  by_cases hh : n < 2*m
  · exact Or.inl (Nat.eq_of_dvd_of_lt_two_mul hn.ne' hm hh)
  obtain ⟨z, hz⟩ := hm
  rcases le_or_gt z 2 with h | h
  · have := Nat.mul_le_mul_left m h
    omega
  have := Nat.mul_le_mul_left m (show 3 ≤ z from h)
  omega

/-- Count lengths modulo m. In the tight two-block case mark
the negative of the total with length h = p^i. Taking a complement
if the mark occurs produces a block of length c+1 or m+c+1. -/
private lemma shortBlock (hp : p.Prime) (hm : m = p^a)
    (h : Kills p B (m+c-1)) (hd : c < m) (π : A →+ B)
    {s : Multiset A} (he : Deep (p^i) (π s.sum)) (hi : p^i ≤ m)
    (hc : 2*m+c-1 ≤ s.card ∨ s.card + p^i = 2*m+c+1) :
    ∃ t ≤ s, t ≠ 0 ∧ π t.sum = 0 ∧ t.card ≤ m := by
  let f := fun x => (π x, (1 : ZMod m))
  have hk : Kills p (B × ZMod m) (m+c-1 + (m-1)) :=
    kill_prod h (hm.symm ▸ kill_cyc hp a)
  have heq (t : Multiset A) : (t.map f).sum = (π t.sum, (t.card : ZMod m)) := by
    induction t using Multiset.induction_on with
    | empty => simp; rfl
    | cons x t ih => simp [f] at ih ⊢; rw [ih]; simp [add_comm]
  suffices H : ∃ t ≤ s, π t.sum = 0 ∧
      (t.card = m ∨ t.card = 2*m ∨ t.card = c+1 ∨ t.card = m+c+1) by
    obtain ⟨t, ht, ht0, hlen⟩ := H
    by_cases hle : t.card ≤ m
    · exact ⟨t, ht, Multiset.card_pos.mp (by omega), ht0, hle⟩
    obtain ⟨r, l, rfl, hr, hℓ, hr0, hℓ0⟩ :=
      properBlock hp h π (s := t) (by omega) ht0
    simp only [Multiset.card_add] at hlen
    by_cases hrm : r.card ≤ m
    · exact ⟨r, (Multiset.le_add_right _ _).trans ht, hr, hr0, hrm⟩
    exact ⟨l, (Multiset.le_add_left _ _).trans ht, hℓ, hℓ0, by omega⟩
  have unmarked {v : Multiset A} (hv : v ≤ s) (hvl : v.card < 3*m)
      (hf : ¬ Free (v.map f)) :
      ∃ t ≤ s, π t.sum = 0 ∧
        (t.card = m ∨ t.card = 2*m ∨ t.card = c+1 ∨ t.card = m+c+1) := by
    obtain ⟨t, ht, hn, hz⟩ := block hf
    rw [heq] at hz
    have hm' : m ∣ t.card := (ZMod.natCast_eq_zero_iff _ _).mp (congrArg Prod.snd hz)
    have := one_or_two hm' (Multiset.card_pos.mpr hn)
      ((Multiset.card_le_card ht).trans_lt hvl)
    exact ⟨t, ht.trans hv, congrArg Prod.fst hz, by omega⟩
  rcases hc with hc | hc
  · obtain ⟨v, hv, hl⟩ := cut hc
    apply unmarked hv (by omega)
    intro hf
    have := olson hp hk hf
    rw [Multiset.card_map] at this
    omega
  obtain ⟨v, hv, hl⟩ := cut (show s.card-2 ≤ s.card by omega)
  by_cases hf : Free (v.map f)
  swap
  · exact unmarked hv (by omega) hf
  let z := (-π s.sum, (↑(p^i) : ZMod m))
  have hz : Deep (p^i) z := by
    obtain ⟨x,hx⟩ := he
    exact ⟨(-x,1), Prod.ext (by simp [z, hx]) (by simp [z, nsmul_eq_mul])⟩
  have hn : ¬ Free (z ::ₘ v.map f) := by
    intro ht
    have := weighted hp hk ht hz
    rw [Multiset.card_map] at this
    omega
  rw [Free.cons_iff, and_iff_right hf] at hn
  push Not at hn
  obtain ⟨t, ht, ht0⟩ := hn
  obtain ⟨u, hu, rfl⟩ := map_le ht
  rw [heq] at ht0
  have hz' : p^i + u.card = m ∨ p^i + u.card = 2*m := by
    apply one_or_two
    · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
      exact congrArg Prod.snd ht0
    · have := pow_pos hp.pos i
      omega
    · have := Multiset.card_le_card hu
      omega
  have hx : -π s.sum + π u.sum = 0 := congrArg Prod.fst ht0
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.mp (hu.trans hv)
  rw [Multiset.sum_add, map_add, neg_add, add_comm (-π u.sum), add_assoc,
    neg_add_cancel, add_zero] at hx
  rw [Multiset.card_add] at hc
  exact ⟨t, Multiset.le_add_left _ _, neg_eq_zero.mp hx, by omega⟩

private lemma pack {u s : Multiset A} (h : Free (u+s)) (hn : u ≠ 0) :
    Free (u.sum ::ₘ s) := by
  refine Free.cons_iff.mpr ⟨h.sub (Multiset.le_add_left _ _), ?_⟩
  intro t ht he
  have hz := h (u+t) (Multiset.add_le_add_left ht) (by rwa [Multiset.sum_add])
  exact hn (Multiset.le_zero.mp (hz ▸ Multiset.le_add_right u t))

private lemma free_map {s : Multiset A} (f : A →+ B)
    (h : ∀ t ≤ s, f t.sum = 0 → t = 0) : Free (s.map f) := by
  intro t ht he
  obtain ⟨a, ha, rfl⟩ := map_le ht
  rw [← map_multiset_sum] at he
  rw [h a ha he, Multiset.map_zero]

private lemma pack_step {s t w : Multiset A} (h : Free (t + s + w)) (ht : t ≠ 0) :
    Free (s + (t.sum ::ₘ w)) := by
  rw [add_assoc] at h
  rw [Multiset.add_cons]; exact pack h ht

private lemma kernel_small (hq : 0 < q) {w : Multiset (B × ZMod q)}
    (hw : Free w) (hz : ∀ x ∈ w, x.1 = 0) : w.card < q := by
  have : NeZero q := ⟨hq.ne'⟩
  have hf : Free (w.map (AddMonoidHom.snd B (ZMod q))) := by
    apply free_map
    intro t ht he
    apply hw t ht
    refine Prod.ext ?_ he
    change AddMonoidHom.fst B (ZMod q) t.sum = 0
    rw [map_multiset_sum]
    apply Multiset.sum_eq_zero
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    exact hz b (Multiset.mem_of_le ht hb)
  obtain ⟨U, hU, -⟩ := hf.subsums
  have hh := U.card_le_natCard
  rw [Nat.card_zmod, hU, Multiset.card_map] at hh
  exact hh

private lemma new_zero {π : G →+ B} {w t : Multiset G} (hw : ∀ x ∈ w, π x = 0)
    (ht : π t.sum = 0) : ∀ x ∈ t.sum ::ₘ w, π x = 0 := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact ht
  exact hw x hx

/-- Compress in the image, keeping previously packed blocks in w. -/
private lemma compressed (hp : p.Prime) (hm : m = p^a)
    (π : G →+ B) {y : G} (hker : ∀ {w : Multiset G}, Free w → (∀ x ∈ w, π x = 0) →
      (π y = 0 → w.sum = y) → w.card < q)
    (h : Kills p B (m+c-1)) (hd : c < m) (hi : p^i ≤ m)
    (k : ℕ) {s w : Multiset G}
    (hf : Free (s+w)) (hz : ∀ x ∈ w, π x = 0)
    (hy : (s+w).sum = y) (hsize : k+w.card = q) (he : Deep (p^i) (π s.sum)) :
    s.card + p^i ≤ k*m + c := by
  have terminal {s w : Multiset G} (hf : Free (s+w)) (hz : ∀ x ∈ w, π x = 0)
      (hy : (s+w).sum = y) (hs : s ≠ 0) (h0 : π y = 0) : w.card+1 < q := by
    have hw : π w.sum = 0 := by
      rw [map_multiset_sum]
      apply Multiset.sum_eq_zero
      intro z h
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp h
      exact hz x hx
    rw [← hy, Multiset.sum_add, map_add, hw, add_zero] at h0
    rw [← Multiset.card_cons s.sum]
    exact hker (pack hf hs) (new_zero hz h0)
      (fun _ => by rwa [Multiset.sum_cons, ← Multiset.sum_add])
  induction k generalizing s w with
  | zero =>
    by_cases h : s = 0
    · rw [h, zero_add] at hf hy
      have := hker hf hz (fun _ => hy)
      omega
    by_cases h0 : π y = 0
    · have := terminal hf hz hy h h0
      omega
    have := hker (hf.sub (Multiset.le_add_left _ _)) hz (fun hy' => (h0 hy').elim)
    omega
  | succ k ih =>
    rw [Nat.succ_mul]
    by_contra! hlen
    by_cases hk : k = 0
    · subst k
      rw [zero_mul] at hlen
      have hn : s ≠ 0 := Multiset.card_pos.mp (by omega)
      by_cases h0 : π y = 0
      · have := terminal hf hz hy hn h0
        omega
      have hh : ¬ Free (s.map π) := by
        intro hfree
        have hdeep : Deep (p^i) (s.map π).sum := by rw [← map_multiset_sum]; exact he
        have hw := total_bound hp h hfree (mt Multiset.map_eq_zero.mp hn) hdeep
        rw [Multiset.card_map] at hw
        omega
      obtain ⟨t, ht', htn, ht0⟩ := block hh
      rw [← map_multiset_sum] at ht0
      have hf' := pack (hf.sub (Multiset.add_le_add_right ht' (u := w))) htn
      have := hker hf' (new_zero hz ht0) (fun hh => (h0 hh).elim)
      rw [Multiset.card_cons] at this
      omega
    -- Shorten to the exact threshold by coalescing part of the sequence.
    obtain ⟨u, hu, hl⟩ := cut
      (show k*m + m + c - p^i ≤ s.card by omega)
    obtain ⟨v, hv⟩ := Multiset.le_iff_exists_add.mp hu
    have hc := congrArg Multiset.card hv
    rw [Multiset.card_add] at hc
    let r := v.sum ::ₘ u
    have hr : r.sum = s.sum := by simp [hv, r, add_comm]
    have hlen' : r.card + p^i = k*m + m + c + 1 := by
      rw [show r.card = u.card+1 from Multiset.card_cons _ _]
      omega
    have hfree : Free (r+w) := by
      have hv' : Free (v + (u+w)) := by rwa [← add_assoc, add_comm v, ← hv]
      dsimp [r]
      rw [Multiset.cons_add]
      exact pack hv' (Multiset.card_pos.mp (by omega))
    have hdeep : Deep (p^i) (π r.sum) := by rw [hr]; exact he
    have hsize' : 2*m+c-1 ≤ r.card ∨ r.card+p^i = 2*m+c+1 := by
      rcases eq_or_ne k 1 with h1 | h1
      · rw [h1, one_mul] at hlen'
        omega
      have := Nat.mul_le_mul_right m (show 2 ≤ k by omega)
      omega
    obtain ⟨t, ht', hn, ht0, htm⟩ := shortBlock hp hm h hd π hdeep hi hsize'
    obtain ⟨l, hrl⟩ := Multiset.le_iff_exists_add.mp ht'
    rw [hrl, Multiset.sum_add, map_add, ht0, zero_add] at hdeep
    rw [hrl] at hfree
    have hy' : (l + (t.sum ::ₘ w)).sum = y := by
      rw [← hy, Multiset.sum_add s, ← hr, hrl, Multiset.sum_add, Multiset.sum_add,
        Multiset.sum_cons, add_comm l.sum, add_right_comm]
    have hh := ih (pack_step hfree hn) (new_zero hz ht0) hy'
      (by rw [Multiset.card_cons]; omega) hdeep
    rw [hrl, Multiset.card_add] at hlen'
    omega

end Blocks

section Construction

private def Long (A : Type) [AddCommGroup A] (c : ℕ) : Prop :=
  ∃ s : Multiset A, Free s ∧ c ≤ s.card

private def Makes (x : A) (c r : ℕ) : Prop :=
  ∃ s : Multiset A, Free s ∧ s.sum = x ∧ c ≤ s.card + r

private lemma Makes.move {x : A} (h : Makes x c r) (e : A ≃+ B) :
    Makes (e x) c r := by
  obtain ⟨s, hs, rfl, hc⟩ := h
  exact ⟨_, hs.equiv e, (map_multiset_sum e s).symm, by simpa using hc⟩

private lemma Makes.weaken {x : A} (h : Makes x c i) (hij : i ≤ j) :
    Makes x c j := by
  obtain ⟨s, hs, rfl, hc⟩ := h
  exact ⟨s, hs, rfl, by omega⟩

private lemma combine {s : Multiset (A × B)} {t : Multiset B}
    (hs : Free (s.map Prod.fst)) (ht : Free t) :
    Free (s + t.map (fun b => ((0 : A), b))) := by
  intro u hu he
  obtain ⟨v, hv, w, hw, rfl⟩ := split_le hu
  obtain ⟨r, hr, rfl⟩ := map_le hw
  have hsum : (r.map (fun b => ((0 : A), b))).sum = (0, r.sum) :=
    (map_multiset_sum (AddMonoidHom.inr A B) r).symm
  rw [Multiset.sum_add, hsum] at he
  have hv0 : v = 0 := by
    refine Multiset.map_eq_zero.mp (hs _ (Multiset.map_le_map hv) ?_)
    change (v.map (AddMonoidHom.fst A B)).sum = 0
    rw [← map_multiset_sum]
    simpa using congrArg Prod.fst he
  have hr0 : r = 0 := ht r hr (by simpa [hv0] using congrArg Prod.snd he)
  simp [hv0, hr0]

private lemma long_prod (ha : Long A a) (hb : Long B b) : Long (A × B) (a+b) := by
  obtain ⟨s, hs, hsa⟩ := ha
  obtain ⟨t, ht, htb⟩ := hb
  have hx : Free ((s.map (fun x => (x, (0 : B)))).map Prod.fst) := by
    simpa [Multiset.map_map, Function.comp_def] using hs
  exact ⟨_, combine hx ht, by simp only [Multiset.card_add, Multiset.card_map]; omega⟩

private lemma extend {x : A} (hx : x ≠ 0) (h : Makes x c r) (hb : Long B b) (y : B) :
    Makes (x,y) (c+b) r := by
  obtain ⟨s, hs, rfl, hc⟩ := h
  obtain ⟨t, ht, hh⟩ := hb
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero
    (show s ≠ 0 by intro h; simp [h] at hx)
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
  let v := (a, y-t.sum) ::ₘ s.map (fun x => (x, (0 : B)))
  have hv : Free (v.map Prod.fst) := by
    simpa [v, Multiset.map_map, Function.comp_def] using hs
  refine ⟨_, combine hv ht, ?_, ?_⟩
  · have h1 : (s.map (fun x => (x, (0 : B)))).sum = (s.sum, 0) :=
      (map_multiset_sum (AddMonoidHom.inl A B) s).symm
    have h2 : (t.map (fun x => ((0 : A), x))).sum = (0, t.sum) :=
      (map_multiset_sum (AddMonoidHom.inr A B) t).symm
    dsimp [v]
    rw [Multiset.sum_add, Multiset.sum_cons, h1, h2]
    ext <;> simp
  · simp only [v, Multiset.card_add, Multiset.card_cons, Multiset.card_map] at hc ⊢
    omega

private lemma long_gen (x : A) (h : ∀ k : ℕ, k • x = 0 ↔ n ∣ k) :
    Long A (n-1) := by
  refine ⟨Multiset.replicate (n-1) x, ?_, by simp⟩
  intro t ht he
  obtain ⟨k, hk, rfl⟩ := Multiset.le_replicate_iff.mp ht
  rw [Multiset.sum_replicate] at he
  by_cases hk' : k = 0
  · simp [hk']
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk') ((h k).mp he)
  by_cases hn : n = 0 <;> omega

private lemma makes_gen (x : A) (h : ∀ k : ℕ, k • x = 0 ↔ n ∣ k)
    (hr : 0 < r) (hrn : r ≤ n) : Makes (r • x) n r := by
  refine ⟨Multiset.replicate (n-r) (-x), ?_, ?_, by rw [Multiset.card_replicate]; omega⟩
  · intro t ht he
    obtain ⟨k, hk, rfl⟩ := Multiset.le_replicate_iff.mp ht
    rw [Multiset.sum_replicate, smul_neg, neg_eq_zero] at he
    by_cases hk' : k = 0
    · simp [hk']
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk') ((h k).mp he)
    omega
  · rw [Multiset.sum_replicate, smul_neg, neg_eq_iff_add_eq_zero, ← add_smul,
      Nat.sub_add_cancel hrn]
    exact (h n).mpr dvd_rfl

private lemma unit_gen (u : (ZMod n)ˣ) (k : ℕ) :
    k • (u : ZMod n) = 0 ↔ n ∣ k := by
  rw [nsmul_eq_mul, ← ZMod.natCast_eq_zero_iff]
  constructor
  · intro he
    calc
      _ = ((k : ZMod n) * u.val) * (↑u⁻¹ : ZMod n) := by simp [mul_assoc]
      _ = 0 := by rw [he, zero_mul]
  · intro he; rw [he, zero_mul]

private lemma pair_gen (hc : q.Coprime m) (u : (ZMod m)ˣ) (v : (ZMod q)ˣ) (k : ℕ) :
    k • ((u : ZMod m), (v : ZMod q)) = 0 ↔ q*m ∣ k := by
  constructor
  · intro he
    exact hc.mul_dvd_of_dvd_of_dvd ((unit_gen v k).mp (congrArg Prod.snd he))
      ((unit_gen u k).mp (congrArg Prod.fst he))
  · intro h
    exact Prod.ext ((unit_gen u k).mpr ((dvd_mul_left _ _).trans h))
      ((unit_gen v k).mpr ((dvd_mul_right _ _).trans h))

private lemma deep0 (n : ℕ) : Deep n (0 : A) := ⟨0, (smul_zero n).symm⟩

private lemma deep_prod {x : A × B} (h : Deep n x.1) (k : Deep n x.2) : Deep n x := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨z, hz⟩ := k
  exact ⟨(y,z), Prod.ext hy hz⟩

private lemma height (p a : ℕ) (x : A) :
    ∃ i ≤ a, Deep (p^i) x ∧ (i = a ∨ ¬Deep (p^(i+1)) x) := by
  classical
  let P := fun i => Deep (p^i) x
  let i := Nat.findGreatest P a
  have hi : i ≤ a := Nat.findGreatest_le a
  refine ⟨i, hi, Nat.findGreatest_spec (Nat.zero_le a) (show P 0 from ⟨x, by simp⟩), ?_⟩
  by_cases h : i = a
  · exact Or.inl h
  exact Or.inr (Nat.findGreatest_is_greatest (Nat.lt_succ_self i) (by omega))

private lemma get_unit (hp : p.Prime) {x : ZMod (p^a)}
    (hx : ¬Deep p x) : ∃ u : (ZMod (p^a))ˣ, (u : ZMod (p^a)) = x := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc : p.Coprime x.val := by
    apply hp.coprime_iff_not_dvd.mpr
    rintro ⟨k, hk⟩
    apply hx
    refine ⟨(k : ZMod (p^a)), ?_⟩
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  exact ⟨ZMod.unitOfCoprime _ (hc.symm.pow_right a), ZMod.natCast_zmod_val x⟩

private lemma primitive (hp : p.Prime) {x : ZMod (p^a)} (h : Deep (p^i) x)
    (hn : ¬Deep (p^(i+1)) x) : ∃ u : (ZMod (p^a))ˣ, x = p^i • (u : ZMod (p^a)) := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨u, rfl⟩ := get_unit hp (x := y) (by
    rintro ⟨z, rfl⟩
    exact hn ⟨z, by rw [pow_succ, mul_smul]⟩)
  exact ⟨u, rfl⟩

private lemma decomp (hp : p.Prime) {x : ZMod (p^a)}
    (h : ¬Deep (p^(i+1)) x) :
    ∃ j ≤ i, j < a ∧ ¬Deep (p^(j+1)) x ∧ ∃ u : (ZMod (p^a))ˣ, x = p^j • (u : ZMod (p^a)) := by
  obtain ⟨j, hj, hj', hs⟩ := height p i x
  have hjn : ¬Deep (p^(j+1)) x := by
    rcases hs with rfl | hs
    · exact h
    exact hs
  have hja : j < a := by
    by_contra! hge
    obtain ⟨y, hy⟩ := hj'
    obtain ⟨t, ht⟩ := Nat.pow_dvd_pow p hge
    rw [ht, mul_smul, zn] at hy
    exact h (hy.symm ▸ deep0 _)
  exact ⟨j, hj, hja, hjn, primitive hp hj' hjn⟩

private def Grow (p : ℕ) (A : Type) [AddCommGroup A] (c : ℕ) : Prop :=
  ∀ (i : ℕ) (x : A), ¬ Deep (p^(i+1)) x → Makes x (c+1) (p^i)

private lemma grow_cyc (hp : p.Prime) (a : ℕ) :
    Grow p (ZMod (p^a)) (p^a-1) := by
  intro i x h
  obtain ⟨j, hj, hja, -, u, rfl⟩ := decomp hp h
  rw [Nat.sub_add_cancel (pow_pos hp.pos a)]
  exact (makes_gen _ (unit_gen u) (pow_pos hp.pos j)
    (Nat.pow_le_pow_right hp.pos hja.le)).weaken (Nat.pow_le_pow_right hp.pos hj)

private lemma grow_prod (ga : Grow p A a) (gb : Grow p B b)
    (ha : Long A a) (hb : Long B b) : Grow p (A × B) (a+b) := by
  intro i x h
  by_cases hx : Deep (p^(i+1)) x.1
  · have hy : ¬ Deep (p^(i+1)) x.2 := fun hh => h (deep_prod hx hh)
    have h' := (extend (x := x.2) (fun he => hy (he.symm ▸ deep0 _)) (gb i x.2 hy) ha x.1).move
      (AddEquiv.prodComm (M := B) (N := A))
    rw [show b+1+a = a+b+1 by omega] at h'
    exact h'
  rw [show a+b+1 = a+1+b by omega]
  exact extend (x := x.1) (fun he => hx (he.symm ▸ deep0 _)) (ga i x.1 hx) hb x.2

end Construction

/-- Record a decomposition into cyclic p-power factors, together with the
sum of the factor orders less one per factor. -/
inductive Factors (p : ℕ) : (A : Type) → [AddCommGroup A] → ℕ → Prop
  | cyclic (a : ℕ) : Factors p (ZMod (p^a)) (p^a-1)
  | prod {A B : Type} [AddCommGroup A] [AddCommGroup B] {a b : ℕ} :
      Factors p A a → Factors p B b → Factors p (A × B) (a+b)

private lemma Factors.data (hp : p.Prime) (ha : Factors p A c) :
    Kills p A c ∧ Grow p A c ∧ Long A c ∧
    ∀ a : ℕ, c < p^a → ∀ x : A, p^a • x = 0 := by
  induction ha with
  | cyclic b =>
    refine ⟨kill_cyc hp b, grow_cyc hp b, long_gen _ (unit_gen 1), ?_⟩
    intro a hc x
    have hba : b ≤ a := by
      by_contra! h
      have := Nat.pow_lt_pow_right hp.one_lt h
      omega
    obtain ⟨z, hz⟩ := Nat.pow_dvd_pow p hba
    rw [hz, mul_smul, zn]
  | prod _ _ ih jh =>
    obtain ⟨hk, hg, hl, hh⟩ := ih
    obtain ⟨jk, jg, jl, jh⟩ := jh
    exact ⟨kill_prod hk jk, grow_prod hg jg hl jl, long_prod hl jl, fun a he x =>
      Prod.ext (hh a (by omega) x.1) (jh a (by omega) x.2)⟩

/-- Weighted projection bound. The kernel need not be cyclic and the
extension need not split. Here q is any bound for D(ker π), not necessarily
prime. When the total is in the kernel, it suffices to bound sequences
there of that very total. The height is tested *after* projection. -/
theorem projection_bound (hp : p.Prime) (ha : Factors p A c) (hd : c < p^a)
    (π : G →+ (A × ZMod (p^a)))
    {s : Multiset G} (hker : ∀ w : Multiset G, Free w → (∀ x ∈ w, π x = 0) →
      (π s.sum = 0 → w.sum = s.sum) → w.card < q)
    (hf : Free s) (hi : i ≤ a) (he : Deep (p^i) (π s.sum)) :
    s.card + p^i ≤ q*p^a+c := by
  have hk : Kills p (A × ZMod (p^a)) (p^a+c-1) := by
    rw [show p^a+c-1 = c+(p^a-1) by omega]
    exact kill_prod (ha.data hp).1 (kill_cyc hp _)
  exact compressed hp rfl π (fun {w} => hker w) hk hd (Nat.pow_le_pow_right hp.pos hi)
    q (s := s) (w := 0) (by simpa) (by simp) (by simp) (by simp) he

private abbrev GroupOf (A : Type) (m q : ℕ) := (A × ZMod m) × ZMod q

/-- The cyclic kernel of reduction modulo h in C_m is parameterized by
multiples of h with the parameter taken modulo n=m/h. -/
private lemma divide_cyclic {h : ℕ} (hm : 0 < m) (he : h*n = m)
    (hd : h ∣ m) : ∃ f : ZMod n →+ ZMod m, ∀ x : ZMod m,
      ZMod.castHom hd (ZMod h) x = 0 → f (↑(x.val / h)) = x := by
  have : NeZero m := ⟨hm.ne'⟩
  let g : ℤ →+ ZMod m := h • Int.castAddHom (ZMod m)
  have hg (k : ℕ) : g (↑k) = ↑(h*k) := by
    change h • ((↑k : ℤ) : ZMod m) = _
    rw [Int.cast_natCast, nsmul_eq_mul, Nat.cast_mul]
  let t : {f : ℤ →+ ZMod m // f n = 0} := ⟨g, by rw [hg, he, ZMod.natCast_self]⟩
  refine ⟨ZMod.lift n t, ?_⟩
  intro x hx
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hx
  rw [← Int.cast_natCast (R := ZMod n) (x.val / h), ZMod.lift_coe]
  change g ↑(x.val / h) = x
  rw [hg, Nat.mul_div_cancel' hx, ZMod.natCast_zmod_val]

/-- For a pure cyclic total divisible by h>c with vanishing q-coordinate,
count the full factor qh, by two successive compressions. -/
theorem pure_bound (hp : p.Prime) (hq : q.Prime) (ha : Factors p A c)
    (hd : c < p^i) (hi : i ≤ a)
    {s : Multiset ((A × ZMod (p^a)) × ZMod q)} (hf : Free s)
    (he : Deep (p^i) s.sum.1) (hz : s.sum.2 = 0) :
    s.card + q*p^i ≤ q*p^a+c := by
  let n := p^(a-i)
  have hn : 0 < n := pow_pos hp.pos _
  have hn' : p^i*n = p^a := by rw [mul_comm]; exact Nat.pow_sub_mul_pow p hi
  have dv := Nat.pow_dvd_pow p hi
  let ρ := ZMod.castHom dv (ZMod (p^i))
  let π := ((AddMonoidHom.id A).prodMap ρ.toAddMonoidHom).comp
    (AddMonoidHom.fst (A × ZMod (p^a)) (ZMod q))
  have h0 : π s.sum = 0 := by
    obtain ⟨z, he'⟩ := he
    change (s.sum.1.1, ρ s.sum.1.2) = 0
    rw [he', Prod.smul_fst, Prod.smul_snd, map_nsmul, (ha.data hp).2.2.2 i hd, zn]
    rfl
  have ker (w : Multiset (GroupOf A (p^a) q)) (hw : Free w)
      (hw0 : ∀ x ∈ w, π x = 0) (hy : π s.sum = 0 → w.sum = s.sum) :
      w.card < n*q-q+1 := by
    obtain ⟨f, hf'⟩ := divide_cyclic (pow_pos hp.pos a) hn' dv
    let l := fun x : GroupOf A (p^a) q => (x.2, (↑(x.1.2.val / p^i) : ZMod n))
    let g : ZMod q × ZMod n →+ GroupOf A (p^a) q :=
      AddMonoidHom.mk' (fun z => ((0, f z.2), z.1)) (by intro x y; simp)
    have hw' : Free (w.map l) := by
      intro t ht ht0
      obtain ⟨u, hu, rfl⟩ := map_le ht
      have hh : (u.map l).map g = u := by
        rw [Multiset.map_map]
        refine (Multiset.map_congr (s := u) rfl ?_).trans (Multiset.map_id' _)
        intro x hx
        have h := hw0 x (Multiset.mem_of_le hu hx)
        exact Prod.ext (Prod.ext (congrArg Prod.fst h).symm
          (hf' _ (congrArg Prod.snd h))) rfl
      have hu0 : u.sum = 0 := by rw [← hh, ← map_multiset_sum, ht0, map_zero]
      rw [hw _ hu hu0, Multiset.map_zero]
    have hs : (w.map l).sum.1 = 0 := by
      change AddMonoidHom.fst (ZMod q) (ZMod n) (w.map l).sum = _
      rw [map_multiset_sum, Multiset.map_map]
      change (w.map (AddMonoidHom.snd _ _)).sum = _
      rw [← map_multiset_sum, hy h0]
      exact hz
    have hk := kill_cyc hq 1
    rw [pow_one] at hk
    have ht := compressed (a := 1) (i := 1) (c := 0) (m := q) hq (pow_one q).symm
      (AddMonoidHom.fst (ZMod q) (ZMod n)) (y := (w.map l).sum)
      (fun hw hw0 _ => kernel_small hn hw hw0) hk hq.pos (by simp) n
      (s := w.map l) (w := 0) (by simpa) (by simp) (by simp) (by simp)
      (by change Deep _ (w.map l).sum.1; rw [hs]; exact deep0 _)
    rw [Multiset.card_map, pow_one] at ht
    omega
  have h := projection_bound hp ha hd π ker hf le_rfl (h0.symm ▸ deep0 _)
  rw [Nat.succ_mul, Nat.mul_sub_right_distrib, mul_comm n q, mul_assoc q,
    mul_comm n, hn'] at h
  have hle := Nat.mul_le_mul_right (p^i) (Nat.le_mul_of_pos_left q hn)
  rw [mul_comm n q, mul_assoc q, mul_comm n, hn'] at hle
  omega

section Pivot

private lemma cp (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (a : ℕ) :
    q.Coprime (p^a) := ((Nat.coprime_primes hq hp).mpr hne).pow_right a

private lemma mixed_pair (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    {x : ZMod (p^a)} {y : ZMod q} (hy : y ≠ 0)
    (hx : ¬ Deep (p^(i+1)) x ∨ i = a) :
    Makes (x, y) (q*p^a) (p^i) := by
  have : Fact q.Prime := ⟨hq⟩
  have h : ∃ j ≤ i, j ≤ a ∧ ∃ u : (ZMod (p^a))ˣ, x = p^j • (u : ZMod (p^a)) := by
    by_cases hz : x = 0
    · have he := hx.resolve_left (by rw [hz]; exact not_not.mpr (deep0 _))
      exact ⟨a, he.ge, le_rfl, 1, by rw [hz, zn]⟩
    have hn : ¬ Deep (p^(i+1)) x := by
      rcases hx with h | rfl
      · exact h
      rintro ⟨z, he⟩
      rw [pow_succ, mul_smul, zn] at he
      exact hz he
    obtain ⟨j, hj, hj', -, u, hu⟩ := decomp hp hn
    exact ⟨j, hj, hj'.le, u, hu⟩
  obtain ⟨j, hj, hj', u, hu⟩ := h
  let v := (ZMod.unitOfCoprime _ (cp hp hq hne j).symm)⁻¹ * Units.mk0 y hy
  have hv : y = p^j • (v : ZMod q) := by
    rw [nsmul_eq_mul]
    change y = (↑(ZMod.unitOfCoprime _ (cp hp hq hne j).symm) : ZMod q) * (v : ZMod q)
    rw [← Units.val_mul]
    simp [v]
  have hle : p^j ≤ q*p^a :=
    (Nat.pow_le_pow_right hp.pos hj').trans (Nat.le_mul_of_pos_left _ hq.pos)
  rw [show (x,y) = p^j • ((u : ZMod (p^a)), (v : ZMod q)) from Prod.ext hu hv]
  exact (makes_gen _ (pair_gen (cp hp hq hne a) u v) (pow_pos hp.pos j) hle).weaken
    (Nat.pow_le_pow_right hp.pos hj)

private lemma pure_pair_full (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    {x : ZMod (p^a)} (hx : ¬ Deep (p^(i+1)) x) :
    Makes (x, (0 : ZMod q)) (q*p^a) (q*p^i) := by
  obtain ⟨j, hj, hj', -, u, hu⟩ := decomp hp hx
  let v := (ZMod.unitOfCoprime _ (cp hp hq hne a))⁻¹ * u
  have hv : x = (p^j*q) • (v : ZMod (p^a)) := by
    rw [mul_smul, hu]
    congr 1
    rw [nsmul_eq_mul]
    change (u : ZMod (p^a)) =
      (↑(ZMod.unitOfCoprime _ (cp hp hq hne a)) : ZMod (p^a)) * (v : ZMod (p^a))
    rw [← Units.val_mul]
    simp [v]
  have hle : p^j*q ≤ q*p^a := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hj'.le)
  rw [show (x,(0 : ZMod q)) = (p^j*q) • ((v : ZMod (p^a)), ((1 : (ZMod q)ˣ) : ZMod q))
    from Prod.ext hv (by
      change (0 : ZMod q) = (p^j*q) • ((1 : (ZMod q)ˣ) : ZMod q)
      rw [mul_smul, zn, smul_zero])]
  apply (makes_gen _ (pair_gen (cp hp hq hne a) v 1)
    (Nat.mul_pos (pow_pos hp.pos j) hq.pos) hle).weaken
  rw [mul_comm q]
  exact Nat.mul_le_mul_right q (Nat.pow_le_pow_right hp.pos hj)

private lemma pure_pair (hp : p.Prime) (hq : q.Prime) (hlt : q < p)
    {x : ZMod (p^a)} (hx : ¬ Deep (p^i) x) :
    Makes (x, (0 : ZMod q)) (q*p^a) (p^i) := by
  cases i with
  | zero => exact (hx ⟨x, by simp⟩).elim
  | succ i =>
    apply (pure_pair_full hp hq hlt.ne hx).weaken
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hlt.le

private lemma small_pivot (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (hg : Grow p A c) {x : GroupOf A (p^a) q} (hx : ¬Deep (p^(i+1)) x.1.1) :
    Makes x (q*p^a+c) (p^i) := by
  have hl := long_gen _ (pair_gen (cp hp hq hne a) 1 1)
  have hn : x.1.1 ≠ 0 := fun he => hx (he.symm ▸ deep0 _)
  have h := (extend hn (hg i x.1.1 hx) hl (x.1.2, x.2)).move (AddEquiv.prodAssoc.symm)
  have := Nat.mul_pos hq.pos (pow_pos hp.pos a)
  rw [show c + 1 + (q*p^a - 1) = q*p^a+c by omega] at h
  exact h

private lemma big_pivot (hl : Long A c) {x : GroupOf A m q}
    (hn : (x.1.2, x.2) ≠ 0) (h : Makes (x.1.2, x.2) (q*m) r) :
    Makes x (q*m+c) r := by
  exact ((extend hn h hl x.1.1).move AddEquiv.prodComm).move AddEquiv.prodAssoc.symm

/-- Exact singleton constant for a deep nonzero cyclic total.
Here p^i divides its long coordinate exactly, and exceeds c. -/
theorem pure_value (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    [Finite A] (ha : Factors p A c) (hd : c < p^i) (hi : i ≤ a)
    (x : (A × ZMod (p^a)) × ZMod q)
    (he : Deep (p^i) x.1) (hn : ¬ Deep (p^(i+1)) x.1.2) (hz : x.2 = 0) :
    d {x} + q*p^i = q*p^a + c := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  apply le_antisymm
  · have hm : d {x} ∈ lengths {x} := Nat.sSup_mem ⟨0, Or.inl rfl⟩ (lengths_bounded _)
    rcases hm with hm | ⟨s, hs, hsx, hlen⟩
    · have := Nat.mul_le_mul_left q (Nat.pow_le_pow_right hp.pos hi)
      omega
    change s.sum = x at hsx
    subst x
    rw [← hlen]
    exact pure_bound hp hq ha hd hi hs he hz
  have hx : (x.1.2, x.2) ≠ 0 := by
    intro h
    have hh : x.1.2 = 0 := congrArg Prod.fst h
    exact hn (hh.symm ▸ deep0 _)
  obtain ⟨s, hs, hsx, hlen⟩ :=
    big_pivot (x := x) (r := q*p^i) (ha.data hp).2.2.1 hx
      (by rw [hz]; exact pure_pair_full hp hq hne hn)
  have hl : s.card ≤ d {x} := le_csSup (lengths_bounded _) (Or.inr ⟨s, hs, hsx, rfl⟩)
  omega

/-- Send the standard cyclic direction to any specified primitive vector
on the long coordinate, with arbitrary accompanying small coordinates. -/
private def shear (hex : ∀ x : A, m • x = 0) (x : A) (u : (ZMod m)ˣ) :
    A × ZMod m ≃+ A × ZMod m :=
  letI : Module (ZMod m) A := AddCommGroup.zmodModule hex
  { toFun := fun z => (z.1 + z.2 • x, z.2 * u)
    invFun := fun z => (z.1 - (z.2 * ↑u⁻¹) • x, z.2 * ↑u⁻¹)
    left_inv := by intro z; simp [mul_assoc]
    right_inv := by intro z; simp [mul_assoc]
    map_add' := by intro z w; ext <;> simp [add_smul, add_mul, add_add_add_comm] }

private lemma orbit (hp : p.Prime) (hex : ∀ x : A, p^a • x = 0)
    {x : A × ZMod (p^a)} (hx : Deep (p^i) x)
    (hn : ¬Deep (p^(i+1)) x.2) :
    ∃ e : A × ZMod (p^a) ≃+ A × ZMod (p^a), e (p^i • (0, 1)) = x := by
  obtain ⟨v, hv⟩ := hx
  obtain ⟨u, hu⟩ := primitive hp (x := x.2) ⟨v.2, congrArg Prod.snd hv⟩ hn
  refine ⟨shear hex v.1 u, ?_⟩
  rw [map_nsmul]
  have h : shear hex v.1 u (0, 1) = (v.1, (u : ZMod (p^a))) := by simp [shear]
  rw [h]
  have he : p^i • v.1 = x.1 := congrArg Prod.fst hv.symm
  exact Prod.ext he hu.symm

private lemma shallower {x : A} (h : Deep (p^i) x) (hj : j ≤ i) : Deep (p^j) x := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨t, ht⟩ := Nat.pow_dvd_pow p hj
  exact ⟨t • y, by rw [ht, mul_smul]⟩

private lemma layer (hex : ∀ x : A, p^(a+1) • x = 0)
    (hr : ∃ z : A, p^j • z ≠ 0) :
    ∃ z : A, ¬ Deep (p^(j+1)) (p^j • z) := by
  by_contra! h
  have step (n : ℕ) (x : A) : Deep (p^(j+n)) (p^j • x) := by
    induction n generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := h x
      obtain ⟨z, hz⟩ := ih y
      refine ⟨z, ?_⟩
      calc
        _ = p • (p^j • y) := by rw [hy, pow_succ', mul_smul]
        _ = p • (p^(j+n) • z) := by rw [hz]
        _ = p^(j+n+1) • z := by rw [pow_succ', mul_smul]
        _ = _ := by rw [Nat.add_assoc]
  obtain ⟨w, hw⟩ := hr
  obtain ⟨t, ht⟩ := shallower (step (a+1) w) (show a+1 ≤ j+(a+1) by omega)
  exact hw (by rw [ht, hex])

/-- When A has a sufficiently long cyclic factor, move a shallow
long-coordinate total into a small-coordinate pivot by a shear. -/
private lemma via_shear (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (hg : Grow p A c) (hex : ∀ x : A, p^(a+1) • x = 0)
    (hr : c < p * AddMonoid.exponent A) (hi : p^i ≤ c)
    {x : GroupOf A (p^(a+1)) q} (h1 : Deep (p^(i+1)) x.1.1)
    (h2 : ¬Deep (p^i) x.1.2) : Makes x (q*p^(a+1)+c) (p^i) := by
  cases i with
  | zero => exact (h2 ⟨x.1.2, by simp⟩).elim
  | succ i =>
    obtain ⟨j, hj, -, hn, u, hu⟩ := decomp hp h2
    have hj' : p^j < AddMonoid.exponent A := by
      apply Nat.lt_of_mul_lt_mul_left (a := p)
      rw [← pow_succ']
      exact (Nat.pow_le_pow_right hp.pos (Nat.succ_le_succ hj)).trans_lt (hi.trans_lt hr)
    obtain ⟨z, hz⟩ := layer hex (AddMonoid.exponent_min _ (pow_pos hp.pos j) hj')
    have hx : Deep (p^j) x.1 :=
      deep_prod (shallower h1 (by omega)) ⟨_, hu⟩
    obtain ⟨g, hgx⟩ := orbit hp hex hx hn
    let y : GroupOf A (p^(a+1)) q := ((p^j • z, x.1.2), x.2)
    have hy : Deep (p^j) y.1 := deep_prod ⟨z, rfl⟩ ⟨_, hu⟩
    obtain ⟨f, hfy⟩ := orbit hp hex hy hn
    let e := (f.symm.trans g).prodCongr (AddEquiv.refl (ZMod q))
    have he : e y = x := by
      refine Prod.ext ?_ rfl
      change g (f.symm y.1) = x.1
      rw [← hfy, f.symm_apply_apply, hgx]
    have h := (small_pivot hp hq hne hg (x := y) hz).move e
    rw [he] at h
    exact h.weaken (Nat.pow_le_pow_right hp.pos (by omega))

end Pivot

section Transfer

/-- Preserve non-membership in any *one* subgroup of the p-part
and, simultaneously, nonvanishing on C_q. -/
private def Supports (y : B × ZMod q) (S : Set (B × ZMod q)) : Prop :=
  ∀ U : AddSubgroup B, ∃ x ∈ S, (x.1 ∈ U → y.1 ∈ U) ∧ (x.2 = 0 → y.2 = 0)

private def test (f : A →+ B) (n : ℕ) : AddSubgroup A where
  carrier := {x | Deep n (f x)}
  zero_mem' := by change Deep n (f 0); rw [map_zero]; exact deep0 _
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a+b, by rw [map_add, ha, hb, smul_add]⟩
  neg_mem' := by
    rintro x ⟨a, ha⟩
    exact ⟨-a, by rw [map_neg, ha, smul_neg]⟩

private lemma down {x : A} (h : Deep (p^(i+1)) x) : Deep (p^i) x := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨p • y, by rw [pow_succ, mul_smul]⟩

private lemma transfer (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (hr : q < p ∨ c < p * AddMonoid.exponent A)
    (ha : Factors p A c) (hd : c < p^(a+1))
    {s : Multiset (GroupOf A (p^(a+1)) q)}
    {S : Set (GroupOf A (p^(a+1)) q)} (hf : Free s) (hn : s ≠ 0)
    (hS : Supports s.sum S) :
    ∃ t : Multiset (GroupOf A (p^(a+1)) q), Free t ∧ t.sum ∈ S ∧ s.card ≤ t.card := by
  obtain ⟨-, hg, hl, he⟩ := ha.data hp
  obtain ⟨i, hi, hdeep, hmax⟩ := height p (a+1) s.sum.1
  have hex := he (a+1) hd
  have hex' (x : A × ZMod (p^(a+1))) : p^(a+1) • x = 0 := Prod.ext (hex x.1) (zn _ x.2)
  have upper := projection_bound hp ha hd (AddMonoidHom.fst _ _)
    (q := q) (s := s) (fun _ hw hw' _ => kernel_small hq.pos hw hw') hf hi hdeep
  have done {x : GroupOf A (p^(a+1)) q} (hx : x ∈ S) (h : Makes x (q*p^(a+1)+c) (p^i)) :
      ∃ t : Multiset (GroupOf A (p^(a+1)) q), Free t ∧ t.sum ∈ S ∧ s.card ≤ t.card := by
    obtain ⟨t, ht, rfl, hlen⟩ := h
    exact ⟨t, ht, hx, by omega⟩
  rcases hmax with hmax | hmax
  · obtain ⟨x, hx, -, hq'⟩ := hS ⊤
    have hxq : x.2 ≠ 0 := by
      intro hx0
      obtain ⟨z, hz⟩ := hdeep
      rw [hmax, hex'] at hz
      exact hn (hf s le_rfl (Prod.ext hz (hq' hx0)))
    exact done hx (big_pivot hl (fun e => hxq (congrArg Prod.snd e))
      (mixed_pair hp hq hne hxq (.inr hmax)))
  by_cases hy : Deep (p^(i+1)) s.sum.1.1
  · have hy' : ¬Deep (p^(i+1)) s.sum.1.2 := fun h => hmax (deep_prod hy h)
    obtain ⟨x, hx, hc, hq'⟩ := hS (test (AddMonoidHom.snd _ _) (p^(i+1)))
    have hx' : ¬Deep (p^(i+1)) x.1.2 := fun h => hy' (hc h)
    have hx0 : (x.1.2, x.2) ≠ 0 := by
      intro he'
      have h : x.1.2 = 0 := congrArg Prod.fst he'
      exact hx' (h.symm ▸ deep0 _)
    by_cases hxq : x.2 = 0
    · by_cases h1 : Deep (p^(i+1)) x.1.1
      · by_cases h2 : Deep (p^i) x.1.2
        · obtain ⟨f, hfy⟩ := orbit hp hex hdeep hy'
          obtain ⟨g, hgx⟩ := orbit hp hex (x := x.1) (deep_prod (down h1) h2) hx'
          let e := (f.symm.trans g).prodCongr (AddEquiv.refl (ZMod q))
          have hxy : e s.sum = x := by
            refine Prod.ext ?_ ((hq' hxq).trans hxq.symm)
            change g (f.symm s.sum.1) = x.1
            rw [← hfy, f.symm_apply_apply, hgx]
          exact ⟨_, hf.equiv e, by rw [← map_multiset_sum, hxy]; exact hx, by simp⟩
        rcases hr with hlt | hr
        · exact done hx (big_pivot hl hx0 (by rw [hxq]; exact pure_pair hp hq hlt h2))
        by_cases hc : p^i ≤ c
        · exact done hx (via_shear hp hq hne hg hex hr hc h1 h2)
        have hbound := pure_bound hp hq ha (lt_of_not_ge hc) hi hf hdeep (hq' hxq)
        have hb := big_pivot (x := x) hl hx0 (r := q*p^i) (by
          rw [hxq]
          exact pure_pair_full hp hq hne hx')
        obtain ⟨t, ht, he', hlen⟩ := hb
        exact ⟨t, ht, he'.symm ▸ hx, by omega⟩
      exact done hx (small_pivot hp hq hne hg h1)
    exact done hx (big_pivot hl hx0 (mixed_pair hp hq hne hxq (.inl hx')))
  obtain ⟨x, hx, hc, -⟩ := hS (test (AddMonoidHom.fst _ _) (p^(i+1)))
  exact done hx (small_pivot hp hq hne hg (fun h => hy (hc h)))

private lemma supports_fiber (hcop : q.Coprime m)
    (hex : ∀ x : B, m • x = 0)
    (H : AddSubgroup (B × ZMod q)) (α : (B × ZMod q) ⧸ H) {y : B × ZMod q}
    (hy : QuotientAddGroup.mk' H y ∈ AddSubgroup.zmultiples α) :
    Supports y (fiber H α) := by
  let π := QuotientAddGroup.mk' H
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective H α
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  let z := y - k • a
  have hz : π z = 0 := by
    change π (y - k • a) = 0
    rw [map_sub, map_zsmul, ha, hk, sub_self]
  intro U
  have hf : ∃ x ∈ fiber H α, x.1 ∈ U → y.1 ∈ U := by
    by_cases hx : a.1 ∈ U
    · refine ⟨a+z, ?_, ?_⟩
      · change π (a+z) = α
        rw [map_add, hz, add_zero]; exact ha
      intro h
      rw [Prod.fst_add] at h
      have hh := (U.add_mem_cancel_left hx).mp h
      change y.1 - k • a.1 ∈ U at hh
      simpa using U.add_mem hh (U.zsmul_mem hx k)
    exact ⟨a, ha, fun h => (hx h).elim⟩
  obtain ⟨x, hx, hx'⟩ := hf
  by_cases hxq : x.2 = 0
  · let t := y - k • x
    have ht : π t = 0 := by
      change π x = α at hx
      dsimp [t]
      rw [map_sub, map_zsmul, hx]
      change _ - k • α = _
      rw [hk, sub_self]
    refine ⟨x + m • t, ?_, ?_, ?_⟩
    · change π (x + m • t) = α
      rw [map_add, map_nsmul, ht, smul_zero, add_zero]; exact hx
    · simpa [hex] using hx'
    intro hh
    have he : m • y.2 = 0 := by simpa [t, hxq] using hh
    rw [nsmul_eq_mul] at he
    have hc : IsUnit (m : ZMod q) := ⟨ZMod.unitOfCoprime _ hcop.symm, rfl⟩
    exact hc.mul_left_cancel (he.trans (mul_zero _).symm)
  exact ⟨x, hx, hx', fun h => (hxq h).elim⟩

private lemma mem_coprime {U : AddSubgroup B} {x : B}
    (hc : n.Coprime m) (h : n • x ∈ U) (k : m • x ∈ U) : x ∈ U := by
  have he := Nat.gcd_eq_gcd_ab n m
  rw [hc.gcd_eq_one, Nat.cast_one, mul_comm (n : ℤ), mul_comm (m : ℤ)] at he
  have hh := congrArg (fun z : ℤ => z • x) he
  simp only [one_smul, add_smul, mul_smul, natCast_zsmul] at hh
  rw [hh]
  exact U.add_mem (U.zsmul_mem h _) (U.zsmul_mem k _)

private lemma supports_delete (hcop : q.Coprime m) (hodd : Nat.Coprime 2 m ∨ Nat.Coprime 2 q)
    (hex : ∀ x : B, m • x = 0)
    {H₁ H₂ : AddSubgroup (B × ZMod q)} (hi : ThreeClasses H₁ H₂)
    {y g : B × ZMod q} (hy : y ∈ coset H₂ g) :
    Supports y (coset H₂ g \ coset H₁ g) := by
  intro U
  by_cases h : y ∈ coset H₁ g
  swap
  · exact ⟨y, ⟨hy,h⟩, id, id⟩
  have move (t : B × ZMod q) (ht : t ∈ H₂) (ht' : t ∉ H₁) :
      y+t ∈ coset H₂ g \ coset H₁ g := by
    change y+t-g ∈ H₂ ∧ y+t-g ∉ H₁
    rw [add_sub_right_comm]
    exact ⟨H₂.add_mem hy ht, fun hx => ht' ((H₁.add_mem_cancel_left h).mp hx)⟩
  rcases hodd with ho | ho
  swap
  · by_cases ht : ∃ t ∈ H₂, m • t ∉ H₁
    · obtain ⟨t, h2, h1⟩ := ht
      by_cases hx : (y+m • t).2 = 0
      · refine ⟨_, move (-(m • t)) (H₂.neg_mem (H₂.nsmul_mem h2 _))
          (fun hh => h1 (H₁.neg_mem_iff.mp hh)), by simp [hex], ?_⟩
        intro hx'
        have hh := congrArg₂ (· + ·) hx hx'
        rw [Prod.snd_add, Prod.snd_add, Prod.snd_neg, add_add_add_comm,
          add_neg_cancel, add_zero, add_zero] at hh
        have h0 := mem_coprime (U := (⊥ : AddSubgroup (ZMod q))) (x := y.2)
          ho (by rw [two_smul, hh]; exact AddSubgroup.zero_mem _)
          (by rw [zn]; exact AddSubgroup.zero_mem _)
        exact h0
      exact ⟨_, move _ (H₂.nsmul_mem h2 _) h1, by simp [hex], fun h => (hx h).elim⟩
    have out (u : B × ZMod q) (hu : u ∈ H₂) (hn : u ∉ H₁) : q • u ∉ H₁ :=
      fun hu' => hn (mem_coprime hcop hu' (by_contra fun h => ht ⟨u, hu, h⟩))
    obtain ⟨u,v,hu,hv,hu',hv',huv⟩ := hi
    by_cases hz : (y + q • u).1 ∈ U
    · by_cases hz' : (y + q • v).1 ∈ U
      · refine ⟨_, move _ (H₂.nsmul_mem (H₂.sub_mem hu hv) _)
          (out _ (H₂.sub_mem hu hv) huv), ?_, by simp⟩
        intro hw
        have hh := U.sub_mem hz hz'
        rw [Prod.fst_add, Prod.fst_add, add_sub_add_left_eq_sub] at hh
        rw [Prod.fst_add, smul_sub, Prod.fst_sub] at hw
        exact (U.add_mem_cancel_right hh).mp hw
      exact ⟨_, move _ (H₂.nsmul_mem hv _) (out v hv hv'), fun h => (hz' h).elim, by simp⟩
    exact ⟨_, move _ (H₂.nsmul_mem hu _) (out u hu hu'), fun h => (hz h).elim, by simp⟩
  by_cases ht : ∃ t ∈ H₂, q • t ∉ H₁
  · obtain ⟨t, h2, h1⟩ := ht
    have hz : (q • t).2 = 0 := zn _ _
    by_cases hx : (y+q • t).1 ∈ U
    · refine ⟨_, move (-(q • t)) (H₂.neg_mem (H₂.nsmul_mem h2 _))
        (fun hh => h1 (H₁.neg_mem_iff.mp hh)), ?_, by simp [hz]⟩
      intro hx'
      refine mem_coprime ho ?_ (by rw [hex]; exact U.zero_mem)
      have hh := U.add_mem hx hx'
      rw [Prod.fst_add, Prod.fst_add, Prod.fst_neg, add_add_add_comm,
        add_neg_cancel, add_zero] at hh
      rw [two_smul]
      exact hh
    exact ⟨_, move _ (H₂.nsmul_mem h2 _) h1, fun h => (hx h).elim, by simp [hz]⟩
  have out (u : B × ZMod q) (hu : u ∈ H₂) (hn : u ∉ H₁) : m • u ∉ H₁ :=
    fun hu' => hn (mem_coprime hcop (by_contra fun h => ht ⟨u, hu, h⟩) hu')
  obtain ⟨u,v,hu,hv,hu',hv',huv⟩ := hi
  by_cases hz : (y + m • u).2 = 0
  · refine ⟨_, move _ (H₂.nsmul_mem hv _) (out v hv hv'), by simp [hex], ?_⟩
    intro hz'
    have he : (m • u).2 = (m • v).2 := add_left_cancel (hz.trans hz'.symm)
    have he' : m • u = m • v := Prod.ext (by simp [hex]) he
    exact (out (u-v) (H₂.sub_mem hu hv) huv
      (by rw [smul_sub, he', sub_self]; exact H₁.zero_mem)).elim
  exact ⟨_, move _ (H₂.nsmul_mem hu _) (out u hu hu'), by simp [hex], fun h => (hz h).elim⟩

private lemma compare_sets (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (hr : q < p ∨ c < p * AddMonoid.exponent A)
    [Finite A] (ha : Factors p A c) (hd : c < p^(a+1))
    {S T : Set (GroupOf A (p^(a+1)) q)}
    (h : ∀ y ∈ T, Supports y S) : d T ≤ d S := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hm : d T ∈ lengths T := Nat.sSup_mem ⟨0, Or.inl rfl⟩ (lengths_bounded _)
  rcases hm with he | ⟨s, hs, hb, he⟩
  · rw [he]; exact Nat.zero_le _
  rw [← he]
  by_cases hs0 : s = 0
  · simp [hs0]
  obtain ⟨t, ht, ht', hc⟩ := transfer hp hq hne hr ha hd hs hs0 (h _ hb)
  exact hc.trans (le_csSup (lengths_bounded _) (Or.inr ⟨t, ht, ht', rfl⟩))

end Transfer

private lemma first_exponent (hp : p.Prime) (ha : Factors p A c)
    (hd : c < p^(a+1)) (x : A × ZMod (p^(a+1))) : p^(a+1) • x = 0 := by
  exact Prod.ext ((ha.data hp).2.2.2 (a+1) hd x.1) (zn _ _)

/-- Conjecture 2.16 for a large p-power cyclic summand and a second prime q. -/
theorem monotonicity (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (hr : q < p ∨ c < p * AddMonoid.exponent A)
    [Finite A] (ha : Factors p A c) (hd : c < p^(a+1))
    (H : AddSubgroup ((A × ZMod (p^(a+1))) × ZMod q))
    (α β : ((A × ZMod (p^(a+1))) × ZMod q) ⧸ H)
    (hβα : β ∈ AddSubgroup.zmultiples α) :
    d (fiber H β) ≤ d (fiber H α) := by
  apply compare_sets hp hq hne hr ha hd
  intro y hy
  apply supports_fiber (cp hp hq hne _) (first_exponent hp ha hd)
  change QuotientAddGroup.mk' H y = β at hy
  rwa [hy]

/-- Index-at-least-three repair of Conjecture 2.17 in the same family. -/
theorem deletion (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (hr : q < p ∨ c < p * AddMonoid.exponent A)
    [Finite A] (ha : Factors p A c) (hd : c < p^(a+1))
    {H₁ H₂ : AddSubgroup ((A × ZMod (p^(a+1))) × ZMod q)}
    (_h : H₁ < H₂) (hi : ThreeClasses H₁ H₂) (g : (A × ZMod (p^(a+1))) × ZMod q) :
    d (coset H₂ g) = d (coset H₂ g \ coset H₁ g) := by
  have ho : Nat.Coprime 2 (p^(a+1)) ∨ Nat.Coprime 2 q := by
    by_cases h : 2 = p
    · exact .inr ((Nat.coprime_primes Nat.prime_two hq).mpr (h.symm ▸ hne.symm))
    exact .inl (cp hp Nat.prime_two h (a+1))
  apply le_antisymm
  · exact compare_sets hp hq hne hr ha hd (fun _ hy =>
      supports_delete (cp hp hq hne _) ho (first_exponent hp ha hd) hi hy)
  exact compare_sets hp hq hne hr ha hd (fun y hy _ => ⟨y, hy.1, id, id⟩)

end DavenportBeyondPQ
