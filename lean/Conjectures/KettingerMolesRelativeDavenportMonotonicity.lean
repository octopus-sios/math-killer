import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Relative Davenport monotonicity at exponent pq

Kettinger–Moles (arXiv:2605.17595v2), Conjecture 2.16 for all finite
abelian groups killed by the product of two distinct primes.

Sequences are multisets: the sum and the no-zero-subsequence condition
ignore order, but keep all multiplicities. Prove a witness transfer, so
we do not need to know the ordinary Davenport constant of the group.
-/

namespace KettingerMolesRelativeDavenportMonotonicity

variable {G L : Type*} [AddCommGroup G] [AddCommGroup L]

/-- Every nonempty subsequence has nonzero sum. -/
def Free (s : Multiset G) : Prop :=
  ∀ t ≤ s, t.sum = 0 → t = 0

/-- Attained lengths, with zero explicitly included for the default value. -/
def lengths (S : Set G) : Set ℕ :=
  {n | n = 0 ∨ ∃ s : Multiset G, Free s ∧ s.sum ∈ S ∧ s.card = n}

/-- Small S-relative Davenport constant (Definition 2.4). -/
noncomputable def d (S : Set G) : ℕ := sSup (lengths S)

/-- View a quotient element as a subset of the original group. -/
def fiber (H : AddSubgroup G) (a : G ⧸ H) : Set G :=
  {x | QuotientAddGroup.mk' H x = a}

namespace Free

variable {s : Multiset G}

lemma sub (h : Free s) {t : Multiset G} (ht : t ≤ s) : Free t :=
  fun _ hu => h _ (hu.trans ht)

lemma cons_iff {a : G} :
    Free (a ::ₘ s) ↔ Free s ∧ ∀ t ≤ s, a + t.sum ≠ 0 := by
  constructor
  · intro h
    refine ⟨h.sub (Multiset.le_cons_self s a), ?_⟩
    intro t ht he
    exact Multiset.cons_ne_zero (h _ ((Multiset.cons_le_cons_iff a).2 ht)
      (by rw [Multiset.sum_cons, he]))
  · rintro ⟨h, ha⟩ t ht he
    by_cases hm : a ∈ t
    · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hm
      exact (ha u ((Multiset.cons_le_cons_iff a).1 ht)
        ((Multiset.sum_cons a u).symm.trans he)).elim
    · exact h t ((Multiset.le_cons_of_notMem hm).1 ht) he

/-- At least card + 1 distinct subsums, including the empty sum. -/
lemma subsums (h : Free s) :
    ∃ B : Finset G, B.card = s.card + 1 ∧ ∀ b ∈ B, ∃ t ≤ s, t.sum = b := by
  classical
  induction s using Multiset.induction_on with
  | empty => exact ⟨{0}, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨hs, ha⟩ := cons_iff.mp h
    obtain ⟨B, hc, hB⟩ := ih hs
    have hz : (0 : G) ∉ B.image (a + ·) := by
      intro hm
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hm
      obtain ⟨t, ht, rfl⟩ := hB b hb
      exact ha t ht he
    refine ⟨insert 0 (B.image (a + ·)), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hz, Finset.card_image_of_injective _
        (add_right_injective a), hc, Multiset.card_cons]
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hm
    · exact ⟨0, Multiset.zero_le _, Multiset.sum_zero⟩
    obtain ⟨c, hcm, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨t, ht, rfl⟩ := hB c hcm
    exact ⟨a ::ₘ t, (Multiset.cons_le_cons_iff a).2 ht, Multiset.sum_cons a t⟩

lemma equiv (h : Free s) (e : G ≃+ L) : Free (s.map e) := by
  intro t ht he
  have hle : t.map e.symm ≤ s := by
    simpa [Multiset.map_map, Function.comp_def] using
      (Multiset.map_le_map (f := e.symm) ht)
  exact Multiset.map_eq_zero.mp (h _ hle (by rw [← map_multiset_sum, he, map_zero]))

/-- Exchange a chosen term with the negative of the total. -/
lemma exchange {a : G} (h : Free (a ::ₘ s)) :
    Free (-(a + s.sum) ::ₘ s) := by
  obtain ⟨hs, ha⟩ := cons_iff.mp h
  refine cons_iff.mpr ⟨hs, ?_⟩
  intro t ht he
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp ht
  apply ha u (Multiset.le_add_left u t)
  rw [Multiset.sum_add, add_left_comm, neg_add, add_comm, add_neg_cancel_left] at he
  exact neg_eq_zero.mp he

end Free

lemma lengths_bounded [Finite G] (S : Set G) : BddAbove (lengths S) := by
  refine ⟨Nat.card G, ?_⟩
  rintro n (rfl | ⟨s, hs, -, rfl⟩)
  · exact Nat.zero_le _
  obtain ⟨B, hc, -⟩ := hs.subsums
  exact (Nat.le_succ s.card).trans (by rw [← Nat.add_one, ← hc]; exact B.card_le_natCard)

section Product

variable {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]

def Mixed (a : P × Q) : Prop := a.1 ≠ 0 ∧ a.2 ≠ 0

private lemma sum_fst_zero {s : Multiset (P × Q)} (h : ∀ a ∈ s, a.1 = 0) :
    s.sum.1 = 0 := by
  change AddMonoidHom.fst P Q s.sum = 0
  rw [map_multiset_sum]
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
  exact h a ha

private lemma sum_snd_zero {s : Multiset (P × Q)} (h : ∀ a ∈ s, a.2 = 0) :
    s.sum.2 = 0 := by
  change AddMonoidHom.snd P Q s.sum = 0
  rw [map_multiset_sum]
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
  exact h a ha

/-- Every nonempty zero-sum-free sequence in a product of two nontrivial
groups gives a sequence at least as long with both components of its sum
nonzero. No hypothesis about the exponent is needed here. -/
theorem mixed_total (x : P × Q) (hx : Mixed x) {s : Multiset (P × Q)}
    (hs : Free s) (hs0 : s ≠ 0) :
    ∃ t : Multiset (P × Q), Free t ∧ Mixed t.sum ∧ s.card ≤ t.card := by
  classical
  by_cases hm : ∃ a ∈ s, Mixed a
  · obtain ⟨a, ha, h1, h2⟩ := hm
    obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem ha
    refine ⟨_, hs.exchange, ?_, by simp⟩
    rw [Multiset.sum_cons, neg_add, add_assoc, neg_add_cancel, add_zero]
    exact ⟨neg_ne_zero.mpr h1, neg_ne_zero.mpr h2⟩
  let u := s.filter (fun a => a.1 = 0)
  let v := s.filter (fun a => ¬a.1 = 0)
  have he : u + v = s := Multiset.filter_add_not _ _
  have hu : ∀ a ∈ u, a.1 = 0 := fun _ ha => (Multiset.mem_filter.mp ha).2
  have hv : ∀ a ∈ v, a.2 = 0 := by
    intro a ha
    obtain ⟨has, h1⟩ := Multiset.mem_filter.mp ha
    by_contra h2
    exact hm ⟨a, has, h1, h2⟩
  by_cases hu0 : u = 0
  · rw [hu0, zero_add] at he
    rw [he] at hv
    have h2 := sum_snd_zero hv
    have h1 : s.sum.1 ≠ 0 := fun hz => hs0 (hs s le_rfl (Prod.ext hz h2))
    refine ⟨(0, x.2) ::ₘ s, Free.cons_iff.mpr ⟨hs, ?_⟩, ?_, by simp⟩
    · intro t ht hz
      have ht2 := sum_snd_zero (s := t) fun a ha => hv a (Multiset.mem_of_le ht ha)
      exact hx.2 (by simpa [ht2] using congrArg Prod.snd hz)
    · simpa [Mixed, h2] using And.intro h1 hx.2
  have h1 := sum_fst_zero hu
  have h2 : u.sum.2 ≠ 0 :=
    fun hz => hu0 (hs u (Multiset.filter_le _ _) (Prod.ext h1 hz))
  by_cases hv0 : v = 0
  · rw [hv0, add_zero] at he
    rw [he] at hu h1 h2
    refine ⟨(x.1, 0) ::ₘ s, Free.cons_iff.mpr ⟨hs, ?_⟩, ?_, by simp⟩
    · intro t ht hz
      have ht1 := sum_fst_zero (s := t) fun a ha => hu a (Multiset.mem_of_le ht ha)
      exact hx.1 (by simpa [ht1] using congrArg Prod.fst hz)
    · simpa [Mixed, h1] using And.intro hx.1 h2
  have h3 := sum_snd_zero hv
  have h4 : v.sum.1 ≠ 0 :=
    fun hz => hv0 (hs v (Multiset.filter_le _ _) (Prod.ext hz h3))
  refine ⟨s, hs, ?_, le_rfl⟩
  rw [← he, Multiset.sum_add]
  simpa [Mixed, h1, h3] using And.intro h4 h2

/-- Nonzero elements of a group killed by a prime form one orbit.
Extend the linear isomorphism between their lines. -/
private lemma move_linear (K : Type*) [Field K] [Module K P]
    {u v : P} (hu0 : u ≠ 0) (hv0 : v ≠ 0) : ∃ f : P ≃+ P, f u = v := by
  let e := LinearEquiv.toSpanNonzeroSingleton K P u hu0
  let f := LinearEquiv.toSpanNonzeroSingleton K P v hv0
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (e.symm.trans f)
  refine ⟨g.toAddEquiv, ?_⟩
  have he := (hg (e 1)).symm
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at he
  simpa [e, f, LinearEquiv.toSpanNonzeroSingleton_apply] using he

private lemma move {p : ℕ} (hp : Nat.Prime p) (hP : ∀ a : P, p • a = 0)
    {u v : P} (hu : u = 0 ↔ v = 0) : ∃ f : P ≃+ P, f u = v := by
  by_cases hu0 : u = 0
  · exact ⟨AddEquiv.refl _, hu0.trans (hu.mp hu0).symm⟩
  let hp' : Fact p.Prime := ⟨hp⟩
  let modP : Module (ZMod p) P := AddCommGroup.zmodModule hP
  exact move_linear (ZMod p) hu0 (mt hu.mpr hu0)

variable {p q : ℕ}

private lemma transport (hp : p.Prime) (hq : q.Prime)
    (hP : ∀ a : P, p • a = 0) (hQ : ∀ b : Q, q • b = 0)
    {s : Multiset (P × Q)} (hs : Free s) {x : P × Q}
    (h1 : s.sum.1 = 0 ↔ x.1 = 0) (h2 : s.sum.2 = 0 ↔ x.2 = 0) :
    ∃ t : Multiset (P × Q), Free t ∧ t.sum = x ∧ t.card = s.card := by
  obtain ⟨e, he⟩ := move hp hP h1
  obtain ⟨f, hf⟩ := move hq hQ h2
  refine ⟨_, hs.equiv (e.prodCongr f), ?_, Multiset.card_map _ _⟩
  rw [← map_multiset_sum]
  exact Prod.ext he hf

/-- It suffices that the target total has support containing the old support. -/
theorem transfer (hp : p.Prime) (hq : q.Prime)
    (hP : ∀ a : P, p • a = 0) (hQ : ∀ b : Q, q • b = 0)
    {s : Multiset (P × Q)} (hs : Free s) (hs0 : s ≠ 0) {x : P × Q}
    (h1 : x.1 = 0 → s.sum.1 = 0) (h2 : x.2 = 0 → s.sum.2 = 0) :
    ∃ t : Multiset (P × Q), Free t ∧ t.sum = x ∧ s.card ≤ t.card := by
  by_cases hx : Mixed x
  · obtain ⟨u, hu, hm, hc⟩ := mixed_total x hx hs hs0
    obtain ⟨t, ht, he, ht'⟩ := transport hp hq hP hQ hu
      (iff_of_false hm.1 hx.1) (iff_of_false hm.2 hx.2)
    exact ⟨t, ht, he, ht' ▸ hc⟩
  have hn : s.sum ≠ 0 := fun h => hs0 (hs s le_rfl h)
  have he1 : s.sum.1 = 0 → x.1 = 0 := by
    intro hz
    by_contra hx1
    exact hx ⟨hx1, fun hx2 => hn (Prod.ext hz (h2 hx2))⟩
  have he2 : s.sum.2 = 0 → x.2 = 0 := by
    intro hz
    by_contra hx2
    exact hx ⟨fun hx1 => hn (Prod.ext (h1 hx1) hz), hx2⟩
  obtain ⟨t, ht, he, hc⟩ := transport hp hq hP hQ hs ⟨he1, h1⟩ ⟨he2, h2⟩
  exact ⟨t, ht, he, hc.ge⟩

private lemma bezout (hc : p.Coprime q) (x : G) :
    p.gcdA q • (p • x) + p.gcdB q • (q • x) = x := by
  have h := Nat.gcd_eq_gcd_ab p q
  rw [hc.gcd_eq_one, Nat.cast_one, mul_comm (p : ℤ), mul_comm (q : ℤ)] at h
  have h' := congrArg (fun z : ℤ => z • x) h.symm
  simpa only [add_smul, mul_smul, natCast_zsmul, one_smul] using h'

/-- Bézout separates the two coordinates even after applying any homomorphism. -/
private lemma separate (hc : p.Coprime q) (hP : ∀ a : P, p • a = 0)
    (hQ : ∀ b : Q, q • b = 0) (π : P × Q →+ L) {x y : P × Q}
    (he : π x = π y) : π (x.1, 0) = π (y.1, 0) ∧ π (0, x.2) = π (0, y.2) := by
  have h : π (x.1, 0) - π (y.1, 0) = π (0, y.2) - π (0, x.2) := by
    rw [sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add]
    simpa using he
  have h1 : π (x.1, 0) - π (y.1, 0) = 0 := by
    rw [← bezout hc (π (x.1, 0) - π (y.1, 0))]
    have hq : q • (π (x.1, 0) - π (y.1, 0)) = 0 := by
      rw [h, smul_sub, ← map_nsmul, ← map_nsmul]
      simp [hQ]
    rw [hq, smul_sub, ← map_nsmul, ← map_nsmul]
    simp [hP]
  exact ⟨sub_eq_zero.mp h1, (sub_eq_zero.mp (h.symm.trans h1)).symm⟩

/-- For y over k • π a choose x over π a coordinate by coordinate,
retaining the coordinate of y whenever the one of a is zero. -/
private lemma representative (hc : p.Coprime q)
    (hP : ∀ a : P, p • a = 0) (hQ : ∀ b : Q, q • b = 0)
    (π : P × Q →+ L) (a y : P × Q) (k : ℤ) (he : π y = k • π a) :
    ∃ x : P × Q, π x = π a ∧ (x.1 = 0 → y.1 = 0) ∧ (x.2 = 0 → y.2 = 0) := by
  classical
  rw [← map_zsmul] at he
  obtain ⟨h1, h2⟩ := separate hc hP hQ π he
  let u := if a.1 = 0 then y.1 else a.1
  let v := if a.2 = 0 then y.2 else a.2
  have hu : π (u, 0) = π (a.1, 0) := by
    by_cases h : a.1 = 0
    · simpa [u, h] using h1
    · simp [u, h]
  have hv : π (0, v) = π (0, a.2) := by
    by_cases h : a.2 = 0
    · simpa [v, h] using h2
    · simp [v, h]
  refine ⟨(u, v), ?_, ?_, ?_⟩
  · have hh := congrArg₂ (· + ·) hu hv
    rw [← map_add, ← map_add] at hh
    simpa using hh
  · by_cases h : a.1 = 0 <;> simp [u, h]
  · by_cases h : a.2 = 0 <;> simp [v, h]

end Product

variable {p q : ℕ}

private lemma split (hc : p.Coprime q) (hexp : ∀ a : G, (p * q) • a = 0) :
    IsCompl (Submodule.torsionBy ℤ G (p : ℤ)) (Submodule.torsionBy ℤ G (q : ℤ)) := by
  constructor
  · rw [Submodule.disjoint_def]
    simp only [Submodule.mem_torsionBy_iff, natCast_zsmul]
    intro x hp hq
    simpa [hp, hq] using (bezout hc x).symm
  rw [codisjoint_iff, eq_top_iff]
  intro x _
  refine Submodule.mem_sup.mpr ⟨p.gcdB q • (q • x), ?_, p.gcdA q • (p • x), ?_,
    (add_comm _ _).trans (bezout hc x)⟩
  · rw [Submodule.mem_torsionBy_iff, natCast_zsmul, smul_comm p, ← mul_smul, hexp, smul_zero]
  · rw [Submodule.mem_torsionBy_iff, natCast_zsmul, smul_comm q, ← mul_smul, mul_comm, hexp,
      smul_zero]

private lemma product_form (hc : p.Coprime q) (hexp : ∀ a : G, (p * q) • a = 0) :
    ∃ P Q : Submodule ℤ G, (∀ a : P, p • a = 0) ∧ (∀ b : Q, q • b = 0) ∧
      Nonempty ((P × Q) ≃+ G) := by
  let P := Submodule.torsionBy ℤ G (p : ℤ)
  let Q := Submodule.torsionBy ℤ G (q : ℤ)
  have hP : ∀ a : P, p • a = 0 := by
    intro a
    apply Subtype.ext
    change P.subtype (p • a) = P.subtype 0
    rw [map_nsmul, map_zero]
    simpa only [natCast_zsmul, Submodule.subtype_apply] using (Submodule.mem_torsionBy_iff (p : ℤ) (a : G)).mp a.prop
  have hQ : ∀ b : Q, q • b = 0 := by
    intro b
    apply Subtype.ext
    change Q.subtype (q • b) = Q.subtype 0
    rw [map_nsmul, map_zero]
    simpa only [natCast_zsmul, Submodule.subtype_apply] using (Submodule.mem_torsionBy_iff (q : ℤ) (b : G)).mp b.prop
  let e : (P × Q) ≃+ G := (P.prodEquivOfIsCompl Q (split hc hexp)).toAddEquiv
  exact ⟨P, Q, hP, hQ, ⟨e⟩⟩

/-- Sequence form of the comparison. -/
theorem lift_sequence (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hexp : ∀ a : G, (p * q) • a = 0) (H : AddSubgroup G) (α β : G ⧸ H)
    (hβα : β ∈ AddSubgroup.zmultiples α) {s : Multiset G}
    (hs : Free s) (hs0 : s ≠ 0) (hb : s.sum ∈ fiber H β) :
    ∃ t : Multiset G, Free t ∧ t.sum ∈ fiber H α ∧ s.card ≤ t.card := by
  have hc := (Nat.coprime_primes hp hq).mpr hne
  obtain ⟨P, Q, hP, hQ, ⟨e⟩⟩ := product_form hc hexp
  let π := (QuotientAddGroup.mk' H).comp e.toAddMonoidHom
  obtain ⟨a, ha⟩ : ∃ a : P × Q, π a = α :=
    (QuotientAddGroup.mk'_surjective H).comp e.surjective α
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hβα
  have hy : π (s.map e.symm).sum = k • π a := by
    rw [ha, hk, ← map_multiset_sum]
    change QuotientAddGroup.mk' H (e (e.symm s.sum)) = β
    rwa [e.apply_symm_apply]
  obtain ⟨x, hx, h1, h2⟩ := representative hc hP hQ π a _ k hy
  obtain ⟨t, ht, he, hc'⟩ := transfer hp hq hP hQ (hs.equiv e.symm)
    (mt Multiset.map_eq_zero.mp hs0) h1 h2
  refine ⟨_, ht.equiv e, ?_, ?_⟩
  · rw [← map_multiset_sum, he]
    exact hx.trans ha
  · simpa using hc'

/-- Kettinger–Moles Conjecture 2.16 for every finite abelian group of
exponent dividing pq, for arbitrary distinct primes p and q. -/
theorem monotonicity [Finite G] (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hexp : ∀ a : G, (p * q) • a = 0) (H : AddSubgroup G) (α β : G ⧸ H)
    (hβα : β ∈ AddSubgroup.zmultiples α) :
    d (fiber H β) ≤ d (fiber H α) := by
  have hm : d (fiber H β) ∈ lengths (fiber H β) :=
    Nat.sSup_mem ⟨0, Or.inl rfl⟩ (lengths_bounded _)
  rcases hm with he | ⟨s, hs, hb, he⟩
  · rw [he]; exact Nat.zero_le _
  rw [← he]
  by_cases hs0 : s = 0
  · simp [hs0]
  obtain ⟨t, ht, ha, hc⟩ := lift_sequence hp hq hne hexp H α β hβα hs hs0 hb
  exact hc.trans (le_csSup (lengths_bounded _) (Or.inr ⟨t, ht, ha, rfl⟩))

section Deletion

/-- Translate of an additive subgroup. -/
def coset (H : AddSubgroup G) (g : G) : Set G := {z | z - g ∈ H}

/-- There are at least three H₁-cosets in H₂: besides zero there are
two nonzero distinct classes, represented by u and v. -/
def ThreeClasses (H₁ H₂ : AddSubgroup G) : Prop :=
  ∃ u v : G, u ∈ H₂ ∧ v ∈ H₂ ∧ u ∉ H₁ ∧ v ∉ H₁ ∧ u - v ∉ H₁

variable {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]

private lemma components (hc : p.Coprime q) (hP : ∀ a : P, p • a = 0)
    (hQ : ∀ b : Q, q • b = 0) (e : (P × Q) ≃+ G)
    {H : AddSubgroup G} {x : P × Q} (hx : e x ∈ H) :
    e (x.1, 0) ∈ H ∧ e (0, x.2) ∈ H := by
  have h1 : p.gcdB q • (q • x.1) = x.1 := by simpa [hP] using bezout hc x.1
  have h2 : p.gcdA q • (p • x.2) = x.2 := by simpa [hQ] using bezout hc x.2
  constructor
  · have hm := H.zsmul_mem (H.nsmul_mem hx q) (p.gcdB q)
    rw [← map_nsmul, ← map_zsmul] at hm
    have he : p.gcdB q • q • x = (x.1, 0) := by
      refine Prod.ext h1 ?_
      change p.gcdB q • q • x.2 = 0
      rw [hQ, smul_zero]
    rwa [he] at hm
  · have hm := H.zsmul_mem (H.nsmul_mem hx p) (p.gcdA q)
    rw [← map_nsmul, ← map_zsmul] at hm
    have he : p.gcdA q • p • x = (0, x.2) := by
      refine Prod.ext ?_ h2
      change p.gcdA q • p • x.1 = 0
      rw [hP, smul_zero]
    rwa [he] at hm

/-- Find a shift out of the deleted coset that preserves every
nonvanishing coordinate. Put the odd prime second. -/
private lemma shift (hc : p.Coprime q) (hq : q.Prime) (ho : q ≠ 2)
    (hP : ∀ a : P, p • a = 0) (hQ : ∀ b : Q, q • b = 0)
    (e : (P × Q) ≃+ G) {H₁ H₂ : AddSubgroup G} (hi : ThreeClasses H₁ H₂)
    (y : P × Q) :
    ∃ z : P × Q, e z ∈ H₂ ∧ e z ∉ H₁ ∧
      ((y + z).1 = 0 → y.1 = 0) ∧ ((y + z).2 = 0 → y.2 = 0) := by
  by_cases hb : ∃ b : Q, e (0, b) ∈ H₂ ∧ e (0, b) ∉ H₁
  · obtain ⟨b, hb2, hb1⟩ := hb
    by_cases hz : y.2 + b = 0
    · refine ⟨-(0, b), by rw [map_neg]; exact H₂.neg_mem hb2,
        by rw [map_neg, H₁.neg_mem_iff]; exact hb1, by simp, ?_⟩
      intro hz'
      have hs : b = -b := add_left_cancel (hz.trans hz'.symm)
      have hd : 2 • b = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hs
      have hb0 : b = 0 := by
        simpa [hd, hQ] using (bezout ((Nat.coprime_primes hq Nat.prime_two).mpr ho) b).symm
      simpa [hb0] using hz
    · exact ⟨(0, b), hb2, hb1, by simp, fun h => (hz h).elim⟩
  have hproj (w : G) (hw : w ∈ H₂) :
      e ((e.symm w).1, 0) ∈ H₂ ∧ e (0, (e.symm w).2) ∈ H₁ := by
    obtain ⟨h1, h2⟩ := components hc hP hQ e (x := e.symm w) (H := H₂)
      (by rwa [e.apply_symm_apply])
    exact ⟨h1, by_contra fun hn => hb ⟨_, h2, hn⟩⟩
  have hsum (w : G) : e ((e.symm w).1, 0) + e (0, (e.symm w).2) = w := by
    rw [← map_add]
    simp
  have hout (w : G) (hw : w ∈ H₂) (hn : w ∉ H₁) : e ((e.symm w).1, 0) ∉ H₁ :=
    fun h => hn ((hsum w) ▸ H₁.add_mem h (hproj w hw).2)
  obtain ⟨u, v, hu, hv, hu', hv', huv⟩ := hi
  by_cases hz : y.1 + (e.symm u).1 = 0
  · refine ⟨((e.symm v).1, 0), (hproj v hv).1, hout v hv hv', ?_, by simp⟩
    intro hz'
    have he : (e.symm u).1 = (e.symm v).1 := add_left_cancel (hz.trans hz'.symm)
    exfalso
    apply huv
    have hh := H₁.sub_mem (hproj u hu).2 (hproj v hv).2
    rw [← hsum u, ← hsum v, he, add_sub_add_left_eq_sub]
    exact hh
  · exact ⟨((e.symm u).1, 0), (hproj u hu).1, hout u hu hu', fun h => (hz h).elim,
      by simp⟩

private lemma deletion_le [Finite G] (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (ho : q ≠ 2) (hexp : ∀ a : G, (p * q) • a = 0)
    {H₁ H₂ : AddSubgroup G} (hi : ThreeClasses H₁ H₂) (g : G) :
    d (coset H₂ g) ≤ d (coset H₂ g \ coset H₁ g) := by
  have hc := (Nat.coprime_primes hp hq).mpr hne
  obtain ⟨P, Q, hP, hQ, ⟨e⟩⟩ := product_form hc hexp
  have hm : d (coset H₂ g) ∈ lengths (coset H₂ g) :=
    Nat.sSup_mem ⟨0, Or.inl rfl⟩ (lengths_bounded _)
  rcases hm with he | ⟨s, hs, hb, he⟩
  · rw [he]; exact Nat.zero_le _
  rw [← he]
  by_cases hs0 : s = 0
  · simp [hs0]
  by_cases ha : s.sum ∈ coset H₁ g
  · obtain ⟨z, hz, hz', h1, h2⟩ := shift hc hq ho hP hQ e hi (s.map e.symm).sum
    obtain ⟨t, ht, ht', hlen⟩ := transfer hp hq hP hQ (hs.equiv e.symm)
      (mt Multiset.map_eq_zero.mp hs0) h1 h2
    have hw : (t.map e).sum ∈ coset H₂ g \ coset H₁ g := by
      rw [← map_multiset_sum, ht', map_add, ← map_multiset_sum, e.apply_symm_apply]
      change s.sum + e z - g ∈ H₂ ∧ s.sum + e z - g ∉ H₁
      rw [add_sub_right_comm]
      exact ⟨H₂.add_mem hb hz, fun h => hz' ((H₁.add_mem_cancel_left ha).mp h)⟩
    exact (show s.card ≤ (t.map e).card by simpa using hlen).trans
      (le_csSup (lengths_bounded _) (Or.inr ⟨_, ht.equiv e, hw, rfl⟩))
  · exact le_csSup (lengths_bounded _) (Or.inr ⟨s, hs, ⟨hb, ha⟩, rfl⟩)

/-- Index-at-least-three version of Conjecture 2.17 in the same exponent range. -/
theorem deletion [Finite G] (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hexp : ∀ a : G, (p * q) • a = 0) {H₁ H₂ : AddSubgroup G}
    (_h : H₁ < H₂) (hi : ThreeClasses H₁ H₂) (g : G) :
    d (coset H₂ g) = d (coset H₂ g \ coset H₁ g) := by
  apply le_antisymm
  · by_cases ho : q = 2
    · exact deletion_le hq hp hne.symm (ho ▸ hne) (by rwa [mul_comm]) hi g
    exact deletion_le hp hq hne ho hexp hi g
  have hm : d (coset H₂ g \ coset H₁ g) ∈ lengths (coset H₂ g \ coset H₁ g) :=
    Nat.sSup_mem ⟨0, Or.inl rfl⟩ (lengths_bounded _)
  rcases hm with he | ⟨s, hs, hb, he⟩
  · rw [he]; exact Nat.zero_le _
  exact le_csSup (lengths_bounded _) (Or.inr ⟨s, hs, hb.1, he⟩)

end Deletion

end KettingerMolesRelativeDavenportMonotonicity
