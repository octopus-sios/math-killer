import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Two obstructions for Kourovka 20.21

* `required_pair`: a power obstruction in the kernel of the alternating quotient.
* `noncentral_square`: in the intersection of the kernels some square is noncentral.
* `noncentral_square_of_quotients`: the latter result directly for the normal
  subgroups and quotient isomorphisms in the question.

These are necessary conditions only; the general existence question is not decided.
-/

open scoped commutatorElement

namespace Verret

variable {G P Q : Type*} [Group G] [Group P] [Group Q]

private def roots (a : G →* P) (n : ℕ) : Set G := {x | a x = 1 ∧ x ^ n = 1}

private def keep (S : Set G) : Set G := {x | ∀ z ∈ S, x * z ∈ S}

private lemma one_roots (a : G →* P) (n : ℕ) : (1 : G) ∈ roots a n :=
  ⟨map_one _, one_pow _⟩

private lemma in_roots {a : G →* P} {n : ℕ} {x : G}
    (hx : x ∈ keep (roots a n)) : x ∈ roots a n := by
  simpa only [mul_one] using hx 1 (one_roots a n)

private lemma roots_inv {a : G →* P} {n : ℕ} {x : G}
    (hx : x ∈ roots a n) : x⁻¹ ∈ roots a n :=
  ⟨by rw [map_inv, hx.1, inv_one], by rw [inv_pow, hx.2, inv_one]⟩

private lemma transport [Finite G] {p : G →* P} {q : G →* Q} (f : p.ker ≃* q.ker)
    {S T : Set G} (hs : ∀ x ∈ S, p x = 1)
    (ht : ∀ x : p.ker, (x : G) ∈ S → (f x : G) ∈ T) : S.ncard ≤ T.ncard := by
  let i : S → T := fun x => ⟨f ⟨x.val, hs _ x.property⟩, ht ⟨x.val, hs _ x.property⟩ x.property⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  apply Nat.card_le_card_of_injective i
  intro x y he
  have hh : f ⟨x.val, hs _ x.property⟩ = f ⟨y.val, hs _ y.property⟩ :=
    Subtype.ext (congrArg (fun z : T => (z : G)) he)
  exact Subtype.ext (congrArg (fun z : p.ker => (z : G)) (f.injective hh))

private lemma trRoot {p : G →* P} {q : G →* Q} (f : p.ker ≃* q.ker) (n : ℕ)
    (x : p.ker) : (x : G) ∈ roots p n ↔ (f x : G) ∈ roots q n := by
  have h : ((x : G) ^ n = 1) ↔ ((f x : G) ^ n = 1) := by
    change ((↑(x ^ n) : G) = ↑(1 : p.ker)) ↔ ((↑(f x ^ n) : G) = ↑(1 : q.ker))
    rw [Subtype.coe_inj, Subtype.coe_inj, ← map_pow, ← map_one f, f.injective.eq_iff]
  exact ⟨fun u => ⟨(f x).property, h.mp u.2⟩, fun u => ⟨x.property, h.mpr u.2⟩⟩

private lemma equiv_count [Finite G] {a : G →* P} {b : G →* Q}
    (f : a.ker ≃* b.ker) (n : ℕ) :
    (roots a n).ncard ≤ (roots b n).ncard ∧
    (keep (roots a n)).ncard ≤ (keep (roots b n)).ncard := by
  have tr := trRoot f n
  refine ⟨transport f (fun _ hx => hx.1) (fun x => (tr x).mp),
    transport f (fun _ hx => (in_roots hx).1) ?_⟩
  intro x hx z hz
  obtain ⟨u, hu⟩ := f.surjective (⟨z, hz.1⟩ : b.ker)
  have he : (f u : G) = z := congrArg Subtype.val hu
  rw [← he] at hz ⊢
  have e := (tr (x * u)).mp (hx _ ((tr u).mpr hz))
  rw [map_mul] at e
  exact e

private lemma move {a : G →* P} {n : ℕ} {x : G}
    (hx : x ∈ keep (roots a n)) (g : G) : g * x * g⁻¹ ∈ keep (roots a n) := by
  have conj (u z : G) (hz : z ∈ roots a n) : u * z * u⁻¹ ∈ roots a n := by
    change MulAut.conj u z ∈ roots a n
    exact ⟨by simp [MulAut.conj_apply, hz.1], by rw [← map_pow, hz.2, map_one]⟩
  intro z hz
  have hv := conj g _ (hx _ (conj g⁻¹ z hz))
  rw [show g * (x * (g⁻¹ * z * g⁻¹⁻¹)) * g⁻¹ = g * x * g⁻¹ * z by group] at hv
  exact hv

/-- Two translates of the common part would have to contain the whole second
set of roots. A nontrivial translation on the other side gives at least three. -/
private lemma obstruction [Finite G] {a : G →* P} {b : G →* Q}
    (hb : Function.Surjective b) (hQ : Subgroup.center Q = ⊥)
    (f : a.ker ≃* b.ker) (n : ℕ) {y : G}
    (hy : y ∈ keep (roots b n)) (hne : a y ≠ 1)
    (h2 : ∀ z ∈ roots b n, a z = 1 ∨ a z = a y) : False := by
  classical
  let S := roots a n ∩ roots b n
  have split (z : G) (hz : z ∈ roots b n) (ha : a z ≠ 1) : z * y⁻¹ ∈ S := by
    have H : z * y⁻¹ ∈ roots b n := by
      simpa only [mul_inv_rev, inv_inv] using roots_inv (hy _ (roots_inv hz))
    exact ⟨⟨by rw [map_mul, map_inv, (h2 z hz).resolve_left ha, mul_inv_cancel], H.2⟩, H⟩
  have yr {z : G} (hz : z ∈ roots b n) : z * y ∈ roots b n := by
    have h := move hy z z hz
    simpa only [inv_mul_cancel_right] using h
  have hs : keep S ⊂ keep (roots b n) := by
    refine ⟨?_, ?_⟩
    · intro w hw z hz
      by_cases ha : a z = 1
      · exact (hw z ⟨⟨ha, hz.2⟩, hz⟩).2
      · simpa only [← mul_assoc, inv_mul_cancel_right] using yr (hw _ (split z hz ha)).2
    · intro h
      have hyS := h hy 1 (show (1 : G) ∈ S from ⟨one_roots a n, one_roots b n⟩)
      exact hne (by simpa only [mul_one] using hyS.1.1)
  have ex : ∃ x ∈ keep (roots a n), b x ≠ 1 := by
    by_contra! h
    have hsub : keep (roots a n) ⊆ keep S := by
      intro w hw z hz
      exact ⟨hw z hz.1, ⟨by rw [map_mul, h w hw, hz.2.1, one_mul], (hw z hz.1).2⟩⟩
    exact (not_lt_of_ge ((equiv_count f.symm n).2.trans (Set.ncard_le_ncard hsub)))
      (Set.ncard_lt_ncard hs)
  obtain ⟨x, hx, hn⟩ := ex
  have ex' : ∃ g, b (g * x * g⁻¹) ≠ b x := by
    by_contra! h
    apply hn
    change b x ∈ (⊥ : Subgroup Q)
    rw [← hQ, Subgroup.mem_center_iff]
    intro u
    obtain ⟨g, rfl⟩ := hb u
    have he := h g
    rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at he
    exact he
  obtain ⟨g, hg⟩ := ex'
  let w := g * x * g⁻¹
  have hw : w ∈ keep (roots a n) := move hx g
  have hw1 : b w ≠ 1 := by
    intro he
    change b (g * x * g⁻¹) = 1 at he
    rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul, one_mul] at he
    exact hn (mul_left_cancel (he.trans (mul_one _).symm))
  let X := (fun z => x * z) '' S
  let W := (fun z => w * z) '' S
  have hxv : ∀ z ∈ X, b z = b x := by
    rintro _ ⟨z, hz, rfl⟩
    rw [map_mul, hz.2.1, mul_one]
  have hwv : ∀ z ∈ W, b z = b w := by
    rintro _ ⟨z, hz, rfl⟩
    rw [map_mul, hz.2.1, mul_one]
  have hd : Disjoint S X := Set.disjoint_left.mpr fun z hz hxz =>
    hn ((hxv z hxz).symm.trans hz.2.1)
  have hd' : Disjoint (S ∪ X) W := by
    refine Set.disjoint_left.mpr ?_
    rintro z (h | h) hz
    · exact hw1 ((hwv z hz).symm.trans h.2.1)
    · exact hg ((hwv z hz).symm.trans (hxv z h))
  have sub : (S ∪ X) ∪ W ⊆ roots a n := by
    rintro z ((h | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
    · exact h.1
    · exact hx _ hu.1
    · exact hw _ hu.1
  have sub' : roots b n ⊆ S ∪ (fun z => z * y) '' S := by
    intro z hz
    by_cases ha : a z = 1
    · exact Or.inl ⟨⟨ha, hz.2⟩, hz⟩
    · exact Or.inr ⟨_, split z hz ha, inv_mul_cancel_right _ _⟩
  have bound := (Set.ncard_le_ncard sub).trans
    ((equiv_count f n).1.trans ((Set.ncard_le_ncard sub').trans (Set.ncard_union_le _ _)))
  have count (u : G) : ((fun z => u * z) '' S).ncard = S.ncard :=
    Set.ncard_image_of_injective _ (fun _ _ h => mul_left_cancel h)
  have count' : ((fun z => z * y) '' S).ncard = S.ncard :=
    Set.ncard_image_of_injective _ (fun _ _ h => mul_right_cancel h)
  rw [Set.ncard_union_eq hd', Set.ncard_union_eq hd, show X.ncard = S.ncard from count x,
    show W.ncard = S.ncard from count w, count'] at bound
  have pos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, one_roots a n, one_roots b n⟩
  omega

private lemma square_prod {c x : G} {n : ℕ}
    (hc : (c ^ 2) ^ n = 1) (hx : x ^ n = 1)
    (hu : Commute x ⁅x, c⁆) (hv : Commute c ⁅x, c⁆) :
    (c ^ 2 * x) ^ n = 1 := by
  let d := ⁅x, c⁆
  have eq (k : ℕ) : x ^ k * c ^ 2 = c ^ 2 * x ^ k * d ^ (2 * k) := by
    have e : ⁅x ^ k, c ^ 2⁆ = d ^ (2 * k) := by
      have cm' : Commute x ⁅x, c ^ 2⁆ := by
        rw [← hv.commutatorElement_pow_right]
        exact hu.pow_right _
      rw [← cm'.commutatorElement_pow_left, ← hv.commutatorElement_pow_right, pow_mul]
    have h : Commute (c ^ 2 * x ^ k) (d ^ (2 * k)) :=
      ((hv.pow_left 2).mul_left (hu.pow_left k)).pow_right _
    rw [h.eq, ← e, commutatorElement_def]
    group
  have formula (k : ℕ) : (c ^ 2 * x) ^ k * d ^ k = (c ^ 2) ^ k * x ^ k * d ^ (k * k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h : Commute (c ^ 2 * x) (d ^ k) := ((hv.pow_left 2).mul_left hu).pow_right _
      have h' : Commute (c ^ 2 * x) (d ^ (k * k)) := ((hv.pow_left 2).mul_left hu).pow_right _
      rw [pow_succ (c ^ 2 * x), pow_succ d k, ← mul_assoc, mul_assoc _ (c ^ 2 * x),
        h.eq, ← mul_assoc, ih, mul_assoc _ (d ^ (k * k)), ← h'.eq,
        show (k + 1) * (k + 1) = 2 * k + k * k + 1 by ring, pow_succ d (2 * k + k * k),
        pow_add d (2 * k) (k * k), pow_succ (c ^ 2) k,
        pow_succ x]
      have h'' : Commute x (d ^ (2 * k)) := hu.pow_right _
      simp only [← mul_assoc]
      rw [mul_assoc ((c ^ 2) ^ k) (x ^ k), eq, ← mul_assoc, ← mul_assoc,
        mul_assoc _ (d ^ (2 * k)) x, ← h''.eq]
      simp only [mul_assoc]
  have hd : d ^ n = 1 := by
    rw [show d = ⁅x, c⁆ from rfl, hu.commutatorElement_pow_left, hx, commutatorElement_one_left]
  simpa only [pow_mul d n n, hd, hx, hc, one_pow, mul_one] using formula n

private abbrev Alt := alternatingGroup (Fin 4)
private abbrev Cyc := Multiplicative (ZMod 12)

private lemma altIndex : (commutator Alt).index = 3 := by
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have hi := (commutator Alt).card_mul_index
  have hc : Nat.card (commutator Alt) = 4 := by
    rw [← alternatingGroup.kleinFour_eq_commutator h4,
      alternatingGroup.kleinFour_card_of_card_eq_four h4]
  rw [hc, alternatingGroup.card_of_card_eq_four h4] at hi
  omega

private lemma derivedLift (a : G →* Cyc) (b : G →* Alt) (hb : Function.Surjective b)
    {u : Alt} (hm : u ∈ commutator Alt) : ∃ d : G, a d = 1 ∧ b d = u := by
  have hmap : (commutator G).map b = commutator Alt := by
    rw [commutator, Subgroup.map_commutator, Subgroup.map_top, MonoidHom.range_eq_top.mpr hb]
    rfl
  rw [← hmap] at hm
  obtain ⟨d, hd, he⟩ := Subgroup.mem_map.mp hm
  have hc : commutator G ≤ a.ker := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  exact ⟨d, hc hd, he⟩

private lemma lift [Finite G] (a : G →* Cyc) (b : G →* Alt)
    (ha : Function.Surjective a) (hb : Function.Surjective b) :
    ∃ k : ℕ, ∃ c : G, b c = 1 ∧ a c ^ 2 ≠ 1 ∧ c ^ (2 ^ k) = 1 := by
  let t : Cyc := Multiplicative.ofAdd 1
  obtain ⟨g, hg⟩ := ha t
  have hm := (commutator Alt).pow_index_mem (b g)
  rw [altIndex] at hm
  obtain ⟨d, had, he⟩ := derivedLift a b hb hm
  let u := g ^ 3 * d⁻¹
  have hbu : b u = 1 := by simp [u, he]
  have hau : a u = t ^ 3 := by simp [u, hg, had]
  obtain ⟨k, m, ho, hk⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := G)).ne'
  refine ⟨k, u ^ m, by simp [hbu], ?_, ?_⟩
  · have hn : (t ^ 3) ^ 2 ≠ 1 := by decide
    have hsq : ((t ^ 3) ^ 2) ^ 2 = 1 := by decide
    rw [map_pow, hau, ← pow_mul, Nat.mul_comm, pow_mul]
    obtain ⟨r, hr⟩ := ho
    rw [hr, pow_succ, pow_mul, hsq, one_pow, one_mul]
    exact hn
  · rw [← pow_mul, Nat.mul_comm, ← hk]
    exact pow_card_eq_one'

private lemma small (a : Cyc) (k : ℕ) (h : a ^ (2 ^ k) = 1) : a ^ 4 = 1 := by
  induction k generalizing a with
  | zero => simp at h; simp [h]
  | succ k ih =>
    rw [pow_succ', pow_mul] at h
    exact (show ∀ z : Cyc, (z ^ 2) ^ 4 = 1 → z ^ 4 = 1 by decide) a (ih _ h)

/-- Every potential witness has a two-generator subgroup of the alternating
kernel in which the commutator of the generators fails to be central.
The failure already occurs at the first power-of-two bound admitting a lift
with image of order four in the cyclic quotient. -/
theorem required_pair [Finite G] (a : G →* Multiplicative (ZMod 12))
    (b : G →* alternatingGroup (Fin 4))
    (ha : Function.Surjective a) (hb : Function.Surjective b) (f : a.ker ≃* b.ker) :
    ∃ (m : ℕ) (c x : G), b c = 1 ∧ b x = 1 ∧ a c ^ 2 ≠ 1 ∧
      c ^ (2 ^ (m + 1)) = 1 ∧ (∀ z : G, b z = 1 → z ^ (2 ^ m) = 1 → a z ^ 2 = 1) ∧
      x ^ (2 ^ m) = 1 ∧ (c ^ 2 * x) ^ (2 ^ m) ≠ 1 ∧
      ¬ (Commute x ⁅x, c⁆ ∧ Commute c ⁅x, c⁆) := by
  classical
  have h := lift a b ha hb
  obtain ⟨c, hc, hne, hpow⟩ := Nat.find_spec h
  have hpos : Nat.find h ≠ 0 := by
    intro he
    rw [he, pow_zero, pow_one] at hpow
    simp [hpow] at hne
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  rw [hm] at hpow
  have minimal (z : G) (hz : b z = 1) (he : z ^ (2 ^ m) = 1) : a z ^ 2 = 1 := by
    by_contra hn
    have ht := Nat.find_min' h (m := m) ⟨z, hz, hn, he⟩
    omega
  have hcy : (a (c ^ 2)) ^ 2 = 1 := by
    rw [map_pow, ← pow_mul]
    exact small _ (m + 1) (by rw [← map_pow, hpow, map_one])
  have hy : a (c ^ 2) ≠ 1 := by rwa [map_pow]
  have hh (z : G) (hz : z ∈ roots b (2 ^ m)) : a z = 1 ∨ a z = a (c ^ 2) := by
    have hd : ∀ u v : Cyc, u ^ 2 = 1 → v ^ 2 = 1 → v ≠ 1 → u = 1 ∨ u = v := by decide
    exact hd _ _ (minimal z hz.1 hz.2) hcy hy
  have hQ : Subgroup.center Alt = ⊥ := alternatingGroup.center_eq_bot (by simp)
  have ex : ∃ x ∈ roots b (2 ^ m), (c ^ 2 * x) ^ (2 ^ m) ≠ 1 := by
    by_contra! hno
    refine obstruction hb hQ f (2 ^ m) ?_ hy hh
    intro x hx
    exact ⟨by rw [map_mul, map_pow, hc, hx.1, one_pow, one_mul], hno x hx⟩
  obtain ⟨x, hx, bad⟩ := ex
  refine ⟨m, c, x, hc, hx.1, hne, hpow, minimal, hx.2, bad, ?_⟩
  rintro ⟨hu, hv⟩
  rw [pow_succ' 2 m, pow_mul] at hpow
  exact bad (square_prod hpow hx.2 hu hv)

end Verret

namespace Verret
open scoped commutatorElement

/-! ## Central squares in the intersection

We work in the first kernel H, with A the intersection and B the inverse
image of the intersection by the given isomorphism. Use *sets* of roots;
in particular we never assume that the involutions generate a group of
exponent two. Commutators here are x y x⁻¹ y⁻¹. -/

variable {H P Q V : Type*} [Group H] [Group P] [Group Q] [Group V]

/-- Squares in the kernel are central *in the kernel*. -/
private def CS (p : H →* P) : Prop :=
  ∀ ⦃x y⦄, p x = 1 → p y = 1 → Commute (x ^ 2) y

private lemma csPair {p : H →* P} (h : CS p) {x y : H} (hx : p x = 1) (hy : p y = 1) :
    (⁅x, y⁆ ^ 2 = 1) ∧ ∀ z, p z = 1 → Commute ⁅x, y⁆ z := by
  have he : ⁅x, y⁆ = (x * y) ^ 2 * y⁻¹ ^ 2 * x⁻¹ ^ 2 := by
    have hc := h (show p x⁻¹ = 1 by simp [hx]) (show p y⁻¹ = 1 by simp [hy])
    calc
      _ = x * y * x * (x⁻¹ ^ 2 * y⁻¹) := by rw [commutatorElement_def]; group
      _ = _ := by rw [hc.eq, pow_two (x * y)]; group
  have hc : ∀ z, p z = 1 → Commute ⁅x, y⁆ z := by
    intro z hz
    rw [he]
    exact ((h (by simp [hx, hy]) hz).mul_left (h (by simp [hy]) hz)).mul_left
      (h (by simp [hx]) hz)
  exact ⟨by rw [(hc x hx).symm.commutatorElement_pow_left, (h hx hy).commutator_eq], hc⟩

private lemma csIso {p : H →* P} {q : H →* Q} (f : p.ker ≃* q.ker) (h : CS p) : CS q := by
  intro x y hx hy
  obtain ⟨u, hu⟩ := f.surjective (⟨x, hx⟩ : q.ker)
  obtain ⟨v, hv⟩ := f.surjective (⟨y, hy⟩ : q.ker)
  have he : Commute (u ^ 2) v := Subtype.ext (h u.property v.property).eq
  have hh := he.map f
  rw [map_pow, hu, hv] at hh
  exact congrArg Subtype.val hh.eq

/-- Kernel elements centralizing all n-th roots of unity in the kernel. -/
private def quiet (p : H →* P) (n : ℕ) : Set H :=
  {x | p x = 1 ∧ ∀ z ∈ roots p n, Commute x z}

/-- The conjugacy class under the kernel has at most two elements:
among the commutators with kernel elements there is at most one nonidentity value. -/
private def minor (p : H →* P) (x : H) : Prop :=
  ∀ u v, p u = 1 → p v = 1 → ⁅x, u⁆ ≠ 1 → ⁅x, v⁆ ≠ 1 → ⁅x, u⁆ = ⁅x, v⁆

private def low (p : H →* P) : Set H := {x | x ∈ roots p 2 ∧ minor p x}

private lemma trQuiet {p : H →* P} {q : H →* Q} (f : p.ker ≃* q.ker) (n : ℕ)
    (x : p.ker) (hx : (x : H) ∈ quiet p n) : (f x : H) ∈ quiet q n := by
  refine ⟨(f x).property, ?_⟩
  intro z hz
  obtain ⟨u, hu⟩ := f.surjective (⟨z, hz.1⟩ : q.ker)
  have he : (f u : H) = z := congrArg Subtype.val hu
  rw [← he] at hz ⊢
  have hc : Commute x u := Subtype.ext (hx.2 _ ((trRoot f n u).mpr hz)).eq
  exact congrArg Subtype.val (hc.map f).eq

private lemma trLow [Finite H] {p : H →* P} {q : H →* Q}
    (f : p.ker ≃* q.ker) : (low p).ncard ≤ (low q).ncard := by
  apply transport f (fun _ hx => hx.1.1)
  intro x hx
  refine ⟨(trRoot f 2 x).mp hx.1, ?_⟩
  intro u v hu hv
  obtain ⟨a, ha⟩ := f.surjective (⟨u, hu⟩ : q.ker)
  obtain ⟨b, hb⟩ := f.surjective (⟨v, hv⟩ : q.ker)
  rw [← show (f a : H) = u from congrArg Subtype.val ha,
      ← show (f b : H) = v from congrArg Subtype.val hb]
  change ((↑⁅f x, f a⁆ : H) ≠ ↑(1 : q.ker)) → ((↑⁅f x, f b⁆ : H) ≠ ↑(1 : q.ker)) →
    (↑⁅f x, f a⁆ : H) = ↑⁅f x, f b⁆
  simp only [← map_commutatorElement, Subtype.coe_inj, ← map_one f, ne_eq, f.injective.eq_iff]
  intro h₁ h₂
  exact Subtype.ext (hx.2 a b a.property b.property
    (fun h => h₁ (Subtype.ext h)) (fun h => h₂ (Subtype.ext h)))

private lemma three [Finite H] (S T : Set H) (u v : H) (h : S.Nonempty)
    (hs : S ⊆ T) (hu : ∀ x ∈ S, u * x ∈ T) (hv : ∀ x ∈ S, v * x ∈ T)
    (du : ∀ x ∈ S, u * x ∉ S) (dv : ∀ x ∈ S, v * x ∉ S)
    (duv : ∀ x ∈ S, ∀ y ∈ S, u * x ≠ v * y)
    (bound : T.ncard ≤ S.ncard + S.ncard) : False := by
  let U := (fun x => u * x) '' S
  let W := (fun x => v * x) '' S
  have d : Disjoint S U := Set.disjoint_left.mpr (by rintro _ hy ⟨x, hx, rfl⟩; exact du x hx hy)
  have e : Disjoint (S ∪ U) W := by
    apply Set.disjoint_left.mpr
    rintro _ hy ⟨y, hy', rfl⟩
    rcases hy with h' | ⟨x, hx, he⟩
    · exact dv y hy' h'
    · exact duv x hx y hy' he
  have sub : (S ∪ U) ∪ W ⊆ T := by
    rintro _ ((hx | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact hs hx
    · exact hu x hx
    · exact hv x hx
  have count (z : H) : ((fun x => z * x) '' S).ncard = S.ncard :=
    Set.ncard_image_of_injective _ (fun _ _ h' => mul_left_cancel h')
  have b := (Set.ncard_le_ncard sub).trans bound
  rw [Set.ncard_union_eq e, Set.ncard_union_eq d,
    show U.ncard = S.ncard from count u, show W.ncard = S.ncard from count v] at b
  have := (Set.ncard_pos (Set.toFinite _)).mpr h
  omega

private lemma twice [Finite H] (S T : Set H) (u : H)
    (hs : S ⊆ T) (hu : ∀ x ∈ S, u * x ∈ T) (du : ∀ x ∈ S, u * x ∉ S) :
    S.ncard + S.ncard ≤ T.ncard := by
  have d : Disjoint S ((fun x => u * x) '' S) :=
    Set.disjoint_left.mpr (by rintro _ hy ⟨x, hx, rfl⟩; exact du x hx hy)
  have sub : S ∪ ((fun x => u * x) '' S) ⊆ T := by
    rintro _ (hx | ⟨x, hx, rfl⟩)
    · exact hs hx
    · exact hu x hx
  have b := Set.ncard_le_ncard sub
  rwa [Set.ncard_union_eq d, Set.ncard_image_of_injective _ (fun _ _ h' => mul_left_cancel h')] at b

private lemma cover [Finite H] (S T : Set H) (u : H)
    (h : ∀ x ∈ T, x ∈ S ∨ u⁻¹ * x ∈ S) : T.ncard ≤ S.ncard + S.ncard := by
  have sub : T ⊆ S ∪ ((fun x => u * x) '' S) := by
    intro x hx
    exact (h x hx).imp_right fun hh => ⟨_, hh, mul_inv_cancel_left _ _⟩
  have b := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
  rwa [Set.ncard_image_of_injective _ (fun _ _ h' => mul_left_cancel h')] at b

private lemma inv2 {x : H} (hx : x ^ 2 = 1) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_left (by rwa [← pow_two])

private lemma bmul {x y z : H} (h : Commute x ⁅y, z⁆) : ⁅x * y, z⁆ = ⁅y, z⁆ * ⁅x, z⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, h.eq, mul_inv_cancel_right]

private lemma bmul' {x y z : H} (h : Commute y ⁅x, z⁆) : ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅x, y⁆ y, h.eq,
    ← mul_assoc, mul_inv_cancel_right]

private lemma bmap {x y : H} (r : MulAut H) (h : Commute x y) : Commute (r x) (r y) := h.map r

private lemma kleinComm [IsKleinFour V] (x y : V) : x * y = y * x := by
  have h := IsKleinFour.inv_eq_self (y * x)
  rwa [mul_inv_rev, IsKleinFour.inv_eq_self, IsKleinFour.inv_eq_self] at h

-- We keep the original cyclic target. The order-four subgroup has involution j;
-- "odd" refers to its generators and "even" to the elements killed by two.
private def j : Cyc := Multiplicative.ofAdd 6
private lemma j2 : j ^ 2 = 1 := by decide
private lemma j1 : j ≠ 1 := by decide
private lemma evenCases : ∀ u : Cyc, u ^ 2 = 1 → u = 1 ∨ u = j := by decide
private lemma oddSq : ∀ u : Cyc, u ^ 4 = 1 → u ^ 2 ≠ 1 → u ^ 2 = j := by decide
private lemma oddDiff : ∀ u v : Cyc, u ^ 2 = j → v ^ 2 = j → (u * v⁻¹) ^ 2 = 1 := by
  intro u v hu hv
  rw [mul_pow, inv_pow, hu, hv, mul_inv_cancel]

/-- Rotate a nonzero direction. No restriction on the order of the automorphism
itself, nor any compatibility of the rotation with the isomorphism. -/
private structure Frame (H V : Type*) [Group H] [Group V] where
  p : H →* V
  q : H →* Cyc
  iso : p.ker ≃* q.ker
  rot : MulAut H
  stab : ∀ x, p (rot x) = 1 ↔ p x = 1
  cycle : ∀ x, p x ≠ 1 → p (rot x) ≠ p x ∧ p (rot (rot x)) = p x * p (rot x)
  cs : CS p
  four : ∀ x, q x ^ 4 = 1
  odd : ∃ c, q c ^ 2 = j

namespace Frame
variable [IsKleinFour V] (L : Frame H V)

private def D (x : H) := L.p x = 1 ∧ L.q x = 1
private def common (n : ℕ) : Set H := {x | L.D x ∧ x ^ n = 1}
private def central (y : H) := ∀ z : H, Commute y z

omit [IsKleinFour V] in
private lemma csB : CS L.q := csIso L.iso L.cs

private lemma psq (x : H) : L.p (x ^ 2) = 1 := by
  rw [map_pow, pow_two, IsKleinFour.mul_self]

private lemma derived (x y : H) : L.D ⁅x, y⁆ := by
  constructor <;> rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  · exact kleinComm _ _
  · rw [mul_comm]

private lemma chooseDir {x : H} (hx : L.p x ≠ 1) (w : H) :
    L.p w = 1 ∨ L.p w = L.p x ∨ L.p w = L.p (L.rot x) ∨
      L.p w = L.p (L.rot (L.rot x)) := by
  by_cases a : L.p w = 1
  · exact .inl a
  by_cases b : L.p w = L.p x
  · exact .inr (.inl b)
  by_cases c : L.p w = L.p (L.rot x)
  · exact .inr (.inr (.inl c))
  obtain ⟨hn, he⟩ := L.cycle x hx
  exact .inr (.inr (.inr (he.symm ▸
    IsKleinFour.eq_mul_of_ne_all hx (mt (L.stab x).mp hx) (Ne.symm hn) a b c)))

private lemma gen {x : H} (hx : L.p x ≠ 1) {u : H}
    (ha : ∀ a, L.p a = 1 → Commute u a)
    (ht : Commute u x) (hr : Commute u (L.rot x)) : central u := by
  intro w
  have aux (a : H) (h : L.p w = L.p a) (hc : Commute u a) : Commute u w := by
    have e := ha (w * a⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel])
    simpa only [inv_mul_cancel_right] using e.mul_right hc
  rcases L.chooseDir hx w with h | h | h | h
  · exact ha w h
  · exact aux _ h ht
  · exact aux _ h hr
  · exact aux (x * L.rot x) (by rwa [map_mul, ← (L.cycle x hx).2]) (ht.mul_right hr)

omit [IsKleinFour V] in
private lemma powerOdd [Finite H] {u : H} (hu : L.q u ^ 2 = j) :
    ∃ k : ℕ, L.q (u ^ k) ^ 2 = j ∧ ∃ n : ℕ, (u ^ k) ^ (2 ^ n) = 1 := by
  obtain ⟨n, k, ho, h⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := H)).ne'
  refine ⟨k, ?_, n, by rw [← pow_mul, Nat.mul_comm, ← h]; exact pow_card_eq_one'⟩
  obtain ⟨r, hr⟩ := ho
  rw [map_pow, ← pow_mul, Nat.mul_comm, pow_mul, hu, hr, pow_succ, pow_mul, j2, one_pow, one_mul]

/-- The image of A = ker p contains an odd value. Otherwise, at one step
below the first odd lift, all roots lie in A by rotation. Counting puts
them all in B = ker q as well, impossible for the square of that lift. -/
private lemma inside [Finite H] : ∃ c, L.p c = 1 ∧ L.q c ^ 2 = j := by
  classical
  by_contra! hno
  obtain ⟨c, hc⟩ := L.odd
  obtain ⟨k, hk, n, hn⟩ := L.powerOdd hc
  have ex : ∃ n : ℕ, ∃ x : H, L.q x ^ 2 = j ∧ x ^ (2 ^ n) = 1 := ⟨n, _, hk, hn⟩
  obtain ⟨x, ho, hx⟩ := Nat.find_spec ex
  have hn' : Nat.find ex ≠ 0 := by
    intro he
    rw [he, pow_zero, pow_one] at hx
    exact j1 (by simpa [hx] using ho.symm)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn'
  have allA (z : H) (hz : z ^ (2 ^ m) = 1) : L.p z = 1 := by
    by_contra hp
    have bad (w : H) (hw : w ^ (2 ^ m) = 1) (he : L.p x = L.p w) : False := by
      have hh := hno (x * w⁻¹) (by rw [map_mul, map_inv, he, mul_inv_cancel])
      by_cases h : L.q w ^ 2 = 1
      · exact hh (by rw [map_mul, map_inv, mul_pow, inv_pow, ho, h, inv_one, mul_one])
      · exact Nat.find_min ex (show m < Nat.find ex by omega) ⟨w, oddSq _ (L.four w) h, hw⟩
    rcases L.chooseDir hp x with h | h | h | h
    · exact hno x h ho
    · exact bad _ hz h
    · exact bad (L.rot z) (by rw [← map_pow, hz, map_one]) h
    · exact bad (L.rot (L.rot z)) (by rw [← map_pow, ← map_pow, hz, map_one, map_one]) h
  have sub : roots L.q (2 ^ m) ⊆ roots L.p (2 ^ m) := fun z hz => ⟨allA z hz.2, hz.2⟩
  have e := Set.eq_of_subset_of_ncard_le sub (equiv_count L.iso (2 ^ m)).1
  rw [hm, pow_succ', pow_mul] at hx
  have hh : x ^ 2 ∈ roots L.q (2 ^ m) := by rw [e]; exact ⟨L.psq _, hx⟩
  exact j1 (by rw [← ho, ← map_pow]; exact hh.1)

/-- Any two lifts of odd residues differ by an even lift; on elements
centralizing the even lifts their conjugation actions thus coincide. -/
private lemma sameAction {x y z : H} (h : Commute z (y⁻¹ * x)) :
    ⁅x, z⁆ = ⁅y, z⁆ := by
  have he := bmul' (x := z) (y := y) (z := y⁻¹ * x) (by rw [h.commutator_eq]; exact Commute.one_right _)
  rw [h.commutator_eq, mul_one, mul_inv_cancel_left] at he
  rw [← commutatorElement_inv, he, commutatorElement_inv]

private lemma evenDiff (q : H →* Cyc) {u v : H} (hu : q u ^ 2 = j) (hv : q v ^ 2 = j) :
    q (v⁻¹ * u) ^ 2 = 1 := by rw [map_mul, map_inv, mul_comm]; exact oddDiff _ _ hu hv

private lemma evenComm {u c : H} (hc : L.p c = 1) (ho : L.q c ^ 2 = j)
    (hu : L.p u = 1) (h : ∀ x, L.D x → Commute u x)
    {w : H} (hw : L.p w = 1) (he : L.q w ^ 2 = 1) : Commute u w := by
  rcases evenCases _ he with hq | hq
  · exact h w ⟨hw, hq⟩
  have e := h (w * (c ^ 2)⁻¹) ⟨by simp [hw, L.psq],
    by rw [map_mul, map_inv, map_pow, hq, ho, mul_inv_cancel]⟩
  simpa only [inv_mul_cancel_right] using e.mul_right (L.cs hc hu).symm

omit [IsKleinFour V] in
private lemma evenB {u c : H} (hc : L.p c = 1) (ho : L.q c ^ 2 = j)
    (hu : L.p u = 1) (h : ∀ x, L.q x = 1 → Commute u x)
    {w : H} (he : L.q w ^ 2 = 1) : Commute u w := by
  rcases evenCases _ he with hq | hq
  · exact h w hq
  have e := h (w * (c ^ 2)⁻¹) (by rw [map_mul, map_inv, map_pow, hq, ho, mul_inv_cancel])
  simpa only [inv_mul_cancel_right] using e.mul_right (L.cs hc hu).symm

/-- D-squares commute with the whole group. -/
private lemma dsq [Finite H] {d : H} (hd : L.D d) : central (d ^ 2) := by
  obtain ⟨c, hc, ho⟩ := L.inside
  intro w
  have h {w : H} := L.evenB hc ho (L.psq d) (fun _ hx => L.csB hd.2 hx) (w := w)
  by_cases he : L.q w ^ 2 = 1
  · exact h he
  simpa only [mul_inv_cancel_left] using (L.cs hd.1 hc).mul_right
    (h (evenDiff _ (oddSq _ (L.four w) he) ho))

/-- Write x as a product from A and B. Each factor contributes a
commutator of square one centralizing D, even after conjugation. -/
private lemma dbr [Finite H] {d : H} (hd : L.D d) (x : H) :
    ⁅x, d⁆ ^ 2 = 1 ∧ ∀ u, L.D u → Commute ⁅x, d⁆ u := by
  obtain ⟨c, hc, ho⟩ := L.inside
  have split : ∃ a b, L.p a = 1 ∧ L.q b = 1 ∧ x = a * b := by
    have e : ∃ a, L.p a = 1 ∧ L.q a = L.q x := by
      by_cases he : L.q x ^ 2 = 1
      · rcases evenCases _ he with h | h
        · exact ⟨1, map_one _, by rw [map_one, h]⟩
        · exact ⟨c ^ 2, L.psq _, by rw [map_pow, ho, h]⟩
      rcases evenCases _ (evenDiff _ (oddSq _ (L.four x) he) ho) with h | h
      · exact ⟨c, hc, by rw [map_mul, map_inv, inv_mul_eq_one] at h; exact h⟩
      · refine ⟨c * c ^ 2, by simp [hc], ?_⟩
        rw [map_mul, map_pow, ho, ← h, map_mul, map_inv, mul_inv_cancel_left]
    obtain ⟨a, ha, he⟩ := e
    exact ⟨a, a⁻¹ * x, ha, by rw [map_mul, map_inv, he, inv_mul_cancel], (mul_inv_cancel_left _ _).symm⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := split
  have cb := csPair L.csB hb hd.2
  have ca := csPair L.cs ha hd.1
  let v := a * ⁅b, d⁆ * a⁻¹
  have hv : ∀ u, L.D u → Commute v u := by
    intro u hu
    have h := (Commute.conj_iff (a := ⁅b, d⁆) (b := a⁻¹ * u * a) a).mpr
      (cb.2 _ (by simp [hu.2]))
    simpa [v, ← mul_assoc] using h
  have hv2 : v ^ 2 = 1 := by
    change (MulAut.conj a ⁅b, d⁆) ^ 2 = 1
    rw [← map_pow, cb.1, map_one]
  rw [commutatorElement_mul_left_eq_conj_mul]
  change (v * ⁅a, d⁆) ^ 2 = 1 ∧ _
  exact ⟨by rw [(hv _ (L.derived a d)).mul_pow, hv2, ca.1, one_mul],
    fun u hu => (hv _ hu).mul_left (ca.2 _ hu.1)⟩

private lemma mixed4 [Finite H] (x y : H) (h : L.p y = 1 ∨ L.D (x ^ 2)) :
    ⁅x, y⁆ ^ 4 = 1 := by
  have hh : ⁅x ^ 2, y⁆ ^ 2 = 1 := by
    rcases h with ha | hd
    · exact (csPair L.cs (L.psq _) ha).1
    · rw [← commutatorElement_inv, inv_pow, (L.dbr hd y).1, inv_one]
  have e : ⁅x ^ 2, y⁆ = ⁅x, ⁅x, y⁆⁆ * ⁅x, y⁆ ^ 2 := by
    rw [pow_two x, commutatorElement_mul_left_eq_conj_mul, ← MulAut.conj_apply,
        conj_eq_commutatorElement_mul, mul_assoc, ← pow_two]
  have hb := L.dbr (L.derived x y) x
  rwa [e, ((hb.2 _ (L.derived x y)).pow_right 2).mul_pow, hb.1, one_mul, ← pow_mul] at hh

/-- The order cutoff. The alternative central lift lets us descend without
taking a quotient, even when a generator of the cyclic image has high order. -/
private def cutoff (m : ℕ) : Prop :=
  (∃ c, L.p c = 1 ∧ L.q c ^ 2 = j ∧ (c ^ 2) ^ (2 ^ m) = 1) ∨
  (∃ y, L.p y = 1 ∧ L.q y = j ∧ central y ∧ y ^ (2 ^ m) = 1)

private lemma cutoffEx [Finite H] : ∃ m, L.cutoff m := by
  obtain ⟨c, hc, ho⟩ := L.inside
  obtain ⟨k, hk, n, hn⟩ := L.powerOdd ho
  exact ⟨n, .inl ⟨_, by simp [hc], hk, by rw [← pow_mul, Nat.mul_comm, pow_mul, hn, one_pow]⟩⟩

/-- At the least cutoff n = 2 ^ m, y is the chosen lift of j. We find
a root t in B outside A centralizing all roots in B. In particular all
roots in B are in D or in tD. -/
private structure Stage (m : ℕ) (y t : H) : Prop where
  ay : L.p y = 1
  jy : L.q y = j
  ry : y ^ (2 ^ m) = 1
  zy : ∀ a, L.p a = 1 → Commute y a
  lim : ∀ a, a ∈ roots L.p (2 ^ m) → L.q a ^ 2 = 1
  rt : t ∈ roots L.q (2 ^ m)
  qt : t ∈ quiet L.q (2 ^ m)
  nt : L.p t ≠ 1
  only : ∀ u ∈ roots L.q (2 ^ m), L.p u = 1 ∨ L.p u = L.p t

omit [IsKleinFour V] in
private lemma stage [Finite H] {m : ℕ} {y : H} (ay : L.p y = 1) (jy : L.q y = j)
    (ry : y ^ (2 ^ m) = 1) (zy : ∀ a, L.p a = 1 → Commute y a)
    (lim : ∀ a, a ∈ roots L.p (2 ^ m) → L.q a ^ 2 = 1) :
    ∃ t, L.Stage m y t := by
  let n := 2 ^ m
  let X := L.common n
  let E := roots L.p n
  let F := roots L.q n
  have split (a : H) (ha : a ∈ E) : a ∈ X ∨ y⁻¹ * a ∈ X := by
    rcases evenCases _ (lim _ ha) with h | h
    · exact .inl ⟨⟨ha.1, h⟩, ha.2⟩
    exact .inr ⟨⟨by simp [ay, ha.1], by rw [map_mul, map_inv, jy, h, inv_mul_cancel]⟩,
      by rw [(zy _ ha.1).inv_left.mul_pow, inv_pow, ry, ha.2, inv_one, one_mul]⟩
  have bound : F.ncard ≤ X.ncard + X.ncard :=
    (equiv_count L.iso.symm n).1.trans (cover X E y split)
  have ex : ∃ t ∈ F ∩ quiet L.q n, L.p t ≠ 1 := by
    by_contra! h
    have sub : F ∩ quiet L.q n ⊂ E ∩ quiet L.p n := by
      constructor
      · intro x hx
        have hp := h _ hx
        refine ⟨⟨hp, hx.1.2⟩, hp, ?_⟩
        intro z hz
        rcases split z hz with h' | h'
        · exact hx.2.2 z ⟨h'.1.2, h'.2⟩
        simpa only [mul_inv_cancel_left] using
          (zy _ hp).symm.mul_right (hx.2.2 _ ⟨h'.1.2, h'.2⟩)
      · intro hh
        have he := hh (show y ∈ E ∩ quiet L.p n from ⟨⟨ay, ry⟩, ay, fun _ ha => zy _ ha.1⟩)
        exact j1 (jy.symm.trans he.1.1)
    exact (Set.ncard_lt_ncard sub).not_ge (transport L.iso (fun _ hx => hx.1.1)
      (fun x hx => ⟨(trRoot L.iso n x).mp hx.1, trQuiet L.iso n x hx.2⟩))
  obtain ⟨t, ⟨ht, hq⟩, hp⟩ := ex
  have tf (x : H) (hx : x ∈ X) : t * x ∈ F :=
    ⟨by rw [map_mul, ht.1, hx.1.2, one_mul],
     by rw [(hq.2 x ⟨hx.1.2, hx.2⟩).mul_pow, ht.2, hx.2, one_mul]⟩
  have hne (x : H) (hx : x ∈ X) : t * x ∉ X := by
    intro he
    exact hp (by simpa [hx.1.1] using he.1.1)
  refine ⟨t, ay, jy, ry, zy, lim, ht, hq, hp, ?_⟩
  intro u hu
  let T := X ∪ (fun z => t * z) '' X
  have eq : T = F := by
    have sub : T ⊆ F := by
      rintro x (hx | ⟨z, hz, rfl⟩)
      · exact ⟨hx.1.2, hx.2⟩
      · exact tf z hz
    have d : Disjoint X ((fun z => t * z) '' X) :=
      Set.disjoint_left.mpr (by rintro _ he ⟨z, hz, rfl⟩; exact hne _ hz he)
    apply Set.eq_of_subset_of_ncard_le sub
    unfold T
    rw [Set.ncard_union_eq d, Set.ncard_image_of_injective _ (fun _ _ h => mul_left_cancel h)]
    exact bound
  rcases (show u ∈ T by rw [eq]; exact hu) with h | ⟨z, hz, rfl⟩
  · exact .inl h.1.1
  · exact .inr (by rw [map_mul, hz.1.1, mul_one])

private lemma sqProd {a b : H} (ha : Commute a ⁅a, b⁆) :
    (a * b) ^ 2 = ⁅a, b⁆⁻¹ * a ^ 2 * b ^ 2 := by
  calc
    _ = a * (⁅a, b⁆⁻¹ * a * b) * b := by rw [pow_two, commutatorElement_def]; group
    _ = _ := by rw [← mul_assoc a _ b, ← mul_assoc a _ a, ha.inv_right.eq, pow_two b]; group

private lemma fourthProd {a b : H} (ha : Commute a ⁅a, b⁆) (hb : Commute b ⁅a, b⁆)
    (h : Commute (a ^ 2) b) : (a * b) ^ 4 = a ^ 4 * b ^ 4 := by
  have he : ⁅a, b⁆ ^ 2 = 1 := by rw [ha.commutatorElement_pow_left, h.commutator_eq]
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sqProd ha, mul_assoc,
    ((ha.pow_left 2).mul_left (hb.pow_left 2)).symm.inv_left.mul_pow, inv_pow, he, inv_one,
    one_mul, (h.pow_right 2).mul_pow, pow_mul, pow_mul]

private lemma cross {a b : H} (h : ⁅a, b⁆ ^ 4 = 1)
    (ha : Commute a ⁅a, b⁆) (hb : Commute b ⁅b, a⁆) : ⁅a ^ 2, b⁆ = ⁅b ^ 2, a⁆ := by
  rw [← ha.commutatorElement_pow_left, ← hb.commutatorElement_pow_left,
    ← commutatorElement_inv a b, inv_pow, inv2 (show (⁅a, b⁆ ^ 2) ^ 2 = 1 by rw [← pow_mul]; exact h)]

omit [IsKleinFour V] in
private lemma rotD {a : H} (h : L.p a = 1) : L.p (L.rot.symm a) = 1 :=
  (L.stab _).mp (by rwa [MulEquiv.apply_symm_apply])

omit [IsKleinFour V] in
private lemma rotD2 {a : H} (h : L.p a = 1) : L.p (L.rot a) = 1 := (L.stab _).mpr h

private lemma prodA {t : H} (ht : L.p t ≠ 1) :
    L.p (t * L.rot t * L.rot (L.rot t)) = 1 := by
  rw [map_mul, map_mul, (L.cycle _ ht).2, IsKleinFour.mul_self]

private lemma commuteBracket {d c t : H}
    (h : Commute d t) (h' : Commute d (c * t * c⁻¹)) : Commute d ⁅c, t⁆ := by
  rw [commutatorElement_def]
  exact h'.mul_right h.inv_right

/-- Descent for n divisible by four. Put u = rot t and v = rot u.
The direction of u forces q u odd, as otherwise y adjusts u into B.
The only possible nontrivial value of [t², -] is k = [t², u]. If nontrivial,
k is fixed by rotation and the three commuting brackets [c, t], [c, u],
[c, v] would all square to k, whereas their product squares to 1.
Thus t² is central and u² supplies a central lift at half the cutoff. -/
private lemma high [Finite H] {m : ℕ} {y t : H} (s : L.Stage (m + 2) y t) :
    L.cutoff (m + 1) := by
  let r := L.rot
  let u := r t
  let v := r u
  let n := 2 ^ (m + 2)
  have ht := s.rt
  have hu : u ^ n = 1 := by unfold u; rw [← map_pow, ht.2, map_one]
  have at4 (a : H) (ha : a ^ 4 = 1) (hq : L.q a = 1) : Commute t a :=
    s.qt.2 _ ⟨hq, by rw [pow_add, Nat.mul_comm, pow_mul, show 2 ^ 2 = (4:ℕ) from rfl, ha, one_pow]⟩
  have cm (a x : H) (h : L.p x = 1 ∨ L.D (a ^ 2)) : Commute t ⁅a, x⁆ :=
    at4 _ (L.mixed4 _ _ h) (L.derived _ _).2
  have rotcm (a : H) (h : ∀ b x : H, L.p x = 1 → Commute a ⁅b, x⁆) :
      ∀ b x : H, L.p x = 1 → Commute (r a) ⁅b, x⁆ := by
    intro b x hx
    simpa only [r, map_commutatorElement, MulEquiv.apply_symm_apply] using
      bmap r (h (r.symm b) _ (L.rotD hx))
  have ct (b x : H) (hx : L.p x = 1) := cm b x (.inl hx)
  have cu := rotcm _ ct
  have cv := rotcm _ cu
  have odd : L.q u ^ 2 = j := by
    apply oddSq _ (L.four _)
    intro he
    have e : L.p u ≠ 1 := mt (L.stab _).mp s.nt
    have ne : L.p u ≠ L.p t := (L.cycle _ s.nt).1
    rcases evenCases _ he with h | h
    · exact ne ((s.only u ⟨h, hu⟩).resolve_left e)
    have hpow : (u * y) ^ n = 1 := by
      have hh := fourthProd (cu u y s.ay) (s.zy _ (L.derived u y).1) (s.zy _ (L.psq u)).symm
      have hn : n = 4 * 2 ^ m := by unfold n; rw [pow_add, Nat.mul_comm]; rfl
      have h' : (u * y) ^ n = u ^ n * y ^ n := by
        have hcomm : Commute (u ^ 4) (y ^ 4) := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
          exact ((s.zy _ (L.psq u)).symm.pow_left 2).pow_right _
        rw [hn, pow_mul, hh, hcomm.mul_pow]
        simp only [← pow_mul]
      rw [h', hu, s.ry, one_mul]
    have hh := s.only (u * y) ⟨by rw [map_mul, h, s.jy, ← pow_two, j2], hpow⟩
    rw [map_mul, s.ay, mul_one] at hh
    exact ne (hh.resolve_left e)
  have td : L.D (t ^ 2) := ⟨L.psq _, by rw [map_pow, ht.1, one_pow]⟩
  obtain ⟨c, hc, ho⟩ := L.inside
  let k := ⁅t ^ 2, u⁆
  have line (x : H) : ⁅t ^ 2, x⁆ = 1 ∨ ⁅t ^ 2, x⁆ = k := by
    have he (z : H) := L.evenB hc ho td.1 (fun _ hx => L.csB ht.1 hx) (w := z)
    by_cases h : L.q x ^ 2 = 1
    · exact .inl (he _ h).commutator_eq
    right
    rw [← commutatorElement_inv x, sameAction (he _ (evenDiff _ (oddSq _ (L.four x) h) odd)),
      commutatorElement_inv]
  have e : ⁅t ^ 2, c⁆ = k := by
    have h := L.evenB hc ho td.1 (fun _ hx => L.csB ht.1 hx) (evenDiff _ ho odd)
    rw [← commutatorElement_inv c, sameAction h, commutatorElement_inv]
  have zero : k = 1 := by
    by_contra hn
    have swap : ⁅u ^ 2, t⁆ = k :=
      (cross (L.mixed4 t u (.inr td)) (cm t u (.inr td))
        (by simpa only [map_commutatorElement, MulEquiv.apply_symm_apply] using
          bmap r (cm t (r.symm t) (.inr td)))).symm
    have fix : r k = k := by
      rcases line (r.symm t) with h | h
      · have hh := congrArg r h
        rw [map_commutatorElement, map_pow, MulEquiv.apply_symm_apply, map_one] at hh
        exact (hn (swap.symm.trans hh)).elim
      · have hh := congrArg r h
        rw [map_commutatorElement, map_pow, MulEquiv.apply_symm_apply] at hh
        exact hh.symm.trans swap
    have kc (a : H) (h : ⁅a ^ 2, c⁆ = k) (hc' : ∀ b x : H, L.p x = 1 → Commute (r a) ⁅b, x⁆) :
        ⁅(r a) ^ 2, c⁆ = k := by
      have hh := congrArg r h
      rw [map_commutatorElement, map_pow, fix] at hh
      have hd (z : H) (hz : L.D z) : Commute ((r a) ^ 2) z :=
        commutatorElement_eq_one_iff_commute.mp (by
          rw [← (hc' _ z hz.1).commutatorElement_pow_left, (L.dbr hz _).1])
      have hr : L.p (r c) = 1 := L.rotD2 hc
      have hodd : L.q (r c) ^ 2 = j := by
        apply oddSq _ (L.four _)
        intro he
        exact hn (hh.symm.trans (L.evenComm hc ho (L.psq _) hd hr he).commutator_eq)
      have hd' := L.evenComm hc ho (L.psq _) hd
        (show L.p ((r c)⁻¹ * c) = 1 by rw [map_mul, map_inv, hr, hc, inv_one, one_mul])
        (evenDiff _ ho hodd)
      rw [← commutatorElement_inv c, sameAction hd', commutatorElement_inv, hh]
    have e1 : ⁅u ^ 2, c⁆ = k := kc t e cu
    have e2 : ⁅v ^ 2, c⁆ = k := kc u e1 cv
    have f (a : H) (h : ∀ b x : H, L.p x = 1 → Commute a ⁅b, x⁆) (e' : ⁅a ^ 2, c⁆ = k) :
        ⁅c, a⁆ ^ 2 = k := by
      have eq := (h a c hc).commutatorElement_pow_left 2
      have hk := (csPair L.cs (L.psq a) hc).1
      rw [← commutatorElement_inv a, inv_pow, eq, inv2 hk, e']
    have dd (a b : H) (h : ∀ w x : H, L.p x = 1 → Commute b ⁅w, x⁆) :
        Commute ⁅c, a⁆ ⁅c, b⁆ := by
      apply commuteBracket
      · rw [← commutatorElement_inv a]; exact (h a c hc).symm.inv_left
      · have h' := h (c⁻¹ * a * c) c hc
        have eh := (Commute.conj_iff c).mpr h'
        rw [conjugate_commutatorElement, show c * (c⁻¹ * a * c) * c⁻¹ = a by group,
          mul_inv_cancel_right] at eh
        rw [← commutatorElement_inv a]; exact eh.symm.inv_left
    have cr (a b : H) (h : ∀ w x : H, L.p x = 1 → Commute a ⁅w, x⁆) :
        Commute a ⁅c, b⁆ := by rw [← commutatorElement_inv b]; exact (h b c hc).inv_right
    have h := (csPair L.cs hc (L.prodA s.nt)).1
    change ⁅c, t * u * v⁆ ^ 2 = 1 at h
    rw [bmul' ((cr t v ct).mul_left (cr u v cu)), bmul' (cr t u ct),
      ((dd t v cv).mul_left (dd u v cv)).mul_pow, (dd t u cu).mul_pow,
      f t ct e, f u cu e1, f v cv e2, ← pow_two] at h
    have hk : k ^ 2 = 1 := e ▸ (csPair L.cs td.1 hc).1
    rw [hk, one_mul] at h
    exact hn h
  have cen : central (t ^ 2) := fun x =>
    commutatorElement_eq_one_iff_commute.mp ((line x).elim id (fun e' => e'.trans zero))
  refine .inr ⟨u ^ 2, L.psq _, by rw [map_pow, odd], ?_, ?_⟩
  · intro x
    simpa only [map_pow, MulEquiv.apply_symm_apply] using bmap r (cen (r.symm x))
  · rw [← pow_mul, ← pow_succ']; exact hu

omit [IsKleinFour V] in
private lemma invRot {y t : H} (s : L.Stage 1 y t) :
    L.q (L.rot t) = j ∧ ¬ Commute y (L.rot t) := by
  have ht : (L.rot t) ^ 2 = 1 := by rw [← map_pow, show t ^ 2 = 1 from s.rt.2, map_one]
  have ne : L.p (L.rot t) ≠ 1 := mt (L.stab _).mp s.nt
  have h := (L.cycle _ s.nt).1
  have hj : L.q (L.rot t) = j := by
    rcases evenCases _ (by rw [← map_pow, ht, map_one] : L.q (L.rot t) ^ 2 = 1) with e | e
    · exact (h ((s.only _ ⟨e, ht⟩).resolve_left ne)).elim
    exact e
  refine ⟨hj, fun he => ?_⟩
  have eq := s.only (y * L.rot t) ⟨by rw [map_mul, s.jy, hj, ← pow_two, j2],
    by rw [he.mul_pow, s.ry, one_mul]; exact ht⟩
  rw [map_mul, s.ay, one_mul] at eq
  exact h (eq.resolve_left ne)

private structure Small (c t : H) : Prop extends L.Stage 1 (c ^ 2) t where
  ac : L.p c = 1
  oc : L.q c ^ 2 = j

private lemma reduce [Finite H] : ∃ c t, L.Small c t := by
  classical
  have ex := L.cutoffEx
  have h := Nat.find_spec ex
  have lim (a : H) (ha : a ∈ roots L.p (2 ^ Nat.find ex)) : L.q a ^ 2 = 1 := by
    by_contra hn
    cases hm : Nat.find ex with
    | zero =>
      have he := ha.2
      rw [hm, pow_zero, pow_one] at he
      simp [he] at hn
    | succ n =>
      apply Nat.find_min ex (show n < Nat.find ex by omega)
      exact .inl ⟨a, ha.1, oddSq _ (L.four _) hn, by rw [← pow_mul, ← pow_succ', ← hm]; exact ha.2⟩
  have step {y t : H} (hy : L.Stage (Nat.find ex) y t) : Nat.find ex = 1 := by
    cases hm : Nat.find ex with
    | zero =>
      have he := hy.ry
      rw [hm, pow_zero, pow_one] at he
      exact (j1 (by rw [← hy.jy, he, map_one])).elim
    | succ m =>
      cases m with
      | zero => rfl
      | succ m =>
        rw [hm] at hy
        exact (Nat.find_min ex (show m + 1 < Nat.find ex by omega) (L.high hy)).elim
  rcases h with ⟨c, hc, ho, hr⟩ | ⟨y, ha, hj, hz, hr⟩
  · obtain ⟨t, ht⟩ := L.stage (L.psq c) (by rwa [map_pow]) hr (fun _ hx => L.cs hc hx) lim
    rw [step ht] at ht
    exact ⟨c, t, ht, hc, ho⟩
  · obtain ⟨t, ht⟩ := L.stage ha hj hr (fun a _ => hz a) lim
    rw [step ht] at ht
    exact ((L.invRot ht).2 (hz _)).elim

/-! ### The involution cutoff

X is the set of elements of D killed by two. We will use two cardinality
bounds from the isomorphism: one for the image J of Y = X ∩ Z(D) under
[c, -], the other for the action of the centralizer of X in D on t. -/

private abbrev X := L.common 2
private def xc (a : H) := ∀ x ∈ L.X, Commute a x
private def Y : Set H := {x | x ∈ L.X ∧ ∀ d, L.D d → Commute x d}
private def J (c : H) : Set H := (fun x => ⁅c, x⁆) '' L.Y

omit [IsKleinFour V] in
private lemma oneX : (1 : H) ∈ L.X := ⟨⟨map_one _, map_one _⟩, one_pow _⟩
omit [IsKleinFour V] in
private lemma oneY : (1 : H) ∈ L.Y := ⟨L.oneX, fun _ _ => Commute.one_left _⟩
omit [IsKleinFour V] in
private lemma oneJ (c : H) : (1 : H) ∈ L.J c := ⟨1, L.oneY, commutatorElement_one_right _⟩
omit [IsKleinFour V] in
private lemma mulX {x y : H} (hx : x ∈ L.X) (hy : y ∈ L.X) (h : Commute x y) :
    x * y ∈ L.X :=
  ⟨⟨by rw [map_mul, hx.1.1, hy.1.1, one_mul], by rw [map_mul, hx.1.2, hy.1.2, one_mul]⟩,
    by rw [h.mul_pow, hx.2, hy.2, one_mul]⟩

omit [IsKleinFour V] in
private lemma xcbr {b : H} (h : L.xc b) (a : H) : L.xc ⁅a, b⁆ := by
  intro x hx
  have hh : a⁻¹ * x * a ∈ L.X := by
    refine ⟨⟨by simp [hx.1.1], by simp [hx.1.2]⟩, ?_⟩
    rw [show a⁻¹ * x * a = MulAut.conj a⁻¹ x by simp, ← map_pow, hx.2, map_one]
  have e := (Commute.conj_iff a).mpr (h _ hh)
  rw [show a * (a⁻¹ * x * a) * a⁻¹ = x by group] at e
  rw [commutatorElement_def]
  exact e.mul_left (h x hx).inv_left

namespace Small
variable {L} {c t : H} (s : L.Small c t)
include s

omit [IsKleinFour V] in
private lemma ts : t ^ 2 = 1 := s.rt.2
omit [IsKleinFour V] in
private lemma ys : (c ^ 2) ^ 2 = 1 := s.ry
omit [IsKleinFour V] in
private lemma uj : L.q (L.rot t) = j := (L.invRot s.toStage).1
omit [IsKleinFour V] in
private lemma tx : L.xc t := fun _ hx => s.qt.2 _ ⟨hx.1.2, hx.2⟩

omit [IsKleinFour V] in
private lemma rotX {x : H} (hx : x ∈ L.X) : L.rot x ∈ L.X := by
  have hr : L.rot x ^ 2 = 1 := by rw [← map_pow, hx.2, map_one]
  have ha := L.rotD2 hx.1.1
  refine ⟨⟨ha, ?_⟩, hr⟩
  rcases evenCases _ (by rw [← map_pow, hr, map_one] : L.q (L.rot x) ^ 2 = 1) with e | e
  · exact e
  have hh := s.only (L.rot t * L.rot x)
    ⟨by rw [map_mul, s.uj, e, ← pow_two, j2], by
      change (L.rot t * L.rot x) ^ 2 = 1
      rw [← map_mul, ← map_pow, (s.tx _ hx).mul_pow,
          hx.2, s.ts, one_mul, map_one]⟩
  rw [map_mul, ha, mul_one] at hh
  exact ((L.cycle _ s.nt).1 (hh.resolve_left (mt (L.stab _).mp s.nt))).elim

variable [Finite H]

omit [IsKleinFour V] in
private lemma rotBack {x : H} (hx : x ∈ L.X) : L.rot.symm x ∈ L.X := by
  have he : L.rot '' L.X = L.X := Set.eq_of_subset_of_ncard_le
    (by rintro _ ⟨y, hy, rfl⟩; exact s.rotX hy)
    (by rw [Set.ncard_image_of_injective _ L.rot.injective])
  obtain ⟨y, hy, rfl⟩ := (show x ∈ L.rot '' L.X by rwa [he])
  rwa [MulEquiv.symm_apply_apply]

omit [IsKleinFour V] in
private lemma rotXC {x : H} (h : L.xc x) : L.xc (L.rot x) := by
  intro z hz
  simpa only [MulEquiv.apply_symm_apply] using bmap L.rot (h _ (s.rotBack hz))

private lemma aComm {a b : H} (ha : L.p a = 1) (hb : L.p b = 1) : central ⁅a, b⁆ := by
  have h := csPair L.cs ha hb
  have hX : ⁅a, b⁆ ∈ L.X := ⟨L.derived _ _, h.1⟩
  exact L.gen s.nt h.2 (s.tx _ hX).symm (s.rotXC s.tx _ hX).symm

private lemma evenSq {x : H} (ha : L.p x = 1) (he : L.q x ^ 2 = 1) : central (x ^ 2) := by
  rcases evenCases _ he with h | h
  · exact L.dsq ⟨ha, h⟩
  have hd : L.D (x * c ^ 2) := ⟨by rw [map_mul, ha, s.ay, one_mul],
    by rw [map_mul, h, s.jy, ← pow_two, j2]⟩
  have hh := L.dsq hd
  rwa [(s.zy x ha).symm.mul_pow, s.ys, mul_one] at hh

private lemma oddSqDiff {a : H} (ha : L.p a = 1) (ho : L.q a ^ 2 = j) :
    central ((c ^ 2)⁻¹ * a ^ 2) := by
  let d := c⁻¹ * a
  have hd : L.p d = 1 := by simp [d, ha, s.ac]
  have h := s.evenSq hd (evenDiff _ ho s.oc)
  have he : (c ^ 2)⁻¹ * a ^ 2 = ⁅c, d⁆⁻¹ * d ^ 2 := by
    have e : a ^ 2 = ⁅c, d⁆⁻¹ * c ^ 2 * d ^ 2 := by
      simpa only [d, mul_inv_cancel_left] using sqProd (s.aComm s.ac hd c).symm
    rw [e, ((s.aComm s.ac hd (c ^ 2)).inv_left).eq]
    group
  rw [he]
  exact fun z => (s.aComm s.ac hd z).inv_left.mul_left (h z)

omit [IsKleinFour V] [Finite H] in
private lemma nonCentral : ¬central (c ^ 2) := fun h => (L.invRot s.toStage).2 (h _)

/-- In A, odd lifts are exactly those with noncentral square in H. -/
private lemma oddRot {a : H} (ha : L.p a = 1) (ho : L.q a ^ 2 = j) : L.q (L.rot a) ^ 2 = j := by
  apply oddSq _ (L.four _)
  intro he
  have hh := s.evenSq (L.rotD2 ha) he
  apply s.nonCentral
  intro z
  have h : Commute (a ^ 2) z := by
    simpa only [map_pow, MulEquiv.symm_apply_apply] using bmap L.rot.symm (hh (L.rot z))
  simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_inv] using
    ((s.oddSqDiff ha ho z).mul_left h.inv_left).inv_left

private lemma evenRotBack {a : H} (ha : L.p a = 1) (he : L.q a ^ 2 = 1) :
    L.q (L.rot.symm a) ^ 2 = 1 := by
  by_contra hn
  have h := s.oddRot (L.rotD ha) (oddSq _ (L.four _) hn)
  rw [MulEquiv.apply_symm_apply, he] at h
  exact j1 h.symm

private lemma rotY {x : H} (hx : x ∈ L.Y) : L.rot x ∈ L.Y := by
  refine ⟨s.rotX hx.1, ?_⟩
  intro d hd
  have h := L.evenComm s.ac s.oc hx.1.1.1 hx.2 (L.rotD hd.1)
    (s.evenRotBack hd.1 (by rw [hd.2, one_pow]))
  simpa only [MulEquiv.apply_symm_apply] using bmap L.rot h

/-- B acts on X just as D does, since the rotated representatives, adjusted
by the central square to lie in B, commute with X. -/
private lemma rep {b : H} (hb : L.q b = 1) :
    ∃ a d, L.xc a ∧ L.D d ∧ b = a * d := by
  have ex : ∃ a, L.xc a ∧ L.p a = L.p b ∧ L.q a = 1 := by
    let u := L.rot t * c ^ 2
    have ux : L.xc u := fun x hx => (s.rotXC s.tx _ hx).mul_left (s.zy x hx.1.1)
    have up : L.p u = L.p (L.rot t) := by unfold u; rw [map_mul, s.ay, mul_one]
    have uq : L.q u = 1 := by unfold u; rw [map_mul, s.uj, s.jy, ← pow_two, j2]
    rcases L.chooseDir s.nt b with h | h | h | h
    · exact ⟨1, fun x _ => Commute.one_left x, by rw [map_one, h], map_one _⟩
    · exact ⟨t, s.tx, h.symm, s.rt.1⟩
    · exact ⟨u, ux, up.trans h.symm, uq⟩
    · exact ⟨t * u, fun _ hx => (s.tx _ hx).mul_left (ux _ hx),
        by rw [map_mul, up, ← (L.cycle _ s.nt).2, h], by rw [map_mul, uq, s.rt.1, one_mul]⟩
  obtain ⟨a, ha, hp, hq⟩ := ex
  exact ⟨a, a⁻¹ * b, ha, ⟨by rw [map_mul, map_inv, hp, inv_mul_cancel], by simp [hq, hb]⟩,
    (mul_inv_cancel_left _ _).symm⟩

private lemma centY {x : H} (hx : x ∈ L.Y) (b : H) (hb : L.q b = 1) : Commute x b := by
  obtain ⟨a, d, ha, hd, rfl⟩ := s.rep hb
  exact (ha _ hx.1).symm.mul_right (hx.2 d hd)

end Small

private lemma lineBound [Finite H] {S T : Set H} (z : H) (h : S.Nonempty)
    (hs : S ⊆ T) (hz : ∀ a ∈ S, Commute a z)
    (bound : T.ncard ≤ S.ncard + S.ncard)
    {u v : H} (hu : ∀ x ∈ S, u * x ∈ T) (hv : ∀ x ∈ S, v * x ∈ T)
    (nu : ⁅u, z⁆ ≠ 1) (nv : ⁅v, z⁆ ≠ 1) : ⁅u, z⁆ = ⁅v, z⁆ := by
  have eq (a x : H) (hx : x ∈ S) : ⁅a * x, z⁆ = ⁅a, z⁆ := by
    rw [commutatorElement_mul_left_eq_conj_mul, (hz x hx).commutator_eq, mul_one, mul_inv_cancel, one_mul]
  by_contra hn
  apply three S T u v h hs hu hv _ _ _ bound
  · intro x hx hh
    exact nu ((eq u x hx).symm.trans (hz _ hh).commutator_eq)
  · intro x hx hh
    exact nv ((eq v x hx).symm.trans (hz _ hh).commutator_eq)
  · intro x hx y hy he
    exact hn (by rw [← eq u x hx, ← eq v y hy, he])

private def zInv (p : H →* P) : Set H :=
  {x | x ∈ roots p 2 ∧ ∀ z, p z = 1 → Commute x z}

private lemma trZ [Finite H] {p : H →* P} {q : H →* Q} (f : p.ker ≃* q.ker) :
    (zInv p).ncard ≤ (zInv q).ncard := by
  apply transport f (fun _ hx => hx.1.1)
  intro x hx
  refine ⟨(trRoot f 2 x).mp hx.1, ?_⟩
  intro z hz
  obtain ⟨u, hu⟩ := f.surjective (⟨z, hz⟩ : q.ker)
  rw [← show (f u : H) = z from congrArg Subtype.val hu]
  have hc : Commute x u := Subtype.ext (hx.2 _ u.property).eq
  exact congrArg Subtype.val (hc.map f).eq

namespace Small
variable {L} {c t : H} (s : L.Small c t) [Finite H]
include s

omit [IsKleinFour V] [Finite H] in
private lemma splitA {x : H} (hx : x ∈ roots L.p 2) :
    x ∈ L.X ∨ (c ^ 2)⁻¹ * x ∈ L.X := by
  rcases evenCases _ (s.lim x hx) with h | h
  · exact .inl ⟨⟨hx.1, h⟩, hx.2⟩
  exact .inr ⟨⟨by simp [s.ay, hx.1], by rw [map_mul, map_inv, s.jy, h, inv_mul_cancel]⟩,
    by rw [(s.zy _ hx.1).inv_left.mul_pow, inv_pow, s.ys, hx.2, inv_one, one_mul]⟩

private lemma uniqJ {x y : H} (hx : x ∈ L.J c) (hy : y ∈ L.J c)
    (nx : x ≠ 1) (ny : y ≠ 1) : x = y := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  let S := L.Y ∩ zInv L.p
  have sub : L.Y ⊆ zInv L.q := fun _ h => ⟨⟨h.1.1.2, h.1.2⟩, s.centY h⟩
  have bound : L.Y.ncard ≤ S.ncard + S.ncard := by
    apply (Set.ncard_le_ncard sub).trans
    apply (trZ L.iso.symm).trans
    apply cover S _ (c ^ 2)
    intro x hx
    rcases s.splitA hx.1 with h | h
    · exact .inl ⟨⟨h, fun d hd => hx.2 d hd.1⟩, hx⟩
    have hc (z : H) (hz : L.p z = 1) :=
      (s.zy z hz).inv_left.mul_left (hx.2 z hz)
    exact .inr ⟨⟨h, fun d hd => hc d hd.1⟩, ⟨h.1.1, h.2⟩, hc⟩
  have act (a : H) (ha : a ∈ L.Y) (b : H) (hb : b ∈ S) : a * b ∈ L.Y :=
    ⟨L.mulX ha.1 hb.1.1 (ha.2 _ hb.1.1.1), fun _ h => (ha.2 _ h).mul_left (hb.1.2 _ h)⟩
  have h1 : (1 : H) ∈ S := ⟨L.oneY, one_roots _ _, fun _ _ => Commute.one_left _⟩
  have aux {a : H} (h : ⁅c, a⁆ ≠ 1) : ⁅a, c⁆ ≠ 1 := fun e => h
    (by rw [← commutatorElement_inv, e, inv_one])
  have eq := lineBound c ⟨1, h1⟩ (fun _ h => h.1) (fun _ h => h.2.2 _ s.ac)
    bound (act u hu) (act v hv) (aux nx) (aux ny)
  change ⁅c, u⁆ = ⁅c, v⁆
  rw [← commutatorElement_inv, eq, commutatorElement_inv]

private lemma fixJ {x : H} (hx : x ∈ L.J c) : L.rot x = x := by
  by_cases hn : x = 1
  · simp [hn]
  refine s.uniqJ ?_ hx (fun h => hn (L.rot.injective (h.trans (map_one _).symm))) hn
  obtain ⟨y, hy, rfl⟩ := hx
  have hr := s.rotY hy
  have h := L.evenComm s.ac s.oc hr.1.1.1 hr.2
    (show L.p (c⁻¹ * L.rot c) = 1 by rw [map_mul, map_inv, s.ac, L.rotD2 s.ac, inv_one, one_mul])
    (evenDiff _ (s.oddRot s.ac s.oc) s.oc)
  exact ⟨_, hr, by rw [map_commutatorElement, sameAction h]⟩

/-- Compare the two actions on the involutions by counting centralizers.
In B, restricting to X loses a factor of at most two. -/
private lemma lineT {x y : H} (hx : L.D x) (hy : L.D y) (cx : L.xc x) (cy : L.xc y)
    (nx : ⁅x, t⁆ ≠ 1) (ny : ⁅y, t⁆ ≠ 1) : ⁅x, t⁆ = ⁅y, t⁆ := by
  let U : Set H := {a | L.D a ∧ L.xc a}
  let T : Set H := {a | L.q a = 1 ∧ L.xc a}
  let S := quiet L.q 2
  have lo : U.ncard + U.ncard ≤ S.ncard := by
    apply le_trans _ (transport L.iso (S := quiet L.p 2) (fun _ h => h.1) (trQuiet L.iso 2))
    have act (a : H) (ha : a ∈ U) : a ∈ quiet L.p 2 := by
      refine ⟨ha.1.1, ?_⟩
      intro z hz
      rcases s.splitA hz with h | h
      · exact ha.2 _ h
      simpa only [mul_inv_cancel_left] using (s.zy _ ha.1.1).symm.mul_right (ha.2 _ h)
    apply twice U _ (c ^ 2) (fun _ h => act _ h)
    · intro a ha
      exact ⟨by rw [map_mul, s.ay, ha.1.1, one_mul],
        fun z hz => (s.zy _ hz.1).mul_left ((act a ha).2 _ hz)⟩
    · intro a ha h
      exact j1 (by simpa [ha.1.2, s.jy] using h.1.2)
  have hc (u : H) (hu : L.q u = 1) (h : L.xc u) (x : H) (hx : x ∈ T) : u⁻¹ * x ∈ T :=
    ⟨by simp [hu, hx.1], fun _ he => (h _ he).inv_left.mul_left (hx.2 _ he)⟩
  let W : Set H := {a | a ∈ T ∧ (L.p a = 1 ∨ L.p a = L.p t)}
  have w : W.ncard ≤ U.ncard + U.ncard := by
    apply cover U W t
    intro a ha
    rcases ha.2 with h | h
    · exact .inl ⟨⟨h, ha.1.1⟩, ha.1.2⟩
    have he := hc _ s.rt.1 s.tx _ ha.1
    exact .inr ⟨⟨by rw [map_mul, map_inv, h, inv_mul_cancel], he.1⟩, he.2⟩
  have b : T.ncard ≤ W.ncard + W.ncard := by
    let u := L.rot t * c ^ 2
    have up : L.p u = L.p (L.rot t) := by unfold u; rw [map_mul, s.ay, mul_one]
    have uq : L.q u = 1 := by unfold u; rw [map_mul, s.uj, s.jy, ← pow_two, j2]
    have ux : L.xc u := fun z hz => (s.rotXC s.tx _ hz).mul_left (s.zy _ hz.1.1)
    apply cover W T u
    intro a ha
    have he := hc _ uq ux _ ha
    rcases L.chooseDir s.nt a with h | h | h | h
    · exact .inl ⟨ha, .inl h⟩
    · exact .inl ⟨ha, .inr h⟩
    · exact .inr ⟨he, .inl (by rw [map_mul, map_inv, h, up, inv_mul_cancel])⟩
    · right
      refine ⟨he, .inr ?_⟩
      have hh := IsKleinFour.inv_eq_self (L.p t * L.p (L.rot t))
      rw [mul_inv_rev, IsKleinFour.inv_eq_self, IsKleinFour.inv_eq_self] at hh
      rw [map_mul, map_inv, up, h, (L.cycle _ s.nt).2, ← hh, inv_mul_cancel_left]
  have sub : S ⊆ T := fun _ h => ⟨h.1, fun _ hz => h.2 _ ⟨hz.1.2, hz.2⟩⟩
  have act (a : H) (ha : L.D a) (ca : L.xc a) (z : H) (hz : z ∈ S) : a * z ∈ T :=
    ⟨by rw [map_mul, ha.2, hz.1, one_mul], fun _ he => (ca _ he).mul_left ((sub hz).2 _ he)⟩
  exact lineBound (S := S) t ⟨1, map_one _, fun _ _ => Commute.one_left _⟩ sub
    (fun _ h => h.2 _ s.rt) (by omega) (act x hx cx) (act y hy cy) nx ny

omit [IsKleinFour V] [Finite H] in
private lemma vj : L.q (L.rot (L.rot t)) = j := by
  have hn : L.p (L.rot t) ≠ 1 := mt (L.stab _).mp s.nt
  have h : (L.rot (L.rot t)) ^ 2 = 1 := by rw [← map_pow, ← map_pow, s.ts, map_one, map_one]
  rcases evenCases _ (by rw [← map_pow, h, map_one] : L.q (L.rot (L.rot t)) ^ 2 = 1) with e | e
  · have eq := (s.only _ ⟨e, h⟩).resolve_left (mt (L.stab _).mp hn)
    rw [(L.cycle _ s.nt).2] at eq
    exact (hn (mul_left_cancel (eq.trans (mul_one _).symm))).elim
  exact e

omit [Finite H] in
private lemma prodD : L.D (t * L.rot t * L.rot (L.rot t)) :=
  ⟨L.prodA s.nt, by rw [map_mul, map_mul, s.rt.1, s.uj, s.vj, one_mul, ← pow_two, j2]⟩

omit [Finite H] in
private lemma dY {b d : H} (he : L.q b ^ 2 = 1) (hd : L.D d) : ⁅b, d⁆ ∈ L.Y := by
  obtain ⟨a, ha, eq⟩ : ∃ a, L.q a = 1 ∧ ⁅a, d⁆ = ⁅b, d⁆ := by
    rcases evenCases _ he with h | h
    · exact ⟨b, h, rfl⟩
    exact ⟨b * c ^ 2, by rw [map_mul, h, s.jy, ← pow_two, j2],
      by rw [commutatorElement_mul_left_eq_conj_mul, (s.zy d hd.1).commutator_eq,
        mul_one, mul_inv_cancel, one_mul]⟩
  rw [← eq]
  have e := csPair L.csB ha hd.2
  exact ⟨⟨L.derived _ _, e.1⟩, fun _ h => e.2 _ h.2⟩

/-- Compare the two orders of conjugation on D. -/
private lemma mixedJ {b d : H} (he : L.q b ^ 2 = 1) (hb : L.xc b) (hd : L.D d) :
    ⁅⁅c, b⁆, d⁆ ∈ L.J c := by
  have hy := s.dY he hd
  have hx := L.xcbr hb c
  have ha := s.aComm s.ac hd.1
  have eq : c * b = ⁅c, b⁆ * (b * c) := by rw [commutatorElement_def]; group
  have e := congrArg (fun z => ⁅z, d⁆) eq
  change ⁅c * b, d⁆ = ⁅⁅c, b⁆ * (b * c), d⁆ at e
  have h1 := hx _ hy.1
  have h2 := ha ⁅c, b⁆
  have h3 := s.aComm (L.derived c b).1 hd.1
  rw [commutatorElement_mul_left_eq_conj_mul c, ← MulAut.conj_apply, conj_eq_commutatorElement_mul] at e
  have hc : Commute ⁅c, b⁆ ⁅b * c, d⁆ := by
    rw [bmul (ha b).symm]
    exact h2.symm.mul_right h1
  rw [bmul hc, bmul (ha b).symm, (ha ⁅b, d⁆).eq,
    (h3 (⁅b, d⁆ * ⁅c, d⁆)).symm.eq, mul_assoc] at e
  exact ⟨_, hy, mul_right_cancel e⟩

private lemma zCent (b : H) : central ⁅c ^ 2, b⁆ ∧ ⁅c ^ 2, b⁆ ^ 2 = 1 := by
  let a := b * c * b⁻¹
  have ha : L.p a = 1 := by simp [a, s.ac]
  have eq : ⁅c ^ 2, b⁆ = c ^ 2 * (a ^ 2)⁻¹ := by
    change ⁅c ^ 2, b⁆ = c ^ 2 * (MulAut.conj b c ^ 2)⁻¹
    rw [← map_pow, MulAut.conj_apply, commutatorElement_def]
    group
  have h2 : (a ^ 2) ^ 2 = 1 := by
    change ((MulAut.conj b c) ^ 2) ^ 2 = 1
    rw [← map_pow, ← map_pow, s.ys, map_one]
  have e : ⁅c ^ 2, b⁆ ^ 2 = 1 := by
    rw [eq, ((s.zy _ (L.psq a)).inv_right).mul_pow, s.ys, inv_pow, h2, inv_one, one_mul]
  have hX : ⁅c ^ 2, b⁆ ∈ L.X := ⟨L.derived _ _, e⟩
  refine ⟨L.gen s.nt ?_ (s.tx _ hX).symm (s.rotXC s.tx _ hX).symm, e⟩
  intro x hx
  rw [eq]
  exact (s.zy x hx).mul_left (L.cs ha hx).inv_left

private lemma zRot (b : H) : L.rot ⁅c ^ 2, b⁆ = ⁅c ^ 2, L.rot b⁆ := by
  rw [map_commutatorElement, map_pow]
  exact sameAction (s.oddSqDiff (L.rotD2 s.ac) (s.oddRot s.ac s.oc) _).symm

private lemma zProd :
    ⁅c ^ 2, t⁆ * ⁅c ^ 2, L.rot t⁆ * ⁅c ^ 2, L.rot (L.rot t)⁆ = 1 := by
  have h := (s.zy _ s.prodD.1).commutator_eq
  rwa [bmul' ((s.zCent _).1 _).symm, bmul' ((s.zCent _).1 _).symm] at h

/-- We do not assume c fixed by rotation. Changing one odd lift in A
to another only changes the mixed bracket by an involution (or 1) in X
which commutes with the bracket. -/
private lemma kRot {b : H} (hb : L.xc b) (he : L.q (L.rot b) ^ 2 = 1) :
    L.rot (⁅c, b⁆ ^ 2) = ⁅c, L.rot b⁆ ^ 2 := by
  let w := c⁻¹ * L.rot c
  let u := L.rot b
  have hw : L.p w = 1 := by simp [w, s.ac, L.rotD2 s.ac]
  have hw' : L.q w ^ 2 = 1 := evenDiff _ (s.oddRot s.ac s.oc) s.oc
  have hx : ⁅w, u⁆ ∈ L.X := by
    refine ⟨L.derived _ _, ?_⟩
    rcases evenCases _ hw' with h | h
    · rw [← commutatorElement_inv, inv_pow, (s.dY he ⟨hw, h⟩).1.2, inv_one]
    have hd : L.D (w * c ^ 2) := ⟨by rw [map_mul, hw, s.ay, one_mul],
      by rw [map_mul, h, s.jy, ← pow_two, j2]⟩
    have e : ⁅w * c ^ 2, u⁆ ^ 2 = 1 := by
      rw [← commutatorElement_inv, inv_pow, (s.dY he hd).1.2, inv_one]
    rw [bmul ((s.zCent u).1 w).symm, ((s.zCent u).1 _).mul_pow, (s.zCent u).2, one_mul] at e
    exact e
  have hc : c * ⁅w, u⁆ * c⁻¹ ∈ L.X := by
    refine ⟨⟨by simp [hx.1.1], by simp [hx.1.2]⟩, ?_⟩
    change (MulAut.conj c ⁅w, u⁆) ^ 2 = 1
    rw [← map_pow, hx.2, map_one]
  rw [map_pow, map_commutatorElement]
  change ⁅L.rot c, u⁆ ^ 2 = ⁅c, u⁆ ^ 2
  rw [show L.rot c = c * w by unfold w; group, commutatorElement_mul_left_eq_conj_mul,
    (L.xcbr (s.rotXC hb) c _ hc).symm.mul_pow, hc.2, one_mul]

omit s [Finite H] [IsKleinFour V] in
private lemma column {b : H} (ht : b ^ 2 = 1) :
    ⁅⁅c, b⁆, b⁆ = ⁅c, b⁆ ^ 2 := by
  rw [commutatorElement_def ⁅c, b⁆, commutatorElement_def, inv2 ht, pow_two]
  have hb : ∀ a : H, b * (b * a) = a := fun a => by rw [← mul_assoc, ← pow_two, ht, one_mul]
  simp only [mul_inv_rev, inv_inv, inv2 ht, mul_assoc, hb]

end Small

private lemma cflip {a b : H} (h : central ⁅a, b⁆) : central ⁅b, a⁆ := by
  rw [← commutatorElement_inv]
  exact fun z => (h z).inv_left

private lemma cswitch {a b c : H} (h : central ⁅a, c⁆) (h' : central ⁅b, c⁆) :
    central ⁅a * b, c⁆ := by
  rw [bmul (h' _).symm]
  exact fun z => (h' z).mul_left (h z)

private lemma doubleBr {c a b w : H} (ha : central ⁅a, ⁅c, b⁆⁆) (hw : central ⁅w, ⁅c, b⁆⁆) :
    ⁅w, ⁅c, a * b⁆⁆ = ⁅w, ⁅c, a⁆⁆ * ⁅w, ⁅c, b⁆⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj c, mul_assoc ⁅c, a⁆ a, mul_assoc,
    ← MulAut.conj_apply, conj_eq_commutatorElement_mul, ← mul_assoc, bmul' (hw _).symm,
    bmul' (x := w) (y := ⁅c, a⁆) (z := ⁅a, ⁅c, b⁆⁆)
      (by rw [(ha w).symm.commutator_eq]; exact Commute.one_right _),
    (ha w).symm.commutator_eq, mul_one]

private lemma squareBr (c a : H) :
    ⁅c ^ 2, a⁆ = ⁅c, ⁅c, a⁆⁆ * ⁅c, a⁆ ^ 2 := by
  rw [pow_two c, commutatorElement_mul_left_eq_conj_mul, ← MulAut.conj_apply,
    conj_eq_commutatorElement_mul, mul_assoc, ← pow_two]

private lemma shuffle {a b c x y z : H} (h : a * b * c = 1)
    (hx : central x) (hy : central y) :
    a * x * (b * y) * (c * z) = x * y * z := by
  have e (u v w z : H) (hw : central w) : u * w * (v * z) = u * v * (w * z) := by
    rw [mul_assoc u w, ← mul_assoc w v, (hw v).eq, mul_assoc v, ← mul_assoc u v]
  rw [e a b x y hx, e (a * b) c (x * y) z (fun a => (hx a).mul_left (hy a)), h, one_mul]

private lemma moving {r : MulAut H} {a b d : H} (ha : a ^ 2 = 1)
    (hn : a ≠ 1) (ab : r a = b) (bd : r b = d) (hp : a * b * d = 1) :
    r a ≠ a ∧ r b ≠ b ∧ r d ≠ d := by
  have back {x y : H} (he : r x = y) (hf : r y = y) : r x = x :=
    r.injective (by rw [he, hf])
  have h : r a ≠ a := by
    intro he
    have e := ab.symm.trans he
    have e' : d = a := by rw [← bd, e, he]
    rw [e, e', ← pow_two, ha, one_mul] at hp
    exact hn hp
  exact ⟨h, fun e => h (back ab e), fun e => h (back ab (back bd e))⟩

namespace Small
variable {L} {c t : H} (s : L.Small c t) [Finite H]
include s

private lemma movJ {a b d : H} (ha : a ^ 2 = 1)
    (hn : a ≠ 1) (ab : L.rot a = b) (bd : L.rot b = d) (hp : a * b * d = 1) :
    a ∉ L.J c ∧ b ∉ L.J c ∧ d ∉ L.J c := by
  have h := moving ha hn ab bd hp
  exact ⟨fun h' => h.1 (s.fixJ h'), fun h' => h.2.1 (s.fixJ h'), fun h' => h.2.2 (s.fixJ h')⟩

set_option maxHeartbeats 800000 in
/-- If the mixed bracket has nontrivial square, each column of
[[c, tᵢ], tⱼ] takes values in the line generated by its diagonal.
The row products lie in J. The product identity for the three diagonal
entries then forces the first column to be constant and nontrivial,
contradicting the identity obtained by bracketing [c, t₀t₁t₂] with t₀. -/
private lemma kZero : ⁅c, t⁆ ^ 2 = 1 := by
  by_contra hn
  let r := L.rot
  let u := r t
  let v := r u
  let d := ⁅c, t⁆
  let e := ⁅c, u⁆
  let f := ⁅c, v⁆
  let i := d ^ 2
  let j' := e ^ 2
  let k := f ^ 2
  have us : u ^ 2 = 1 := by unfold u; rw [← map_pow, s.ts, map_one]
  have vs : v ^ 2 = 1 := by unfold v; rw [← map_pow, us, map_one]
  have ux : L.xc u := s.rotXC s.tx
  have vx : L.xc v := s.rotXC ux
  have dx : L.xc d := L.xcbr s.tx _
  have ex : L.xc e := L.xcbr ux _
  have fx : L.xc f := L.xcbr vx _
  have hi : i ≠ 1 := hn
  have ij : r i = j' := s.kRot s.tx (by rw [← map_pow, show L.rot t ^ 2 = 1 from us, map_one])
  have jk : r j' = k := s.kRot ux (by rw [← map_pow, show L.rot u ^ 2 = 1 from vs, map_one])
  have ic : central i := L.dsq (L.derived c t)
  have jc : central j' := L.dsq (L.derived c u)
  have kc : central k := L.dsq (L.derived c v)
  have isq : i ^ 2 = 1 := by
    change (⁅c, t⁆ ^ 2) ^ 2 = 1
    rw [← pow_mul, ← commutatorElement_inv, inv_pow, L.mixed4 _ _ (.inl s.ac), inv_one]
  have jsq : j' ^ 2 = 1 := by rw [← ij, ← map_pow, isq, map_one]
  have ksq : k ^ 2 = 1 := by rw [← jk, ← map_pow, jsq, map_one]
  let col (a z : H) := ∀ w b : H, L.xc b → ⁅⁅w, b⁆, a⁆ = 1 ∨ ⁅⁅w, b⁆, a⁆ = z
  have ct : col t i := by
    intro w b hb
    by_cases h : ⁅⁅w, b⁆, t⁆ = 1
    · exact .inl h
    exact .inr ((s.lineT (L.derived _ _) (L.derived c t) (L.xcbr hb w) dx h
      (by rw [column s.ts]; exact hi)).trans (column s.ts))
  have nextCol (a z : H) (h : col a z) : col (r a) (r z) := by
    intro w b hb
    have hx : L.xc (r.symm b) := by
      intro x hx
      simpa only [r, MulEquiv.symm_apply_apply] using bmap r.symm (hb _ (s.rotX hx))
    rcases h (r.symm w) (r.symm b) hx with h' | h'
    · left
      simpa only [map_commutatorElement, MulEquiv.apply_symm_apply, map_one] using congrArg r h'
    · right
      simpa only [map_commutatorElement, MulEquiv.apply_symm_apply] using congrArg r h'
  have cu : col u j' := ij ▸ nextCol t i ct
  have cv : col v k := jk ▸ nextCol u j' cu
  have cc {w z : H} (h : ⁅w, z⁆ = 1 ∨ ⁅w, z⁆ = i) : central ⁅z, w⁆ := by
    apply cflip
    rcases h with h | h
    · rw [h]; exact fun _ => Commute.one_left _
    · rwa [h]
  have cj {w : H} (h : ⁅w, u⁆ = 1 ∨ ⁅w, u⁆ = j') : central ⁅u, w⁆ := by
    apply cflip
    rcases h with h | h
    · rw [h]; exact fun _ => Commute.one_left _
    · rwa [h]
  have ck {w : H} (h : ⁅w, v⁆ = 1 ∨ ⁅w, v⁆ = k) : central ⁅v, w⁆ := by
    apply cflip
    rcases h with h | h
    · rw [h]; exact fun _ => Commute.one_left _
    · rwa [h]
  have de := cc (ct c u ux)
  have df := cc (ct c v vx)
  have ef := cj (cu c v vx)
  have triple (w : H) (h1 : central ⁅w, e⁆) (h2 : central ⁅w, f⁆) :
      ⁅w, d⁆ * ⁅w, e⁆ * ⁅w, f⁆ = 1 := by
    have h := (s.aComm s.ac s.prodD.1 w).symm.commutator_eq
    change ⁅w, ⁅c, t * u * v⁆⁆ = 1 at h
    rwa [doubleBr (cswitch df ef) h2, doubleBr de h1] at h
  have hp : i * j' * k = 1 := by
    have h := s.zProd
    rw [squareBr, squareBr, squareBr] at h
    exact (shuffle (triple c (s.aComm s.ac (L.derived _ _).1)
      (s.aComm s.ac (L.derived _ _).1)) ic jc).symm.trans h
  have nj := s.movJ isq hi ij jk hp
  have hbc : j' * k = i := by
    rw [mul_assoc] at hp
    exact (inv_eq_of_mul_eq_one_right hp).symm.trans (inv2 isq)
  have row {a : H} (ax : L.xc a) (ae : L.q a ^ 2 = 1)
      (br : ⁅⁅c, a⁆, u⁆ = j' ∨ ⁅⁅c, a⁆, v⁆ = k) : ⁅⁅c, a⁆, t⁆ = i := by
    rcases ct c a ax with h | h
    · have hJ := s.mixedJ ae ax s.prodD
      change ⁅⁅c, a⁆, t * u * v⁆ ∈ L.J c at hJ
      rw [bmul' (cflip (ck (cv c a ax)) _).symm, bmul' (cflip (cj (cu c a ax)) _).symm,
        h, one_mul] at hJ
      rcases br with h' | h'
      · rw [h'] at hJ
        rcases cv c a ax with he | he
        · rw [he, mul_one] at hJ; exact (nj.2.1 hJ).elim
        · rw [he, hbc] at hJ; exact (nj.1 hJ).elim
      · rw [h'] at hJ
        rcases cu c a ax with he | he
        · rw [he, one_mul] at hJ; exact (nj.2.2 hJ).elim
        · rw [he, hbc] at hJ; exact (nj.1 hJ).elim
    · exact h
  have h₀ : ⁅d, t⁆ = i := column s.ts
  have h₁ : ⁅e, t⁆ = i := row ux (by rw [← map_pow, us, map_one]) (.inl (column us))
  have h₂ : ⁅f, t⁆ = i := row vx (by rw [← map_pow, vs, map_one]) (.inr (column vs))
  have h := triple t de df
  rw [← commutatorElement_inv d, ← commutatorElement_inv e, ← commutatorElement_inv f,
      h₀, h₁, h₂, inv2 isq, ← pow_two, isq, one_mul] at h
  exact hi h

end Small

/-! ### The small conjugacy classes

On X mark the elements whose commutators with D lie in J. For the marked
ones use the two mixed commutators to witness a strict deficit; for the
others use translation by an element of Y. -/

private def marked (c x : H) := ∀ d, L.D d → ⁅x, d⁆ ∈ L.J c
private def good : Set H := {x | x ∈ L.X ∧ minor L.p x}

namespace Small
variable {L} {c t : H} (s : L.Small c t) [Finite H]
include s

omit [IsKleinFour V] [Finite H] in
private lemma markJ {x : H} (hx : x ∈ L.good) (hm : L.marked c x) : ⁅c, x⁆ ∈ L.J c := by
  by_cases h : ∀ d, L.D d → Commute x d
  · exact ⟨x, ⟨hx.1, h⟩, rfl⟩
  push Not at h
  obtain ⟨d, hd, hn⟩ := h
  have he : ⁅c, x⁆ = ⁅x, c⁆ := by
    rw [← commutatorElement_inv, inv2 (csPair L.cs hx.1.1.1 s.ac).1]
  rw [he]
  by_cases hc : ⁅x, c⁆ = 1
  · rw [hc]; exact L.oneJ _
  rw [hx.2 _ _ s.ac hd.1 hc (mt commutatorElement_eq_one_iff_commute.mp hn)]
  exact hm d hd

private lemma prodJ {x y : H} (hx : x ∈ L.J c) (hy : y ∈ L.J c) : x * y ∈ L.J c := by
  by_cases h : x = 1
  · rwa [h, one_mul]
  by_cases h' : y = 1
  · rwa [h', mul_one]
  rw [s.uniqJ hx hy h h', ← pow_two]
  obtain ⟨a, ha, rfl⟩ := hy
  change ⁅c, a⁆ ^ 2 ∈ L.J c
  rw [(csPair L.cs s.ac ha.1.1.1).1]
  exact L.oneJ _

private lemma markMul {x y : H} (_hx : x ∈ L.X) (hy : y ∈ L.X)
    (mx : L.marked c x) (my : L.marked c y) : L.marked c (x * y) := by
  intro d hd
  rw [bmul (s.aComm hy.1.1 hd.1 x).symm]
  exact s.prodJ (my d hd) (mx d hd)

private lemma lowB {x : H} (hx : x ∈ L.X)
    (h : ∀ u v, L.D u → L.D v → ⁅x, u⁆ ≠ 1 → ⁅x, v⁆ ≠ 1 → ⁅x, u⁆ = ⁅x, v⁆) :
    x ∈ low L.q := by
  refine ⟨⟨hx.1.2, hx.2⟩, ?_⟩
  intro u v hu hv
  have rep' (a : H) (ha : L.q a = 1) : ∃ d, L.D d ∧ ⁅x, a⁆ = ⁅x, d⁆ := by
    obtain ⟨b, d, hb, hd, rfl⟩ := s.rep ha
    exact ⟨d, hd, by rw [bmul' (s.aComm hx.1.1 hd.1 b).symm, (hb x hx).symm.commutator_eq, one_mul]⟩
  obtain ⟨a, ha, he⟩ := rep' _ hu
  obtain ⟨b, hb, hf⟩ := rep' _ hv
  rw [he, hf]
  exact h a b ha hb

private lemma markedLow {x : H} (hx : x ∈ L.X) (hm : L.marked c x) : x ∈ low L.q :=
  s.lowB hx fun u v hu hv => s.uniqJ (hm u hu) (hm v hv)

private lemma twiceGood : (low L.q).ncard ≤ L.good.ncard + L.good.ncard := by
  apply (trLow L.iso.symm).trans
  apply cover _ _ (c ^ 2)
  intro x hx
  rcases s.splitA hx.1 with h | h
  · exact .inl ⟨h, hx.2⟩
  right
  refine ⟨h, ?_⟩
  intro u v hu hv
  have eq (a : H) (ha : L.p a = 1) : ⁅(c ^ 2)⁻¹ * x, a⁆ = ⁅x, a⁆ := by
    rw [bmul (s.aComm hx.1.1 ha _).symm, (s.zy a ha).inv_left.commutator_eq, mul_one]
  rw [eq u hu, eq v hv]
  exact hx.2 _ _ hu hv

private lemma other {w x : H} (hw : w ∈ L.Y) (hn : ⁅c, w⁆ ≠ 1)
    (hx : x ∈ L.good) (hm : ¬L.marked c x) :
    w * x ∈ low L.q ∧ ¬L.marked c (w * x) ∧ w * x ∉ L.good := by
  have hX := L.mulX hw.1 hx.1 (hw.2 x hx.1.1)
  have he (d : H) (hd : L.D d) : ⁅w * x, d⁆ = ⁅x, d⁆ := by
    rw [bmul (s.aComm hx.1.1.1 hd.1 _).symm, (hw.2 _ hd).commutator_eq, mul_one]
  refine ⟨s.lowB hX ?_, fun h => hm (fun d hd => by rw [← he d hd]; exact h d hd), ?_⟩
  · intro a b ha hb
    rw [he _ ha, he _ hb]
    exact hx.2 _ _ ha.1 hb.1
  intro hg
  unfold marked at hm
  push Not at hm
  obtain ⟨d, hd, nd⟩ := hm
  have ne : ⁅x, d⁆ ≠ 1 := fun h => nd (h.symm ▸ L.oneJ _)
  have nd' : ⁅w * x, d⁆ ≠ 1 := by rw [he _ hd]; exact ne
  have h1 : ⁅x, c⁆ = 1 ∨ ⁅x, c⁆ = ⁅x, d⁆ := by
    by_cases h : ⁅x, c⁆ = 1
    · exact .inl h
    exact .inr (hx.2 _ _ s.ac hd.1 h ne)
  have h2 : ⁅w * x, c⁆ = 1 ∨ ⁅w * x, c⁆ = ⁅x, d⁆ := by
    by_cases h : ⁅w * x, c⁆ = 1
    · exact .inl h
    exact .inr ((hg.2 _ _ s.ac hd.1 h nd').trans (he _ hd))
  have hs := (csPair L.cs s.ac hw.1.1.1).1
  have hj : ⁅c, w⁆ ∈ L.J c := ⟨_, hw, rfl⟩
  rw [bmul (s.aComm hx.1.1.1 s.ac _).symm, ← commutatorElement_inv c w, inv2 hs] at h2
  rcases h1 with h | h
  · rw [h, one_mul] at h2
    exact h2.elim hn (fun e => nd (e ▸ hj))
  rw [h] at h2
  rcases h2 with e | e
  · apply nd
    rw [show ⁅x, d⁆ = ⁅c, w⁆ from (inv_eq_of_mul_eq_one_left e).symm.trans (inv2 hs)]
    exact hj
  · exact hn (mul_left_cancel (e.trans (mul_one _).symm))

private lemma shift {x d : H} (_hd : d ∈ L.X) (nd : ⁅c, d⁆ ∉ L.J c)
    (hx : x ∈ L.good) (mx : L.marked c x) (m : L.marked c (d * x)) :
    d * x ∉ L.good := by
  intro h
  have e := s.markJ h m
  rw [bmul' (s.aComm s.ac hx.1.1.1 _).symm] at e
  have eq := s.prodJ e (s.markJ hx mx)
  rw [mul_assoc, ← pow_two, (csPair L.cs s.ac hx.1.1.1).1, mul_one] at eq
  exact nd eq

set_option maxHeartbeats 800000 in
/-- Map a second copy of the good roots injectively into the qualifying
roots of B, disjointly from the first. The mixed bracket e still lies
outside both copies, giving the strict inequality. -/
private lemma finish : False := by
  classical
  let u := L.rot t
  let d := ⁅c, t⁆
  let e := ⁅c, u⁆
  have h₂ : ⁅c, u⁆ ^ 2 = 1 := by
    have hu : L.q u ^ 2 = 1 := by unfold u; rw [s.uj, j2]
    rw [← s.kRot s.tx hu, s.kZero, map_one]
  have xd : d ∈ L.X := ⟨L.derived _ _, s.kZero⟩
  have xe : e ∈ L.X := ⟨L.derived _ _, h₂⟩
  have cd : L.xc d := L.xcbr s.tx _
  have md : L.marked c d := fun _ h => s.mixedJ (by rw [s.rt.1, one_pow]) s.tx h
  have me : L.marked c e := fun _ h =>
    s.mixedJ (by rw [s.uj, j2]) (s.rotXC s.tx) h
  have nz : ⁅c ^ 2, t⁆ ≠ 1 := by
    intro he
    have h := s.zRot t
    rw [he, map_one] at h
    exact (L.invRot s.toStage).2 (commutatorElement_eq_one_iff_commute.mp h.symm)
  have nj := s.movJ (s.zCent t).2 nz (s.zRot _) (s.zRot _) s.zProd
  have hd : ⁅c, d⁆ ∉ L.J c := by
    have h := nj.1
    rwa [squareBr, s.kZero, mul_one] at h
  have he : ⁅c, e⁆ ∉ L.J c := by
    have h := nj.2.1
    change ⁅c ^ 2, u⁆ ∉ L.J c at h
    rwa [squareBr, h₂, mul_one] at h
  have hde : ⁅c, d * e⁆ ∉ L.J c := by
    have h := s.zProd
    have hs := (s.zCent (L.rot u)).2
    have e' := (inv_eq_of_mul_eq_one_left h).symm.trans (inv2 hs)
    change ⁅c ^ 2, t⁆ * ⁅c ^ 2, u⁆ = ⁅c ^ 2, L.rot u⁆ at e'
    rw [squareBr, squareBr, s.kZero, h₂, mul_one, mul_one] at e'
    rw [bmul' (s.aComm s.ac xe.1.1 d).symm, e']
    exact nj.2.2
  have ex : ∃ w ∈ L.Y, ⁅c, w⁆ ≠ 1 := by
    by_contra! h
    have hy : d ∈ L.Y := by
      refine ⟨xd, ?_⟩
      intro a ha
      obtain ⟨w, hw, eq⟩ := md a ha
      exact commutatorElement_eq_one_iff_commute.mp (eq.symm.trans (h w hw))
    exact hd ⟨_, hy, rfl⟩
  obtain ⟨w, hw, hn⟩ := ex
  let g (x : H) := if L.marked c x then d * x else w * x
  have step (x : H) (hx : x ∈ L.good) : g x ∈ low L.q ∧
      (L.marked c (g x) ↔ L.marked c x) ∧ g x ∉ L.good := by
    by_cases mx : L.marked c x
    · have h := s.markMul xd hx.1 md mx
      rw [show g x = d * x by simp [g, mx]]
      exact ⟨s.markedLow (L.mulX xd hx.1 (cd _ hx.1)) h, iff_of_true h mx, s.shift xd hd hx mx h⟩
    · obtain ⟨a, b, e'⟩ := s.other hw hn hx mx
      rw [show g x = w * x by simp [g, mx]]
      exact ⟨a, iff_of_false b mx, e'⟩
  have inj : Set.InjOn g L.good := by
    intro x hx y hy eq
    have hh := (step x hx).2.1
    rw [eq, (step y hy).2.1] at hh
    by_cases m : L.marked c x
    · simp [g, m, hh.mpr m] at eq; exact eq
    · simp [g, m, mt hh.mp m] at eq; exact eq
  have dis : Disjoint L.good (g '' L.good) :=
    Set.disjoint_left.mpr (by rintro _ h ⟨x, hx, rfl⟩; exact (step x hx).2.2 h)
  have lt : L.good ∪ g '' L.good ⊂ low L.q := by
    constructor
    · rintro x (h | ⟨a, ha, rfl⟩)
      · exact s.lowB h.1 fun _ _ hu hv => h.2 _ _ hu.1 hv.1
      · exact (step a ha).1
    · intro sub
      rcases sub (s.markedLow xe me) with h | ⟨x, hx, eq⟩
      · exact he (s.markJ h me)
      have mx := (step x hx).2.1.mp (by rwa [eq])
      rw [show g x = d * x by simp [g, mx]] at eq
      have hh : d * e = x := by rw [← eq, ← mul_assoc, ← pow_two, xd.2, one_mul]
      exact hde (by rw [hh]; exact s.markJ hx mx)
  have b := Set.ncard_lt_ncard lt
  have count : L.good.ncard = (g '' L.good).ncard :=
    Set.ncard_congr (fun x _ => g x) (fun x hx => ⟨x, hx, rfl⟩)
      (fun _ _ hx hy => fun he => inj hx hy he)
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hx, rfl⟩)
  rw [Set.ncard_union_eq dis, ← count] at b
  exact b.not_ge s.twiceGood
end Small
end Frame

/-! ### Bringing the obstruction back to the original quotients -/

variable {G : Type*} [Group G]

/-- On H = ker a, use p = b restricted to H and q = a after f.
Both kernels identify with the same intersection in G. -/
private def interIso {a : G →* Cyc} {b : G →* Alt} (f : a.ker ≃* b.ker)
    (p : a.ker →* Alt) (q : a.ker →* Cyc)
    (hp : ∀ x, p x = b x) (hq : ∀ x, q x = a (f x)) : p.ker ≃* q.ker where
  toFun x := ⟨f.symm ⟨x.val, (hp _).symm.trans x.property⟩, by
    rw [MonoidHom.mem_ker, hq, MulEquiv.apply_symm_apply]
    exact x.val.property⟩
  invFun y := ⟨⟨f y.val, (hq _).symm.trans y.property⟩, by
    rw [MonoidHom.mem_ker, hp]
    exact (f y.val).property⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : b.ker => (z : G))
      (f.apply_symm_apply ⟨x.val, (hp _).symm.trans x.property⟩)
  right_inv y := by
    apply Subtype.ext
    exact f.symm_apply_apply _
  map_mul' x y := by
    apply Subtype.ext
    exact map_mul f.symm (⟨x.val, (hp _).symm.trans x.property⟩ : b.ker)
      (⟨y.val, (hp _).symm.trans y.property⟩ : b.ker)

/-- If the restrictions are onto, apply the first obstruction one level
down. Otherwise the image in the alternating group must be the four-group. -/
private lemma images [Finite H] (p : H →* Alt) (q : H →* Cyc)
    (f : p.ker ≃* q.ker) (hp : commutator Alt ≤ p.range) (cs : CS p) :
    p.range = commutator Alt ∧ ∀ x, q x ^ 4 = 1 := by
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have hc : Nat.card q.range = Nat.card p.range := by
    rw [← Subgroup.index_ker, ← Subgroup.index_ker]
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := q.ker))
    rw [q.ker.card_mul_index, ← Nat.card_congr f.toEquiv, p.ker.card_mul_index]
  have hi := Subgroup.relIndex_mul_index hp
  rw [altIndex] at hi
  have he : p.range = commutator Alt := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (show p.range.index ∣ 3 from
      ⟨_, hi.symm.trans (Nat.mul_comm _ _)⟩) with h | h
    · have hp' : Nat.card p.range = Nat.card Alt := by
        simpa [h] using p.range.card_mul_index
      have hq' : Nat.card q.range = Nat.card Cyc :=
        hc.trans (hp'.trans ((alternatingGroup.card_of_card_eq_four h4).trans
          (Nat.card_zmod 12).symm))
      obtain ⟨_, c, x, hc', hx, _, _, _, _, _, bad⟩ := required_pair q p
        (MonoidHom.range_eq_top.mp (q.range.eq_top_of_card_eq hq'))
        (MonoidHom.range_eq_top.mp (p.range.eq_top_of_card_eq hp')) f.symm
      have cen := (csPair cs hx hc').2
      exact (bad ⟨(cen x hx).symm, (cen c hc').symm⟩).elim
    · rw [h] at hi
      exact le_antisymm (Subgroup.relIndex_eq_one.mp (by omega)) hp
  refine ⟨he, fun x => ?_⟩
  rw [he, ← alternatingGroup.kleinFour_eq_commutator h4,
    alternatingGroup.kleinFour_card_of_card_eq_four h4] at hc
  have h : q.rangeRestrict x ^ Nat.card q.range = 1 := pow_card_eq_one'
  rw [hc] at h
  exact congrArg Subtype.val h

/-- Lift a generator of the cyclic quotient. A fixed direction would then
commute with the image of the whole group, not just the image of ker a. -/
private lemma rotation (a : G →* Cyc) (b : G →* Alt)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (p : a.ker →* Alt) (hp : ∀ x, p x = b x) [IsKleinFour p.range] :
    ∃ r : MulAut a.ker,
      (∀ x, p.rangeRestrict (r x) = 1 ↔ p.rangeRestrict x = 1) ∧
      ∀ x, p.rangeRestrict x ≠ 1 → p.rangeRestrict (r x) ≠ p.rangeRestrict x ∧
        p.rangeRestrict (r (r x)) = p.rangeRestrict x * p.rangeRestrict (r x) := by
  let z : Cyc := Multiplicative.ofAdd 1
  obtain ⟨g, hg⟩ := ha z
  let r : MulAut a.ker := MulAut.conjNormal g
  let d := p.rangeRestrict
  have val (x : a.ker) : (d x : Alt) = b x := hp x
  have act (x : a.ker) : (d (r x) : Alt) = b g * (d x : Alt) * (b g)⁻¹ := by
    rw [val, val, MulAut.conjNormal_apply, map_mul, map_mul, map_inv]
  have stab (x : a.ker) : d (r x) = 1 ↔ d x = 1 := by
    rw [← Subtype.coe_inj, ← Subtype.coe_inj (a := d x), act]
    simp
  have moving (x : a.ker) (hx : d x ≠ 1) : d (r x) ≠ d x := by
    intro he
    have hc : Commute (b g) (d x : Alt) := by
      have h := act x
      rw [he] at h
      exact mul_inv_eq_iff_eq_mul.mp h.symm
    apply hx
    apply Subtype.ext
    change (d x : Alt) ∈ (⊥ : Subgroup Alt)
    rw [← alternatingGroup.center_eq_bot (show 4 ≤ Nat.card (Fin 4) by simp),
        Subgroup.mem_center_iff]
    intro u
    obtain ⟨h, rfl⟩ := hb u
    let n := (a h).toAdd.val
    have e : a (g ^ n) = a h := by
      rw [map_pow, hg]
      exact (show ∀ w : Cyc, (Multiplicative.ofAdd (1 : ZMod 12)) ^ w.toAdd.val = w by decide) (a h)
    let k : a.ker := ⟨h * (g ^ n)⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel]⟩
    have ck : Commute (d k : Alt) (d x : Alt) :=
      congrArg Subtype.val (kleinComm (d k) (d x))
    rw [val] at ck
    have eq := (ck.mul_left (hc.pow_left n)).eq
    rw [← map_pow, ← map_mul, show (k : G) * g ^ n = h from inv_mul_cancel_right _ _] at eq
    exact eq
  refine ⟨r, stab, fun x hx => ⟨moving x hx, ?_⟩⟩
  have hy := mt (stab x).mp hx
  refine IsKleinFour.eq_mul_of_ne_all hx hy (moving x hx).symm (mt (stab _).mp hy)
    ?_ (moving _ hy)
  intro h
  have ne : d (x * r x) ≠ 1 := by
    rw [map_mul]
    intro he
    exact moving x hx ((inv_eq_of_mul_eq_one_right he).symm.trans (IsKleinFour.inv_eq_self _))
  apply moving _ ne
  rw [map_mul r, map_mul, map_mul, h, kleinComm]

/-- In every finite witness to Kourovka 20.21 some square in the intersection
fails to commute with another element of the intersection. -/
theorem noncentral_square [Finite G] (a : G →* Multiplicative (ZMod 12))
    (b : G →* alternatingGroup (Fin 4)) (ha : Function.Surjective a)
    (hb : Function.Surjective b) (f : a.ker ≃* b.ker) :
    ∃ x ∈ a.ker ⊓ b.ker, ∃ y ∈ a.ker ⊓ b.ker, ¬ Commute (x ^ 2) y := by
  by_contra hn
  let p := b.domRestrict a.ker
  let q := (a.domRestrict b.ker).comp f.toMonoidHom
  have hp (x : a.ker) : p x = b x := rfl
  have hq (x : a.ker) : q x = a (f x) := rfl
  let i := interIso f p q hp hq
  have cs : CS p := by
    intro x y hx hy
    apply show Commute ((x : G) ^ 2) (y : G) → Commute (x ^ 2) y from fun h => Subtype.ext h.eq
    by_contra h
    exact hn ⟨x, ⟨x.property, hx⟩, y, ⟨y.property, hy⟩, h⟩
  have le : commutator Alt ≤ p.range := by
    intro u hu
    obtain ⟨g, hg, he⟩ := derivedLift a b hb hu
    exact ⟨⟨g, hg⟩, he⟩
  obtain ⟨he, hfour⟩ := images p q i le cs
  have h4 : Nat.card (Fin 4) = 4 := by simp
  let _ : IsKleinFour p.range := by
    rw [he, ← alternatingGroup.kleinFour_eq_commutator h4]
    exact alternatingGroup.kleinFour_isKleinFour h4
  obtain ⟨r, stab, cyc⟩ := rotation a b ha hb p hp
  have ker : p.rangeRestrict.ker = p.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have odd : ∃ c, q c ^ 2 = j := by
    obtain ⟨_, x, hx, ht, _⟩ := lift a b ha hb
    obtain ⟨c, hc⟩ := f.surjective (⟨x, hx⟩ : b.ker)
    refine ⟨c, oddSq _ (hfour _) ?_⟩
    rw [hq, hc]
    exact ht
  let L : Frame a.ker p.range :=
    ⟨p.rangeRestrict, q, (MulEquiv.subgroupCongr ker).trans i, r, stab, cyc,
     fun _ _ hx hy => cs (congrArg Subtype.val hx) (congrArg Subtype.val hy), hfour, odd⟩
  obtain ⟨c, t, s⟩ := L.reduce
  exact s.finish

/-- The subgroup formulation: the two specified quotient isomorphisms
already force both indices to be 12. No restriction on the exponent of
the intersection or the orders of the kernels is imposed. -/
theorem noncentral_square_of_quotients [Finite G] (K L : Subgroup G) [K.Normal] [L.Normal]
    (a : G ⧸ K ≃* Multiplicative (ZMod 12)) (b : G ⧸ L ≃* alternatingGroup (Fin 4))
    (f : K ≃* L) : ∃ x ∈ K ⊓ L, ∃ y ∈ K ⊓ L, ¬ Commute (x ^ 2) y := by
  let p := a.toMonoidHom.comp (QuotientGroup.mk' K)
  let q := b.toMonoidHom.comp (QuotientGroup.mk' L)
  have hp : p.ker = K := (MonoidHom.ker_comp_of_injective _ _ a.injective).trans
    (QuotientGroup.ker_mk' K)
  have hq : q.ker = L := (MonoidHom.ker_comp_of_injective _ _ b.injective).trans
    (QuotientGroup.ker_mk' L)
  have h := noncentral_square p q (a.surjective.comp (QuotientGroup.mk'_surjective K))
    (b.surjective.comp (QuotientGroup.mk'_surjective L))
    (((MulEquiv.subgroupCongr hp).trans f).trans (MulEquiv.subgroupCongr hq.symm))
  rwa [hp, hq] at h

end Verret
