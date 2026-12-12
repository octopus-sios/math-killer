import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
A necessary condition for Kourovka 20.21. Both quotient requirements are expressed
by epimorphisms; the two normal subgroups are their kernels. We show that some
two elements of the kernel of the alternating quotient violate the condition
that their commutator commutes with both of them.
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

private lemma equiv_count [Finite G] {a : G →* P} {b : G →* Q}
    (f : a.ker ≃* b.ker) (n : ℕ) :
    (roots a n).ncard ≤ (roots b n).ncard ∧
    (keep (roots a n)).ncard ≤ (keep (roots b n)).ncard := by
  have tr : ∀ x : a.ker, (x : G) ∈ roots a n ↔ (f x : G) ∈ roots b n := by
    intro x
    have h : ((x : G) ^ n = 1) ↔ ((f x : G) ^ n = 1) := by
      change ((↑(x ^ n) : G) = ↑(1 : a.ker)) ↔ ((↑(f x ^ n) : G) = ↑(1 : b.ker))
      rw [Subtype.coe_inj, Subtype.coe_inj, ← map_pow, ← map_one f, f.injective.eq_iff]
    exact ⟨fun u => ⟨(f x).property, h.mp u.2⟩, fun u => ⟨x.property, h.mpr u.2⟩⟩
  have aux (S T : Set G) (hS : ∀ x ∈ S, a x = 1)
      (h : ∀ x : a.ker, (x : G) ∈ S → (f x : G) ∈ T) : S.ncard ≤ T.ncard := by
    let i : S → T := fun x => ⟨f ⟨x.val, hS _ x.property⟩, h ⟨x.val, hS _ x.property⟩ x.property⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    apply Nat.card_le_card_of_injective i
    intro x y he
    have hh : f ⟨x.val, hS _ x.property⟩ = f ⟨y.val, hS _ y.property⟩ :=
      Subtype.ext (congrArg (fun z : T => (z : G)) he)
    exact Subtype.ext (congrArg (fun z : a.ker => (z : G)) (f.injective hh))
  refine ⟨aux _ _ (fun _ hx => hx.1) (fun x => (tr x).mp),
    aux _ _ (fun _ hx => (in_roots hx).1) ?_⟩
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
  have eq (k : ℕ) : x ^ k * c ^ 2 = c ^ 2 * x ^ k * d ^ (2*k) := by
    have e : ⁅x ^ k, c ^ 2⁆ = d ^ (2*k) := by
      have cm' : Commute x ⁅x, c ^ 2⁆ := by
        rw [← hv.commutatorElement_pow_right]
        exact hu.pow_right _
      rw [← cm'.commutatorElement_pow_left, ← hv.commutatorElement_pow_right, pow_mul]
    have h : Commute (c ^ 2 * x ^ k) (d ^ (2*k)) :=
      ((hv.pow_left 2).mul_left (hu.pow_left k)).pow_right _
    rw [h.eq, ← e, commutatorElement_def]
    group
  have formula (k : ℕ) : (c ^ 2 * x) ^ k * d ^ k = (c ^ 2) ^ k * x ^ k * d ^ (k*k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h : Commute (c ^ 2 * x) (d ^ k) := ((hv.pow_left 2).mul_left hu).pow_right _
      have h' : Commute (c ^ 2 * x) (d ^ (k*k)) := ((hv.pow_left 2).mul_left hu).pow_right _
      rw [pow_succ (c ^ 2 * x), pow_succ d k, ← mul_assoc, mul_assoc _ (c ^ 2 * x),
        h.eq, ← mul_assoc, ih, mul_assoc _ (d ^ (k*k)), ← h'.eq,
        show (k+1)*(k+1) = 2*k+k*k+1 by ring, pow_succ d (2*k+k*k), pow_add d (2*k) (k*k), pow_succ (c ^ 2) k,
        pow_succ x]
      have h'' : Commute x (d ^ (2*k)) := hu.pow_right _
      simp only [← mul_assoc]
      rw [mul_assoc ((c ^ 2) ^ k) (x ^ k), eq, ← mul_assoc, ← mul_assoc,
        mul_assoc _ (d ^ (2*k)) x, ← h''.eq]
      simp only [mul_assoc]
  have hd : d ^ n = 1 := by
    rw [show d = ⁅x,c⁆ from rfl, hu.commutatorElement_pow_left, hx, commutatorElement_one_left]
  simpa only [pow_mul d n n, hd, hx, hc, one_pow, mul_one] using formula n

private abbrev Alt := alternatingGroup (Fin 4)
private abbrev Cyc := Multiplicative (ZMod 12)

private lemma lift [Finite G] (a : G →* Cyc) (b : G →* Alt)
    (ha : Function.Surjective a) (hb : Function.Surjective b) :
    ∃ k : ℕ, ∃ c : G, b c = 1 ∧ a c ^ 2 ≠ 1 ∧ c ^ (2 ^ k) = 1 := by
  let t : Cyc := Multiplicative.ofAdd 1
  obtain ⟨g, hg⟩ := ha t
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have hi := (commutator Alt).card_mul_index
  have hcc : Nat.card (commutator Alt) = 4 := by
    rw [← alternatingGroup.kleinFour_eq_commutator h4,
      alternatingGroup.kleinFour_card_of_card_eq_four h4]
  rw [hcc, alternatingGroup.card_of_card_eq_four h4] at hi
  have hi3 : (commutator Alt).index = 3 := by omega
  have hm := (commutator Alt).pow_index_mem (b g)
  rw [hi3] at hm
  have hmap : (commutator G).map b = commutator Alt := by
    rw [commutator, Subgroup.map_commutator, Subgroup.map_top, MonoidHom.range_eq_top.mpr hb]
    rfl
  rw [← hmap] at hm
  obtain ⟨d, hd, he⟩ := Subgroup.mem_map.mp hm
  have hc : commutator G ≤ a.ker := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have had : a d = 1 := hc hd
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
      c ^ (2 ^ (m+1)) = 1 ∧ (∀ z : G, b z = 1 → z ^ (2 ^ m) = 1 → a z ^ 2 = 1) ∧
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
    exact small _ (m+1) (by rw [← map_pow, hpow, map_one])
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
