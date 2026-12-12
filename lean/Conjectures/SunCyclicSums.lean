import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.WLOG
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Sun's cyclic adjacent sums (Kourovka 21.130): projection criteria

The indices of a cycle are 0 through |A| - 1; position |A| repeats position 0.
The odd construction alternates the upper and lower parts of a sorted array.
With ties, forward differences in a common asymmetric set cannot cancel.
The even construction uses both diagonals between successive opposite pairs.
An open staircase gives a path with prescribed ends in prime order for even size.
-/

namespace SunCyclicSums

variable {G : Type*} [AddCommGroup G] {m : ℕ} [NeZero m]

/-- A bijective cyclic listing with injective adjacent sums, including the wrap. -/
def HasCycle (A : Finset G) : Prop :=
  2 < A.card ∧ ∃ v : ℕ → G, Set.BijOn v (Set.Iio A.card) (↑A : Set G) ∧ v A.card = v 0 ∧
    Set.InjOn (fun i => v i + v (i + 1)) (Set.Iio A.card)

private lemma build {A : Finset G} {n : ℕ} (size : 2 < A.card) (card : A.card = n) (v : ℕ → G)
    (mem : ∀ i < n, v i ∈ A)
    (inj : ∀ i < n, ∀ j < n, v i = v j → i = j)
    (close : v n = v 0)
    (edges : ∀ i < n, ∀ j < n, v i + v (i+1) = v j + v (j+1) → i = j) :
    HasCycle A := by
  classical
  have iv : Set.InjOn v ↑(Finset.range n) := by
    rw [Finset.coe_range]
    exact fun i hi j hj => inj i hi j hj
  have full : (Finset.range n).image v = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact mem i (Finset.mem_range.mp hi)
    · rw [Finset.card_image_of_injOn iv, Finset.card_range, card]
  rw [Finset.coe_range] at iv
  unfold HasCycle
  refine ⟨size, ?_⟩
  rw [card]
  refine ⟨v, ⟨fun i hi => mem i hi, iv, ?_⟩, close, fun i hi j hj => edges i hi j hj⟩
  intro x hx
  have h : x ∈ (Finset.range n).image v := full.symm ▸ (show x ∈ A from hx)
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  exact ⟨i, Finset.mem_range.mp hi, he⟩

omit [AddCommGroup G] in
/-- All the sums considered have one key at most b and the other at least b.
Thus their ordinary representatives' sums fit in [b, b + m). -/
private lemma unroll (f : G → ZMod m) {b : ℕ} {x y u v : G}
    (hx : (f x).val ≤ b) (hy : b ≤ (f y).val)
    (hu : (f u).val ≤ b) (hv : b ≤ (f v).val)
    (h : f x + f y = f u + f v) :
    (f x).val + (f y).val = (f u).val + (f v).val := by
  have he := congrArg ZMod.val h
  simp only [ZMod.val_add] at he
  apply Nat.ModEq.eq_of_abs_lt (m := m) he
  have := (f y).val_lt
  have := (f v).val_lt
  rw [abs_lt]
  omega

section OddWeave

/-- Index of the vertex at time i, with the time 2r+1 included. -/
private def weave (r i : ℕ) := if i % 2 = 0 then r + i / 2 else i / 2

private lemma weave_sum (a : ℕ → G) (r i : ℕ) :
    a (weave r i) + a (weave r (i+1)) = a (i/2) + a (r + (i+1)/2) := by
  unfold weave
  by_cases he : i % 2 = 0
  · rw [ite_eq_left he, ite_eq_right (show (i+1) % 2 ≠ 0 by omega),
        show (i+1)/2 = i/2 by omega, add_comm]
  · rw [ite_eq_right he, ite_eq_left (show (i+1) % 2 = 0 by omega)]

private lemma odd_sorted {A : Finset G} {r : ℕ} (size : 2 < A.card) (card : A.card = 2*r+1)
    (a : ℕ → G) (f : G →+ ZMod m) (P : G → Prop)
    (asym : ∀ d, P d → ¬ P (-d))
    (mem : ∀ i < 2*r+1, a i ∈ A)
    (inj : ∀ i < 2*r+1, ∀ j < 2*r+1, a i = a j → i = j)
    (sorted : ∀ i j, i < j → j < 2*r+1 →
      (f (a i)).val < (f (a j)).val ∨
      (f (a i)).val = (f (a j)).val ∧ P (a j - a i)) :
    HasCycle A := by
  have mono : ∀ i j, i ≤ j → j < 2*r+1 → (f (a i)).val ≤ (f (a j)).val := by
    intro i j hij hj
    rcases hij.eq_or_lt with rfl | hl
    · exact le_rfl
    rcases sorted i j hl hj with h | h
    · exact h.le
    · exact h.1.le
  have bound : ∀ i < 2*r+1, weave r i < 2*r+1 := by
    intro i hi
    unfold weave
    split <;> omega
  apply build size card (fun i => a (weave r i))
  · exact fun i hi => mem _ (bound i hi)
  · intro i hi j hj h
    have e := inj _ (bound i hi) _ (bound j hj) h
    unfold weave at e
    split at e <;> split at e <;> omega
  · exact congrArg a (show weave r (2*r+1) = weave r 0 by
      unfold weave
      simp only [Nat.zero_mod, Nat.zero_div, ite_true, Nat.add_zero]
      split <;> omega)
  intro i hi j hj h
  rw [weave_sum, weave_sum] at h
  have eq := unroll f (b := (f (a r)).val)
    (mono (i/2) r (by omega) (by omega))
    (mono r (r+(i+1)/2) (by omega) (by omega))
    (mono (j/2) r (by omega) (by omega))
    (mono r (r+(j+1)/2) (by omega) (by omega)) (by rw [← map_add, ← map_add, h])
  wlog hij : i ≤ j generalizing i j
  · exact (this j hj i hi h.symm eq.symm (by omega)).symm
  by_cases h₁ : i/2 = j/2
  · rw [h₁] at h
    have := inj _ (by omega : r+(i+1)/2 < 2*r+1) _ (by omega : r+(j+1)/2 < 2*r+1)
      (add_left_cancel h)
    omega
  by_cases h₂ : r+(i+1)/2 = r+(j+1)/2
  · rw [h₂] at h
    have := inj _ (by omega : i/2 < 2*r+1) _ (by omega : j/2 < 2*r+1)
      (add_right_cancel h)
    omega
  rcases sorted (i/2) (j/2) (by omega) (by omega) with lo | ⟨lo, d⟩ <;>
    rcases sorted (r+(i+1)/2) (r+(j+1)/2) (by omega) (by omega) with up | ⟨up, e⟩
  all_goals try omega
  exfalso
  apply asym _ d
  rw [neg_sub, sub_eq_sub_iff_add_eq_add.mpr
    (show a (i/2) + a (r+(i+1)/2) = a (r+(j+1)/2) + a (j/2) by
      rw [h, add_comm])]
  exact e

/-- Odd case with ties. It suffices to orient differences asymmetrically so that
the orientation gives a strict total order within each fiber. -/
theorem odd_of_orientation (A : Finset G) (f : G →+ ZMod m)
    (size : 2 < A.card) (odd : Odd A.card) (P : G → Prop)
    (asym : ∀ d, P d → ¬ P (-d))
    (cmp : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x ≠ y → P (y-x) ∨ P (x-y))
    (trans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, f x = f y → f y = f z →
      P (y-x) → P (z-y) → P (z-x)) :
    HasCycle A := by
  classical
  obtain ⟨r, hr⟩ := odd
  let R : A → A → Prop := fun x y =>
    (f x).val < (f y).val ∨ (f x).val = (f y).val ∧ P (y.val - x.val)
  let : IsStrictTotalOrder A R := {
    irrefl := by
      intro x h
      rcases h with h | ⟨_, h⟩
      · exact lt_irrefl _ h
      exact asym _ h (by rw [neg_sub]; exact h)
    trichotomous := by
      intro x y h k
      rcases lt_trichotomy (f x).val (f y).val with lt | eq | gt
      · exact (h (.inl lt)).elim
      · apply Subtype.ext
        by_contra hn
        rcases cmp x x.property y y.property (ZMod.val_injective m eq) hn with p | p
        · exact h (.inr ⟨eq, p⟩)
        · exact k (.inr ⟨eq.symm, p⟩)
      · exact (k (.inl gt)).elim
    trans := by
      intro x y z h k
      rcases h with h | ⟨h, p⟩ <;> rcases k with k | ⟨k, q⟩
      · exact .inl (lt_trans h k)
      · exact .inl (lt_of_lt_of_eq h k)
      · exact .inl (lt_of_eq_of_lt h k)
      exact .inr ⟨h.trans k, trans _ x.property _ y.property _ z.property
        (ZMod.val_injective m h) (ZMod.val_injective m k) p q⟩ }
  let : LinearOrder A := linearOrderOfSTO R
  let e := Fintype.orderIsoFinOfCardEq A ((Fintype.card_coe A).trans hr)
  let a := fun i : ℕ => if hi : i < 2*r+1 then (e ⟨i, hi⟩).val else (0 : G)
  have ha (i : ℕ) (hi : i < 2*r+1) : a i = (e ⟨i, hi⟩).val := dite_eq_left hi
  apply odd_sorted size hr a f P asym
  · intro i hi
    rw [ha i hi]
    exact (e ⟨i, hi⟩).property
  · intro i hi j hj h
    rw [ha i hi, ha j hj] at h
    exact congrArg Fin.val (e.injective (Subtype.ext h))
  · intro i j hij hj
    rw [ha i (hij.trans hj), ha j hj]
    exact e.strictMono (show (⟨i, hij.trans hj⟩ : Fin (2*r+1)) < ⟨j, hj⟩ from hij)

/-- Odd-cardinality subsets separated by a cyclic projection. No oddness
assumption on the ambient group is needed in this case. -/
theorem odd_of_injective (A : Finset G) (f : G →+ ZMod m)
    (size : 2 < A.card) (odd : Odd A.card) (inj : Set.InjOn f ↑A) :
    HasCycle A := by
  apply odd_of_orientation A f size odd (fun _ => False)
  · exact fun _ h => h.elim
  · exact fun _ hx _ hy eq ne => (ne (inj hx hy eq)).elim
  · exact fun _ _ _ _ _ _ _ _ h => h.elim

/-- All odd-size subsets of a finite cyclic group of any order. -/
theorem cyclic_odd (A : Finset (ZMod m)) (size : 2 < A.card) (odd : Odd A.card) :
    HasCycle A :=
  odd_of_injective A (AddMonoidHom.id _) size odd (fun _ _ _ _ h => h)

private lemma neg_ne_self_of_odd (hg : Odd (Nat.card G)) {d : G} (hd : d ≠ 0) :
    -d ≠ d := by
  intro h
  have dv : addOrderOf d ∣ 2 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [two_nsmul]; exact neg_eq_iff_add_eq_zero.mp h)
  rcases (Nat.dvd_prime Nat.prime_two).mp dv with ho | ho
  · have one : (1 : ℕ) • d = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (ho ▸ dvd_refl _)
    exact hd (by simpa using one)
  · exact hg.not_two_dvd_nat (ho ▸ addOrderOf_dvd_natCard d)

/-- Two-to-one case of Sun 21.130. There can be arbitrarily many double fibers. -/
theorem odd_of_at_most_two [Finite G] (hg : Odd (Nat.card G))
    (A : Finset G) (f : G →+ ZMod m)
    (size : 2 < A.card) (odd : Odd A.card)
    (fibers : ∀ b, (A.filter fun x => f x = b).card ≤ 2) :
    HasCycle A := by
  let P : G → Prop := fun d => WellOrderingRel d (-d)
  have asym : ∀ d, P d → ¬ P (-d) := by
    intro d h k
    unfold P at h k
    rw [neg_neg] at k
    exact asymm h k
  have distinct : ∀ x y, P (y-x) → x ≠ y := by
    intro x y h he
    subst y
    exact asym _ h (by rw [neg_sub]; exact h)
  apply odd_of_orientation A f size odd P asym
  · intro x _ y _ _ ne
    unfold P
    rw [neg_sub, neg_sub]
    rcases trichotomous_of WellOrderingRel (y-x) (x-y) with h | h | h
    · exact .inl h
    · exact (neg_ne_self_of_odd hg (sub_ne_zero.mpr ne) (by rw [neg_sub]; exact h)).elim
    · exact .inr h
  · intro x hx y hy z hz hxy hyz p q
    exfalso
    have ne : x ≠ z := by
      intro h
      subst z
      exact asym _ p (by rw [neg_sub]; exact q)
    exact (not_lt.mpr (fibers (f y))) (Finset.two_lt_card.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, y, Finset.mem_filter.mpr ⟨hy, rfl⟩,
       z, Finset.mem_filter.mpr ⟨hz, hyz.symm⟩, distinct x y p, ne, distinct y z q⟩)

end OddWeave

section ShortFibers

variable {k : ℕ} [NeZero k]

/-- Orient a non-diameter chord of a cyclic group in its shorter direction. -/
private def forward (z : ZMod k) : Prop := 0 < z.val ∧ 2 * z.val < k

private lemma forward_iff {x y : ZMod k} (hx : 2 * x.val < k) (hy : 2 * y.val < k) :
    forward (y - x) ↔ x.val < y.val := by
  have eq := ZMod.val_add (y - x) x
  rw [sub_add_cancel] at eq
  constructor
  · intro h
    unfold forward at h
    rw [Nat.mod_eq_of_lt (by omega)] at eq
    omega
  · intro h
    have e : y - x = ((y.val - x.val : ℕ) : ZMod k) := by
      rw [Nat.cast_sub h.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    unfold forward
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Two cyclic coordinates jointly separate A. Each fiber in the first
coordinate may be shifted independently in the second coordinate to fit
strictly within a half-turn. No bound of two on fiber sizes is needed. -/
theorem odd_of_short_fibers (A : Finset G) (f : G →+ ZMod m) (g : G →+ ZMod k)
    (size : 2 < A.card) (odd : Odd A.card)
    (inj : Set.InjOn (fun x => (f x, g x)) ↑A)
    (shift : ZMod m → ZMod k)
    (small : ∀ x ∈ A, 2 * (g x + shift (f x)).val < k) :
    HasCycle A := by
  let t (x : G) := g x + shift (f x)
  have orient : ∀ x ∈ A, ∀ y ∈ A, f x = f y →
      (forward (g (y-x)) ↔ (t x).val < (t y).val) := by
    intro x hx y hy e
    rw [← forward_iff (small x hx) (small y hy)]
    rw [e, add_sub_add_right_eq_sub, map_sub]
  apply odd_of_orientation A f size odd (fun d => forward (g d))
  · intro d h h'
    have nz : NeZero (g d) := ⟨fun e => by
      rw [e] at h
      exact (lt_irrefl 0) (by simpa using h.1)⟩
    unfold forward at h h'
    rw [map_neg, ZMod.val_neg_of_ne_zero] at h'
    omega
  · intro x hx y hy e ne
    rw [orient x hx y hy e, orient y hy x hx e.symm]
    apply lt_or_gt_of_ne
    intro he
    have he' : t x = t y := ZMod.val_injective k he
    unfold t at he'
    rw [e] at he'
    exact ne (inj hx hy (Prod.ext e (add_right_cancel he')))
  · intro x hx y hy z hz e d
    rw [orient x hx y hy e, orient y hy z hz d, orient x hx z hz (e.trans d)]
    exact lt_trans

end ShortFibers

section Ladder

/-- 0,1,...,r-1,r-1,...,1,0,0. -/
private def col (r i : ℕ) := if i < r then i else 2*r - 1 - i

private def rail (r i : ℕ) := if i%2 = 0 then col r i else r + col r i
private def left (r i : ℕ) := if i%2 = 0 then col r i else col r (i+1)
private def right (r i : ℕ) := if i%2 = 0 then col r (i+1) else col r i

private lemma col_lt {r : ℕ} (hr : 1 < r) (i : ℕ) : col r i < r := by
  unfold col
  split <;> omega

private lemma rail_sum (a : ℕ → G) (r i : ℕ) :
    a (rail r i) + a (rail r (i+1)) = a (left r i) + a (r + right r i) := by
  unfold rail left right
  by_cases he : i%2 = 0
  · rw [ite_eq_left he, ite_eq_right (show (i+1)%2 ≠ 0 by omega),
        ite_eq_left he, ite_eq_left he]
  · rw [ite_eq_right he, ite_eq_left (show (i+1)%2 = 0 by omega),
        ite_eq_right he, ite_eq_right he, add_comm]

private lemma band {r : ℕ} (hr : 1 < r) (i : ℕ) :
    left r i < r ∧ right r i < r ∧
    left r i ≤ right r i + 1 ∧ right r i ≤ left r i + 1 := by
  have h := col_lt hr i
  have k := col_lt hr (i+1)
  have hc : col r i ≤ col r (i+1) + 1 ∧ col r (i+1) ≤ col r i + 1 := by
    unfold col
    split <;> split <;> omega
  unfold left right
  split <;> omega

private lemma rail_inj {r i j : ℕ} (hr : 1 < r) (hi : i < 2*r) (hj : j < 2*r)
    (h : rail r i = rail r j) : i = j := by
  have h₁ := col_lt hr i
  have h₂ := col_lt hr j
  unfold rail at h
  split at h <;> split at h <;> try omega
  all_goals
    unfold col at h
    split at h <;> split at h <;> omega

private lemma pair_inj {r i j : ℕ} (hr : 1 < r) (hi : i < 2*r) (hj : j < 2*r)
    (h : left r i = left r j) (k : right r i = right r j) : i = j := by
  unfold left at h
  unfold right at k
  unfold col at h k
  split at h <;> split at h <;> split at h <;> split at h <;>
    (repeat' first | omega | split at k)

/-- All positions in the width-one band of the cross-sum matrix have distinct
colors. Comparability handles everything except a pair of crossed diagonals. -/
private lemma band_inj {r : ℕ} (hr : 1 < r) (a : ℕ → G) (f : G →+ ZMod m) (c : ZMod m)
    (sorted : StrictMonoOn (fun i => (f (a i) + c).val) (Set.Iio (2*r)))
    (gap : ∀ i, i+1 < r → a (i+1) - a i ≠ a (r+(i+1)) - a (r+i))
    {x y u v : ℕ}
    (p : x < r ∧ y < r ∧ x ≤ y+1 ∧ y ≤ x+1)
    (q : u < r ∧ v < r ∧ u ≤ v+1 ∧ v ≤ u+1)
    (h : a x + a (r+y) = a u + a (r+v)) : x = u ∧ y = v := by
  wlog hx : x ≤ u generalizing x y u v
  · obtain ⟨e, d⟩ := this q p h.symm (by omega)
    exact ⟨e.symm, d.symm⟩
  let t (i : ℕ) := (f (a i) + c).val
  have le : ∀ i j, i ≤ j → j < 2*r → t i ≤ t j :=
    fun i j he hj => sorted.monotoneOn (show i < 2*r by omega) hj he
  have hp : (f (a x) + c) + (f (a (r+y)) + c) =
      (f (a u) + c) + (f (a (r+v)) + c) := by
    rw [add_add_add_comm, ← map_add, h, map_add, add_add_add_comm]
  have eq : t x + t (r+y) = t u + t (r+v) :=
    unroll (fun z => f z + c) (b := t r)
      (le x r (by omega) (by omega)) (le r (r+y) (by omega) (by omega))
      (le u r (by omega) (by omega)) (le r (r+v) (by omega) (by omega)) hp
  rcases hx.eq_or_lt with rfl | lt
  · have e : t (r+y) = t (r+v) := Nat.add_left_cancel eq
    have := sorted.injOn (show r+y < 2*r by omega) (show r+v < 2*r by omega) e
    omega
  have lt' : t x < t u := sorted (show x < 2*r by omega) (show u < 2*r by omega) lt
  have gt : v < y := by
    by_contra hn
    have := le (r+y) (r+v) (by omega) (by omega)
    omega
  exfalso
  apply gap x (by omega)
  rw [sub_eq_sub_iff_add_eq_add, show x+1 = u by omega, add_comm (a (r+u))]
  rw [show y = u by omega, show v = x by omega] at h
  exact h.symm

/-- Even case of 21.130. List the set in increasing order of distinct
cyclic keys, allowing an arbitrary choice of where to cut the circle.
Compare opposite gaps in G, omitting the pair at the cut. -/
theorem even_of_unequal_gaps (A : Finset G) (f : G →+ ZMod m) (c : ZMod m)
    (r : ℕ) (hr : 1 < r) (card : A.card = 2*r)
    (a : ℕ → G) (listed : Set.BijOn a (Set.Iio (2*r)) (↑A : Set G))
    (sorted : StrictMonoOn (fun i => (f (a i) + c).val) (Set.Iio (2*r)))
    (gap : ∀ i, i+1 < r → a (i+1) - a i ≠ a (r+(i+1)) - a (r+i)) :
    HasCycle A := by
  have lim : ∀ i, rail r i < 2*r := by
    intro i
    have := col_lt hr i
    unfold rail
    split <;> omega
  apply build (by omega) card (fun i => a (rail r i))
  · exact fun i _ => listed.mapsTo (lim i)
  · intro i hi j hj h
    exact rail_inj hr hi hj (listed.injOn (lim i) (lim j) h)
  · apply congrArg a
    unfold rail col
    simp only [Nat.zero_mod, ite_true]
    split <;> split <;> split <;> omega
  · intro i hi j hj h
    rw [rail_sum, rail_sum] at h
    obtain ⟨p, q⟩ := band_inj hr a f c sorted gap (band hr i) (band hr j) h
    exact pair_inj hr hi hj p q

end Ladder

section OpenStaircase

/-- All edge sums distinct along a spanning path from x to y, without the closing edge. -/
def HasPath (A : Finset G) (x y : G) : Prop :=
  ∃ v : ℕ → G, Set.BijOn v (Set.Iio A.card) (↑A : Set G) ∧ v 0 = x ∧ v (A.card-1) = y ∧
    Set.InjOn (fun i => v i + v (i+1)) (Set.Iio (A.card-1))

/-- The only unordered pair of distinct elements representing x+y is the given pair. -/
def UniqueSum (A : Finset G) (x y : G) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → u + v = x + y → u = x ∨ v = x

theorem HasPath.close {A : Finset G} {x y : G} (h : HasPath A x y)
    (size : 2 < A.card) (unique : UniqueSum A x y) : HasCycle A := by
  obtain ⟨v, hv, hx, hy, hi⟩ := h
  let w (i : ℕ) := if i < A.card then v i else x
  have hw (i : ℕ) (h : i < A.card) : w i = v i := ite_eq_left h
  have endw : w A.card = x := ite_eq_right (lt_irrefl _)
  have no (i : ℕ) (h : i < A.card-1) : v i + v (i+1) ≠ x + y := by
    intro he
    have a : i < A.card := by omega
    have b : i+1 < A.card := by omega
    have ne : v i ≠ v (i+1) := fun e => (ne_of_lt (by omega : i < i+1)) (hv.injOn a b e)
    rcases unique _ (hv.mapsTo a) _ (hv.mapsTo b) ne he with e | e
    · rw [e] at he
      have hi0 := hv.injOn a (show 0 < A.card by omega) (e.trans hx.symm)
      have := hv.injOn b (show A.card-1 < A.card by omega) ((add_left_cancel he).trans hy.symm)
      omega
    · have := hv.injOn b (show 0 < A.card by omega) (e.trans hx.symm)
      omega
  apply build size rfl w
  · intro i h
    rw [hw i h]
    exact hv.mapsTo h
  · intro i a j b e
    rw [hw i a, hw j b] at e
    exact hv.injOn a b e
  · rw [endw, hw 0 (by omega), hx]
  · intro i a j b e
    wlog ij : i ≤ j generalizing i j
    · exact (this j b i a e.symm (by omega)).symm
    rcases ij.eq_or_lt with h | h
    · exact h
    rw [hw i a, hw (i+1) (by omega), hw j b] at e
    by_cases hj : j < A.card-1
    · rw [hw (j+1) (by omega)] at e
      exact hi (show i < A.card-1 by omega) hj e
    · rw [show j+1 = A.card by omega, endw, show j = A.card-1 by omega, hy, add_comm y] at e
      exact (no i (by omega) e).elim

private def zig (r i : ℕ) := if i % 2 = 0 then i/2 else r + i/2

private lemma zig_sum (a : ℕ → G) (r i : ℕ) :
    a (zig r i) + a (zig r (i+1)) = a ((i+1)/2) + a (r + i/2) := by
  unfold zig
  by_cases he : i % 2 = 0
  · rw [ite_eq_left he, ite_eq_right (show (i+1) % 2 ≠ 0 by omega),
        show (i+1)/2 = i/2 by omega]
  · rw [ite_eq_right he, ite_eq_left (show (i+1) % 2 = 0 by omega), add_comm]

/-- For even size, the open staircase has the two extremes as endpoints. -/
theorem even_path_sorted (A : Finset G) (f : G →+ ZMod m) (c : ZMod m)
    (r : ℕ) (hr : 0 < r) (card : A.card = 2*r)
    (a : ℕ → G) (listed : Set.BijOn a (Set.Iio (2*r)) (↑A : Set G))
    (sorted : StrictMonoOn (fun i => (f (a i) + c).val) (Set.Iio (2*r))) :
    HasPath A (a 0) (a (2*r-1)) := by
  have bound : ∀ i < 2*r, zig r i < 2*r := by
    intro i hi
    unfold zig
    split <;> omega
  have perm : Set.BijOn (zig r) (Set.Iio (2*r)) (Set.Iio (2*r)) := by
    refine ⟨fun i hi => bound i hi, ?_, ?_⟩
    · intro i hi j hj h
      change i < 2*r at hi
      change j < 2*r at hj
      unfold zig at h
      split at h <;> split at h <;> omega
    · intro i hi
      change i < 2*r at hi
      by_cases h : i < r
      · exact ⟨2*i, show 2*i < 2*r by omega, by unfold zig; split <;> omega⟩
      · exact ⟨2*(i-r)+1, show 2*(i-r)+1 < 2*r by omega, by unfold zig; split <;> omega⟩
  unfold HasPath
  rw [card]
  refine ⟨a ∘ zig r, listed.comp perm, rfl, congrArg a ?_, ?_⟩
  · unfold zig
    split <;> omega
  intro i hi j hj e
  change i < 2*r-1 at hi
  change j < 2*r-1 at hj
  simp only [Function.comp_apply, zig_sum] at e
  let t (i : ℕ) := (f (a i) + c).val
  have le : ∀ i j, i ≤ j → j < 2*r → t i ≤ t j :=
    fun i j he hj => sorted.monotoneOn (show i < 2*r by omega) hj he
  have eq : t ((i+1)/2) + t (r+i/2) = t ((j+1)/2) + t (r+j/2) :=
    unroll (fun z => f z + c) (b := t r)
      (le ((i+1)/2) r (by omega) (by omega)) (le r (r+i/2) (by omega) (by omega))
      (le ((j+1)/2) r (by omega) (by omega)) (le r (r+j/2) (by omega) (by omega))
      (by rw [add_add_add_comm, ← map_add, e, map_add, add_add_add_comm])
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi e.symm eq.symm (by omega)).symm
  have := le ((i+1)/2) ((j+1)/2) (by omega) (by omega)
  have := le (r+i/2) (r+j/2) (by omega) (by omega)
  have := sorted.injOn (show (i+1)/2 < 2*r by omega) (show (j+1)/2 < 2*r by omega)
    (show t ((i+1)/2) = t ((j+1)/2) by omega)
  have := sorted.injOn (show r+i/2 < 2*r by omega) (show r+j/2 < 2*r by omega)
    (show t (r+i/2) = t (r+j/2) by omega)
  omega

/-- For an even set, any pair projecting to consecutive residues can be the
endpoints, if the projection is injective on the set. -/
theorem even_path_of_unit_step (A : Finset G) (f : G →+ ZMod m)
    (hm : 1 < m) (even : Even A.card) (inj : Set.InjOn f ↑A)
    {x y : G} (hx : x ∈ A) (hy : y ∈ A) (step : f x - f y = 1) : HasPath A x y := by
  classical
  obtain ⟨r, hr⟩ := even
  rw [← two_mul] at hr
  have pos : 0 < A.card := Finset.card_pos.mpr ⟨x, hx⟩
  let c := - f x
  let t (z : G) := (f z + c).val
  have tinj : Function.Injective (fun z : A => t z.val) :=
    fun z w h => Subtype.ext (inj z.property w.property
      (add_right_cancel (ZMod.val_injective m h)))
  let : LinearOrder A := LinearOrder.lift' (fun z : A => t z.val) tinj
  let e := Fintype.orderIsoFinOfCardEq A ((Fintype.card_coe A).trans hr)
  let a := fun i : ℕ => if hi : i < 2*r then (e ⟨i, hi⟩).val else (0 : G)
  have ha (i : ℕ) (hi : i < 2*r) : a i = (e ⟨i, hi⟩).val := dite_eq_left hi
  have listed : Set.BijOn a (Set.Iio (2*r)) (↑A : Set G) := by
    constructor
    · intro i hi
      rw [ha i hi]
      exact (e ⟨i, hi⟩).property
    constructor
    · intro i hi j hj h
      rw [ha i hi, ha j hj] at h
      exact congrArg Fin.val (e.injective (Subtype.ext h))
    · intro z hz
      obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
      exact ⟨i.val, i.isLt, (ha i.val i.isLt).trans (congrArg Subtype.val hi)⟩
  have sorted : StrictMonoOn (fun i => t (a i)) (Set.Iio (2*r)) := by
    intro i hi j hj hij
    change t (a i) < t (a j)
    rw [ha i hi, ha j hj]
    exact e.strictMono (show (⟨i, hi⟩ : Fin (2*r)) < ⟨j, hj⟩ from hij)
  have first : a 0 = x := by
    obtain ⟨i, hi, h⟩ := listed.surjOn hx
    by_cases h0 : i = 0
    · exact h0 ▸ h
    have lt : t (a 0) < t (a i) := sorted (show 0 < 2*r by omega) hi (Nat.pos_of_ne_zero h0)
    rw [h, show t x = 0 by simp [t, c]] at lt
    omega
  have last : a (2*r-1) = y := by
    have ty : t y = m-1 := by
      have ey : f y + c = ((m-1 : ℕ) : ZMod m) := by
        rw [Nat.cast_sub hm.le, ZMod.natCast_self, Nat.cast_one, zero_sub, ← step, neg_sub, sub_eq_add_neg]
      unfold t
      rw [ey, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨i, hi, h⟩ := listed.surjOn hy
    change i < 2*r at hi
    by_cases he : i = 2*r-1
    · exact he ▸ h
    have lt : t (a i) < t (a (2*r-1)) :=
      sorted hi (show 2*r-1 < 2*r by omega) (by omega)
    rw [h, ty] at lt
    have : t (a (2*r-1)) < m := ZMod.val_lt _
    omega
  have hp := even_path_sorted A f c r (by omega) hr a listed sorted
  rwa [first, last] at hp

/-- An even subset of a prime cyclic group has a rainbow spanning path
between *any* two distinct prescribed vertices. -/
theorem prime_even_path {p : ℕ} [hp : Fact p.Prime] (A : Finset (ZMod p))
    (even : Even A.card) {x y : ZMod p} (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) :
    HasPath A x y := by
  let f : ZMod p →+ ZMod p := {
    toFun := fun a => (x-y)⁻¹ * a
    map_zero' := mul_zero _
    map_add' := mul_add _ }
  have hn := sub_ne_zero.mpr ne
  refine even_path_of_unit_step A f hp.out.one_lt even ?_ hx hy ?_
  · intro u _ v _ h
    exact mul_left_cancel₀ (inv_ne_zero hn) h
  · rw [← map_sub]
    exact inv_mul_cancel₀ hn

/-- A single uniquely represented restricted sum suffices in prime order. -/
theorem prime_even_of_unique {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (size : 2 < A.card) (even : Even A.card) {x y : ZMod p}
    (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) (unique : UniqueSum A x y) : HasCycle A :=
  (prime_even_path A even hx hy ne).close size unique

end OpenStaircase

end SunCyclicSums
