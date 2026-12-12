import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
A step-only obstruction for Isbell's Gordon game (Niu, arXiv:2612.15582,
§5.2). No function of the last White step alone can prescribe even
three legal replies, uniformly over White play, for any prime p ≥ 11.
-/

namespace IsbellGordonGamePrimes

variable {p : ℕ} [Fact p.Prime]

-- A single rule f is in force from the first move. Coordinates are additive;
-- q x is the total displacement for a White step x and Black reply f x.
def q (f : ZMod p → ZMod p) (x : ZMod p) := x + f x

def Next (f : ZMod p → ZMod p) (x y : ZMod p) : Prop :=
  y ≠ 0 ∧ y ≠ x ∧ y ≠ f x ∧ y ≠ -f x ∧ y ≠ -q f x

-- At the fifth ply the counter is at q x + q y, having visited also
-- 0, x, q x, q x + y. Offsets to those four positions are forbidden.
def Fifth (f : ZMod p → ZMod p) (x y z : ZMod p) : Prop :=
  z ≠ 0 ∧ z ≠ x ∧ z ≠ f x ∧ z ≠ y ∧ z ≠ f y ∧
  z ≠ -f y ∧ z ≠ -q f y ∧ z ≠ -f x - q f y ∧ z ≠ -q f x - q f y

/-- Legality requirements on the first three Black replies. -/
structure ThreeReplies (f : ZMod p → ZMod p) : Prop where
  first : ∀ x, x ≠ 0 → f x ≠ 0 ∧ f x ≠ x ∧ f x ≠ -x
  second : ∀ x y, x ≠ 0 → Next f x y →
    f y ≠ 0 ∧ f y ≠ x ∧ f y ≠ f x ∧ f y ≠ y ∧
    q f y ≠ 0 ∧ q f y ≠ -f x ∧ q f y ≠ -q f x
  third : ∀ x y z, x ≠ 0 → Next f x y → Fifth f x y z →
    f z ≠ 0 ∧ f z ≠ x ∧ f z ≠ f x ∧ f z ≠ y ∧ f z ≠ f y ∧ f z ≠ z ∧
    q f z ≠ 0 ∧ q f z ≠ -f y ∧ q f z ≠ -q f y ∧
    q f z ≠ -f x - q f y ∧ q f z ≠ -q f x - q f y

namespace ThreeReplies

variable {f : ZMod p → ZMod p} (h : ThreeReplies f)
include h

private lemma q_ne {x : ZMod p} (hx : x ≠ 0) : q f x ≠ 0 := by
  intro e
  apply (h.first x hx).2.2
  unfold q at e
  linear_combination e

-- A step z whose reply is already spent must itself be illegal.
private lemma forbidden {x z : ZMod p} (hx : x ≠ 0) (hz : z ≠ 0)
    (hzx : z ≠ x) (hzu : z ≠ f x) (he : f z = x ∨ f z = f x) :
    z = -f x ∨ z = -q f x := by
  by_contra! hn
  obtain ⟨_, a, b, _⟩ := h.second x z hx ⟨hz, hzx, hzu, hn.1, hn.2⟩
  exact he.elim a b

private lemma blocked {x y z : ZMod p} (hx : x ≠ 0) (hz : z ≠ 0)
    (hzx : z ≠ x) (hzu : z ≠ f x) (he : f z = x ∨ f z = f x)
    (hy : Next f x y) (hzy : z ≠ y) (ha : f y ≠ z) (hb : f y ≠ -z) :
    q f y = -z ∨ q f y = -f x - z ∨ q f y = -q f x - z := by
  by_contra! hn
  obtain ⟨_, a, b, _⟩ := h.third x y z hx hy
    ⟨hz, hzx, hzu, hzy, Ne.symm ha, by intro e; apply hb; linear_combination e,
      by intro e; apply hn.1; linear_combination e,
      by intro e; apply hn.2.1; linear_combination e,
      by intro e; apply hn.2.2; linear_combination e⟩
  exact he.elim a b

private lemma collision {x z : ZMod p} (hx : x ≠ 0) (hz : z ≠ 0)
    (hzx : z ≠ x) (he : f z = f x) : z = -q f x := by
  obtain ⟨_, a, b⟩ := h.first z hz
  exact (h.forbidden hx hz hzx (by rw [← he]; exact Ne.symm a) (.inr he)).resolve_left
    (by intro e; apply b; linear_combination he + e)

omit h in
private lemma outside (hp : 11 ≤ p) (a b c d e g i j k : ZMod p) :
    ∃ y : ZMod p, y ≠ 0 ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d ∧ y ≠ e ∧ y ≠ g ∧
      y ≠ i ∧ y ≠ j ∧ y ≠ k := by
  let xs : List (ZMod p) := [0, a, b, c, d, e, g, i, j, k]
  let s := xs.toFinset
  have bound : s.card ≤ 10 := List.toFinset_card_le xs
  have ex : ∃ y, y ∉ s := by
    by_contra! han
    have hu : s = Finset.univ := Finset.eq_univ_of_forall han
    rw [hu, Finset.card_univ, ZMod.card] at bound
    omega
  obtain ⟨y, hy⟩ := ex
  exact ⟨y, by simpa [s, xs] using hy⟩

-- For a fixed output u, capture any nonzero preimages with just two points.
private lemma small_fiber (u : ZMod p) :
    ∃ a b, ∀ y, y ≠ 0 → f y = u → y = a ∨ y = b := by
  by_cases ha : ∃ a, a ≠ 0 ∧ f a = u
  · obtain ⟨a, ha, e⟩ := ha
    refine ⟨a, -q f a, fun y hy ey => or_iff_not_imp_left.mpr fun ne => ?_⟩
    exact h.collision ha hy ne (ey.trans e.symm)
  exact ⟨0, 0, fun y hy ey => (ha ⟨y, hy, ey⟩).elim⟩

private lemma restriction {x z y : ZMod p} (hx : x ≠ 0) (hz : z ≠ 0)
    (hzx : z ≠ x) (he : f z = f x) (hy : Next f x y) (hy' : Next f z y)
    (hb : f y ≠ -z) : q f y = -z ∨ q f y = x := by
  have ez := h.collision hx hz hzx he
  have uz : z ≠ f x := by rw [← he]; exact Ne.symm (h.first z hz).2.1
  have ha := (h.second z y hz hy').2.1
  rcases h.blocked hx hz hzx uz (.inr he) hy hy'.2.1.symm ha hb with e | e | e
  · exact .inl e
  · right
    unfold q at ez
    linear_combination e - ez
  · exfalso
    apply h.q_ne hy.1
    linear_combination e - ez

omit h in
private lemma two (hp : 11 ≤ p) : (2 : ZMod p) ≠ 0 := by
  simpa using (show ((2 : ℕ) : ZMod p) ≠ 0 from
    by rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

private lemma inject (hp : 11 ≤ p) {x z : ZMod p} (hx : x ≠ 0) (hz : z ≠ 0)
    (he : f z = f x) : z = x := by
  by_contra hzx
  have ez := h.collision hx hz hzx he
  have ex := h.collision hz hx (Ne.symm hzx) he.symm
  obtain ⟨a, b, hab⟩ := h.small_fiber (-x)
  obtain ⟨c, d, hcd⟩ := h.small_fiber (-z)
  obtain ⟨y, hy, yx, yz, yu, yn, ya, yb, yc, yd, _⟩ :=
    outside hp x z (f x) (-f x) a b c d 0
  have hyx : Next f x y := ⟨hy, yx, yu, yn, by rw [← ez]; exact yz⟩
  have hyz : Next f z y := ⟨hy, yz, by rwa [he], by rwa [he], by rw [← ex]; exact yx⟩
  have A := h.restriction hx hz hzx he hyx hyz (fun e => (hcd y hy e).elim yc yd)
  have B := h.restriction hz hx (Ne.symm hzx) he.symm hyz hyx (fun e => (hab y hy e).elim ya yb)
  rcases A with A | A <;> rcases B with B | B
  · apply hzx; linear_combination A - B
  · exact (mul_ne_zero (two hp) hz) (by linear_combination A - B)
  · exact (mul_ne_zero (two hp) hx) (by linear_combination B - A)
  · apply hzx; linear_combination A - B

private lemma onto (hp : 11 ≤ p) {u : ZMod p} (hu : u ≠ 0) :
    ∃ a, a ≠ 0 ∧ f a = u := by
  let g : {x : ZMod p // x ≠ 0} → {x : ZMod p // x ≠ 0} :=
    fun x => ⟨f x, (h.first x x.2).1⟩
  have hg : Function.Injective g := fun x y e =>
    Subtype.ext (h.inject hp y.2 x.2 (congrArg Subtype.val e))
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hg ⟨u, hu⟩
  exact ⟨a, a.2, congrArg Subtype.val ha⟩

-- The displacement t has at most one preimage besides -t.
private lemma displacement (hp : 11 ≤ p) (t : ZMod p) :
    ∃ b, ∀ y, y ≠ 0 → q f y = t → y ≠ -t → y = b := by
  by_cases ht : t = 0
  · exact ⟨0, fun y hy e _ => (h.q_ne hy (e.trans ht)).elim⟩
  obtain ⟨a, ha, ea⟩ := h.onto hp (neg_ne_zero.mpr ht)
  refine ⟨if a = 2*t then a else t-a, ?_⟩
  intro y hy e yn
  have E : y = a ∨ y = t - a := by
    by_contra! hn
    have ne : y ≠ t := by
      intro et
      apply (h.first y hy).1
      unfold q at e
      linear_combination e - et
    have hy' : Next f a y := by
      unfold Next q
      rw [ea, neg_neg]
      exact ⟨hy, hn.1, yn, ne, by intro ey; apply hn.2; linear_combination ey⟩
    exact (h.second a y ha hy').2.2.2.2.2.1 (by rw [ea, neg_neg, e])
  rcases E with ey | ey
  · subst a
    unfold q at e
    rw [ite_eq_left (show y = 2*t by linear_combination e - ea)]
  · split
    · rename_i h2
      exact (yn (by linear_combination ey - h2)).elim
    · exact ey

-- One of the last two blocked displacements is zero.
private lemma involution (hp : 11 ≤ p) {c : ZMod p} (hc : c ≠ 0) : f (f c) = c := by
  by_contra nec
  let d := f c
  obtain ⟨hd, nd, _⟩ := h.first c hc
  change d ≠ 0 at hd
  have cd : c ≠ d := nd.symm
  have cf : c ≠ f d := Ne.symm nec
  have forb := h.forbidden hd hc cd cf (.inl rfl)
  let t := if c = -f d then -q f d - c else -f d - c
  obtain ⟨u, hu, eu⟩ := h.onto hp hc
  obtain ⟨v, hv, ev⟩ := h.onto hp (neg_ne_zero.mpr hc)
  obtain ⟨b, hb⟩ := h.displacement hp (-c)
  obtain ⟨a, ha⟩ := h.displacement hp t
  obtain ⟨y, hy, yd, yf, yn, yq, yu, yv, yb, yt, ya⟩ :=
    outside hp d (f d) (-f d) (-q f d) u v b (-t) a
  have ny : Next f d y := ⟨hy, yd, yf, yn, yq⟩
  have yc : y ≠ c := fun e => forb.elim (fun l => yn (e.trans l)) (fun l => yq (e.trans l))
  have bl := h.blocked hd hc cd cf (.inl rfl) ny yc.symm
    (fun e => yu (h.inject hp hu hy (e.trans eu.symm)))
    (fun e => yv (h.inject hp hv hy (e.trans ev.symm)))
  have eq : q f y = t := by
    rcases bl with e | e | e
    · exact (yb (hb y hy e (by rwa [neg_neg]))).elim
    · unfold t
      split
      · rename_i en
        apply False.elim
        apply h.q_ne hy
        linear_combination e - en
      · exact e
    · unfold t
      split
      · exact e
      · rename_i en
        apply False.elim
        apply h.q_ne hy
        linear_combination e - (forb.resolve_left en)
  exact ya (ha y hy eq yt)

private def Pair (f : ZMod p → ZMod p) (t : ZMod p) : Prop :=
  t ≠ 0 ∧ f (-t) = 2*t ∧ f (2*t) = -t

private lemma form (hp : 11 ≤ p) {x : ZMod p} (hx : x ≠ 0) :
    Pair f (q f x) ∧ (x = -q f x ∨ x = 2*q f x) := by
  have i := h.involution hp hx
  obtain ⟨hu, nu, _⟩ := h.first x hx
  have eu : q f (f x) = q f x := by unfold q; rw [i, add_comm]
  have E : x = -q f x ∨ f x = -q f x := by
    by_contra! hn
    obtain ⟨a, ha⟩ := h.displacement hp (q f x)
    exact nu ((ha (f x) hu eu hn.2).trans (ha x hx rfl hn.1).symm)
  rcases E with e | e
  · have u : f x = 2*q f x := by unfold q at e ⊢; linear_combination -e
    refine ⟨⟨h.q_ne hx, ?_, ?_⟩, .inl e⟩
    · rw [← e]; exact u
    · rw [← u, i]; exact e
  · have u : x = 2*q f x := by unfold q at e ⊢; linear_combination -e
    refine ⟨⟨h.q_ne hx, ?_, ?_⟩, .inr u⟩
    · rw [← e, i]; exact u
    · rw [← u]; exact e

private lemma opposite (hp : 11 ≤ p) {a : ZMod p} (ha : Pair f a) : ¬Pair f (-a) := by
  intro hn
  obtain ⟨na, _, ea⟩ := ha
  have xa := mul_ne_zero (two hp) na
  have ne : 2*a ≠ -a := by rw [← ea]; exact ((h.first _ xa).2.1).symm
  have qa : q f (2*a) = a := by unfold q; rw [ea]; ring
  have hy : Next f (2*a) (2*(-a)) := by
    unfold Next
    rw [qa, ea, neg_neg]
    refine ⟨mul_ne_zero (two hp) hn.1, ?_, ?_, ?_, ?_⟩
    · intro e; apply mul_ne_zero (two hp) xa; linear_combination -e
    · intro e; apply na; linear_combination -e
    · intro e; apply ne; linear_combination -e
    · intro e; apply na; linear_combination -e
  apply (h.second _ _ xa hy).2.2.2.2.2.2
  unfold q
  rw [hn.2.2, ea]
  ring

private lemma sign (hp : 11 ≤ p) {a : ZMod p} (na : a ≠ 0) : Pair f a ∨ Pair f (-a) := by
  obtain ⟨t, et | et⟩ := h.form hp na
  · right
    rwa [show -a = q f a by linear_combination -et]
  obtain ⟨u, eu | eu⟩ := h.form hp (neg_ne_zero.mpr na)
  · left
    rwa [show a = q f (-a) by linear_combination -eu]
  exfalso
  apply h.opposite hp t
  rwa [show -q f a = q f (-a) from mul_left_cancel₀ (two hp)
    (by linear_combination et + eu)]

private lemma double (hp : 11 ≤ p) {a : ZMod p} (ha : Pair f a) : Pair f (2*a) := by
  have xa := mul_ne_zero (two hp) ha.1
  apply (h.sign hp xa).resolve_right
  intro hn
  have e := hn.2.1
  rw [neg_neg, ha.2.2] at e
  apply (h.first _ xa).2.1
  rw [ha.2.2]
  linear_combination -e

private lemma missing (hp : 11 ≤ p) :
    ∃ a b, Pair f a ∧ Pair f b ∧ ¬Pair f (a + b) := by
  by_contra! closed
  obtain ⟨a, ha⟩ := (show ∃ a, Pair f a from ⟨_, (h.form hp one_ne_zero).1⟩)
  have ind : ∀ n : ℕ, Pair f (((n+1 : ℕ) : ZMod p)*a) := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact closed _ _ ih ha
  have e := (ind (p-1)).1
  rw [Nat.sub_add_cancel (by omega), ZMod.natCast_self, zero_mul] at e
  exact e rfl

private lemma finish (hp : 11 ≤ p) {a b : ZMod p}
    (ha : Pair f a) (hb : Pair f b) (miss : ¬Pair f (a+b)) (nab : a ≠ -3*b) : False := by
  have xa := mul_ne_zero (two hp) ha.1
  have ab : a ≠ b := by
    intro e
    apply miss
    rw [← e, ← two_mul]
    exact h.double hp ha
  have nz : a+b ≠ 0 := by
    intro e
    apply h.opposite hp ha
    rwa [show -a = b by linear_combination -e]
  have hc := (h.sign hp nz).resolve_left miss
  have ba : b ≠ -(2*a) := by
    intro e
    apply h.opposite hp (h.double hp ha)
    rwa [← e]
  have an : a ≠ -(2*b) := by
    intro e
    apply h.opposite hp (h.double hp hb)
    rwa [← e]
  have qa : q f (2*a) = a := by unfold q; rw [ha.2.2]; ring
  have qb : q f (-b) = b := by unfold q; rw [hb.2.1]; ring
  have qc : q f (a+b) = -(a+b) := by
    have e := hc.2.1
    rw [neg_neg] at e
    unfold q
    rw [e]
    ring
  have n : Next f (2*a) (-b) := by
    unfold Next
    rw [qa, ha.2.2, neg_neg]
    refine ⟨neg_ne_zero.mpr hb.1, ?_, ?_, ?_, ?_⟩
    · intro e; apply ba; linear_combination -e
    · intro e; apply ab; linear_combination e
    · intro e; apply nz; linear_combination -e
    · intro e; apply ab; linear_combination e
  have m : Fifth f (2*a) (-b) (a+b) := by
    unfold Fifth
    rw [qa, qb, ha.2.2, hb.2.1, neg_neg]
    refine ⟨nz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e; apply ab; linear_combination -e
    · intro e; apply ba; linear_combination e
    · intro e; apply an; linear_combination e
    · intro e; apply ab; linear_combination e
    · intro e; apply nab; linear_combination e
    · intro e; apply an; linear_combination e
    · intro e; apply mul_ne_zero (two hp) hb.1; linear_combination e
    · intro e; apply mul_ne_zero (two hp) nz; linear_combination e
  apply (h.third _ _ _ xa n m).2.2.2.2.2.2.2.2.2.2
  rw [qa, qb, qc]
  ring

end ThreeReplies

/-- For every prime p ≥ 11, White can spoil any fixed step-only
Black rule within the first three replies. -/
theorem noThreeReplies (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p)
    (f : ZMod p → ZMod p) : ¬ThreeReplies f := by
  intro h
  obtain ⟨a, b, ha, hb, miss⟩ := h.missing hp
  by_cases e : a = -3*b
  · apply h.finish hp hb ha (by rwa [add_comm])
    intro e'
    have h2 := ThreeReplies.two (p := p) hp
    apply mul_ne_zero h2 (mul_ne_zero h2 (mul_ne_zero h2 ha.1))
    linear_combination -e + 3*e'
  exact h.finish hp ha hb miss e

end IsbellGordonGamePrimes
