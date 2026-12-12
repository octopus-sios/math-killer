import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Diameter-three blocks for Prizmic (arXiv:2612.04745v1), Questions 7.1 and 7.3.
Theorem `interval` treats the first interval [q²/2, q²/2 + q/2] at degree q/2
for q a power of two ≥ 128. See `BlockPoint` for the precise conclusions.

The core consists of the vectors whose first coordinate has L-bit 1.
Inserting independent extra vectors on a single vertical line costs one old
edge at each affected core vertex. The routing argument first finds labels,
then lifts them to the two intermediate vertices in a walk of length three.
-/

namespace WienerDiameterGap
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

omit [Fintype F] in
private lemma twice (x : F) : x + x = 0 := by
  rw [← two_mul, show (2 : F) = 0 from by exact_mod_cast CharP.cast_eq_zero F 2, zero_mul]

omit [Fintype F] in
private lemma sw {x y z : F} : x + y = z ↔ x = z + y := by
  constructor
  · intro h
    rw [← h, add_assoc, twice, add_zero]
  · intro h
    rw [h, add_assoc, twice, add_zero]

omit [Fintype F] in
private lemma zadd {x y : F} : x + y = 0 ↔ x = y := by rw [sw, zero_add]

private lemma bit (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private def fiber (f : F → ZMod 2) (e : ZMod 2) : Finset F := univ.filter (fun x => f x = e)

omit [Field F] [CharP F 2] in
@[simp] private lemma mf {f : F → ZMod 2} {e : ZMod 2} {x : F} :
    x ∈ fiber f e ↔ f x = e := by simp [fiber]

omit [Field F] [Fintype F] [CharP F 2] in
private lemma inj_le {U V : Finset F} (f : F → F) (hf : Function.Injective f)
    (h : ∀ x ∈ U, f x ∈ V) : U.card ≤ V.card := by
  exact card_le_card_of_injOn f h hf.injOn

omit [CharP F 2] in
private lemma half (L : F →+ ZMod 2) (hL : ∃ t, L t = 1) (e : ZMod 2) :
    2 * (fiber L e).card = Fintype.card F := by
  obtain ⟨t, ht⟩ := hL
  have equ : (fiber L 0).card = (fiber L 1).card := by
    apply le_antisymm
    · apply inj_le (· + t) (add_left_injective t)
      intro x hx
      simp [map_add, ht, mf.mp hx]
    · apply inj_le (· + t) (add_left_injective t)
      intro x hx
      simp only [mf, map_add, ht, mf.mp hx, twice]
  have u : fiber L 0 ∪ fiber L 1 = univ := by ext x; simp [bit (L x)]
  have ds : Disjoint (fiber L 0) (fiber L 1) := by
    rw [disjoint_left]
    intro x h g
    exact zero_ne_one ((mf.mp h).symm.trans (mf.mp g))
  have s := card_union_of_disjoint ds
  rw [u, card_univ] at s
  rcases bit e with rfl | rfl <;> omega

omit [Field F] [CharP F 2] in
private lemma pre_count (g : F → F) (hg : Function.Injective g) (V : Finset F) :
    (univ.filter fun t => g t ∈ V).card ≤ V.card :=
  inj_le g hg fun _ h => (mem_filter.mp h).2

omit [Field F] [CharP F 2] in
private lemma four (U V : Finset F) (a b c d : F → F)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Function.Injective c) (hd : Function.Injective d)
    (h : ∀ t ∈ U, a t ∈ V ∨ b t ∈ V ∨ c t ∈ V ∨ d t ∈ V) :
    U.card ≤ 4 * V.card := by
  let W := fun (f : F → F) => univ.filter fun t => f t ∈ V
  have ss : U ⊆ W a ∪ (W b ∪ (W c ∪ W d)) := by
    intro x hx
    simpa [W] using h x hx
  have hw (f : F → F) (hf : Function.Injective f) : (W f).card ≤ V.card := pre_count f hf V
  have := card_le_card ss
  have := card_union_le (W a) (W b ∪ (W c ∪ W d))
  have := card_union_le (W b) (W c ∪ W d)
  have := card_union_le (W c) (W d)
  have := hw a ha
  have := hw b hb
  have := hw c hc
  have := hw d hd
  omega

private def agrees (L : F →+ ZMod 2) (g : F → F) : Finset F :=
  univ.filter (fun x => L x = L (g x))

private def good (L : F →+ ZMod 2) (g : F → F) : Finset F :=
  univ.filter (fun x => L x = 1 ∧ L (g x) = 1)

-- Because both marginals are balanced, the two types of agreement have equal size.
omit [CharP F 2] in
private lemma agree_count (L : F →+ ZMod 2) (hL : ∃ t, L t = 1)
    (g : F → F) (hg : Function.Injective g) :
    (agrees L g).card ≤ 2 * (good L g).card := by
  let U := fiber L 1
  let V := univ.filter fun x => g x ∈ U
  have hc : V.card = U.card := by
    refine le_antisymm (pre_count g hg U) ?_
    have : U ⊆ V.image g := by
      intro y hy
      obtain ⟨x, rfl⟩ := (Finite.injective_iff_surjective.mp hg) y
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩
    exact (card_le_card this).trans card_image_le
  have hI : U ∩ V = good L g := by ext x; simp [U, V, good]
  have ss : agrees L g ⊆ (U ∩ V) ∪ (univ \ (U ∪ V)) := by
    intro x hx
    have e : L x = L (g x) := (mem_filter.mp hx).2
    by_cases h : L (g x) = 1 <;> simp [h, U, V, e]
  have h := (card_le_card ss).trans (card_union_le _ _)
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at h
  have hu := card_union_add_card_inter U V
  have hf : 2 * U.card = Fintype.card F := half L hL 1
  rw [← hI]
  omega

omit [Fintype F] [CharP F 2] in
private lemma aff_inj (a b : F) (hb : b ≠ 0) :
    Function.Injective (fun t => a + b * t) :=
  fun _ _ h => mul_left_cancel₀ hb (add_left_cancel h)

omit [Fintype F] [CharP F 2] in
private lemma recip_inj (a b c : F) (hc : c ≠ 0) :
    Function.Injective (fun x => a + c / (x + b)) := by
  intro x y he
  have h : c / (x + b) = c / (y + b) := add_left_cancel he
  simp only [div_eq_mul_inv] at h
  exact add_right_cancel (inv_injective (mul_left_cancel₀ hc h))

omit [Fintype F] [CharP F 2] in
private lemma divInj {b : F} (hb : b ≠ 0) : Function.Injective (fun t => t / b) := by
  intro x y he
  simpa only [div_mul_cancel₀ _ hb] using congrArg (· * b) he

private lemma affine_many (L : F →+ ZMod 2) (hL : ∃ t, L t = 1)
    (a b : F) (hb : b ≠ 0) (h1 : b ≠ 1) :
    Fintype.card F ≤ 4 * (good L (fun x => a + b*x)).card := by
  let g := fun x => a + b*x
  have hn : 1 + b ≠ 0 := mt zadd.mp (Ne.symm h1)
  have h : (fiber L (L a)).card ≤ (agrees L g).card := by
    apply inj_le (fun t => t / (1 + b)) (divInj hn)
    intro t ht
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have hh : t / (1 + b) + b * (t / (1 + b)) = t := by
      rw [← one_add_mul, mul_div_cancel₀ _ hn]
    rw [show g (t / (1 + b)) = a + b * (t / (1 + b)) from rfl, map_add, ← sw]
    rw [← map_add, hh, mf.mp ht]
  have := half L hL (L a)
  have ha := agree_count L hL g (aff_inj _ _ hb)
  change Fintype.card F ≤ 4 * (good L g).card
  omega

-- Four nonzero dilates whose sum vanishes but whose reciprocals do not sum to zero.
private lemma multipliers (hq : 128 ≤ Fintype.card F) :
    ∃ a b c d : F, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      a + b + (c + d) = 0 ∧ a⁻¹ + b⁻¹ + (c⁻¹ + d⁻¹) ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ ({0, 1} : Finset F) := by
    by_contra! h
    have := card_le_card (show univ ⊆ ({0, 1} : Finset F) from fun t _ => h t)
    rw [card_univ] at this
    have := card_insert_le (0 : F) {1}
    rw [card_singleton] at this
    omega
  obtain ⟨c, hc⟩ : ∃ c : F, c ∉ ({0, 1, a, a+1} : Finset F) := by
    by_contra! h
    have := card_le_card (show univ ⊆ ({0, 1, a, a+1} : Finset F) from fun t _ => h t)
    rw [card_univ] at this
    have := card_insert_le (0 : F) {1, a, a+1}
    have := card_insert_le (1 : F) {a, a+1}
    have := card_insert_le a {a+1}
    rw [card_singleton] at this
    omega
  simp only [mem_insert, mem_singleton, not_or] at ha hc
  have b : a+1 ≠ 0 := mt zadd.mp ha.2
  have d : c+1 ≠ 0 := mt zadd.mp hc.2.1
  refine ⟨a, a+1, c, c+1, ha.1, b, hc.1, d, ?_, ?_⟩
  · rw [← add_assoc a, twice, ← add_assoc c, twice, zero_add, twice]
  have aux (x : F) (hx : x ≠ 0) (hy : x+1 ≠ 0) :
      x⁻¹ + (x+1)⁻¹ = (x*(x+1))⁻¹ := by
    field_simp
    rw [add_right_comm, twice, zero_add]
  rw [aux a ha.1 b, aux c hc.1 d, ne_eq, zadd, inv_inj]
  intro eq
  have e : (c+a)*(c+a+1) = 0 := by
    calc
      _ = c*(c+1)+a*(a+1)+(a*c+a*c) := by ring
      _ = 0 := by rw [eq, twice, twice, add_zero]
  rcases mul_eq_zero.mp e with h | h
  · exact hc.2.2.1 (zadd.mp h)
  · exact hc.2.2.2 (sw.mp (zadd.mp h) |>.trans (add_comm _ _))

-- Take 0⁻¹ = 0, as in Lean, so the reciprocal map permutes the whole field.
-- For each t with L(K/t) = 1, the four bit differences cannot be all ones.
-- Count agreements and then divide by two using the balanced marginals.
private lemma inverse_many (L : F →+ ZMod 2) (hL : ∃ t, L t = 1)
    (hq : 128 ≤ Fintype.card F) (i j k : F) (hk : k ≠ 0) :
    Fintype.card F ≤ 16 * (good L (fun x => i + k / (x + j))).card := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hs, hu⟩ := multipliers hq
  let K := k * (a⁻¹ + b⁻¹ + (c⁻¹ + d⁻¹))
  have hK : K ≠ 0 := mul_ne_zero hk hu
  let g := fun x => i + k / (x + j)
  let U := univ.filter fun t => L (K / t) = 1
  have hU : (fiber L 1).card ≤ U.card := by
    apply inj_le (fun x => K/x) (by simpa using recip_inj 0 0 K hK)
    intro x hx
    have hh : K / (K / x) = x := by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hK]
    exact mem_filter.mpr ⟨mem_univ _, by rw [hh]; exact mf.mp hx⟩
  let V := agrees L g
  let w := fun a t => j + a*t
  have h : U.card ≤ 4 * V.card := by
    apply four U V (w a) (w b) (w c) (w d) (aff_inj _ _ ha) (aff_inj _ _ hb)
      (aff_inj _ _ hc) (aff_inj _ _ hd)
    intro t ht
    by_contra! no
    have one (u : F) (hn : w u t ∉ V) :
        L (u*t) + L (k / (u*t)) = 1 + (L j + L i) := by
      have ne : L (w u t) ≠ L (g (w u t)) :=
        fun e => hn (mem_filter.mpr ⟨mem_univ _, e⟩)
      have : w u t + j = u*t := by unfold w; rw [add_right_comm, twice, zero_add]
      unfold g at ne
      rw [this, map_add, map_add] at ne
      revert ne
      generalize L j = A
      generalize L i = B
      generalize L (u*t) = C
      generalize L (k / (u*t)) = D
      revert A B C D
      decide
    have hsum : (a*t + b*t + (c*t+d*t)) +
        (k / (a*t) + k / (b*t) + (k / (c*t) + k / (d*t))) = K / t := by
      rw [← add_mul, ← add_mul, ← add_mul, hs, zero_mul, zero_add]
      simp only [K, div_eq_mul_inv, mul_inv_rev]
      ring
    have he := (mem_filter.mp ht).2
    rw [← hsum] at he
    have add4 (A B C D E G H I : F) :
        A+B+(C+D)+(E+G+(H+I)) = (A+E)+(B+G)+((C+H)+(D+I)) := by ac_rfl
    rw [add4] at he
    simp only [map_add] at he
    rw [
      one a no.1, one b no.2.1, one c no.2.2.1, one d no.2.2.2, twice] at he
    exact zero_ne_one he
  have := half L hL 1
  have hh : V.card ≤ 2 * (good L g).card := agree_count L hL g (recip_inj i j k hk)
  change Fintype.card F ≤ 16 * (good L g).card
  omega

-- Equation on the labels of the two intermediate vertices.
private def eqn (i j d x y : F) : Prop := i*x+j*y+d*x*y = i*j

-- The two cases give a permutation solving the route equation off at most one label.
private lemma many (L : F →+ ZMod 2) (hL : ∃ t, L t = 1)
    (hq : 128 ≤ Fintype.card F) (i j d : F) (hi : i ≠ 0) (hj : j ≠ 0)
    (hd : d ≠ 1) (hij : d = 0 → i ≠ j) :
    ∃ (g : F → F) (z : F), Function.Injective g ∧ 6 ≤ (good L g).card ∧
      ∀ x, x ≠ z → eqn i j d x (g x) := by
  by_cases h : d = 0
  · have hb := div_ne_zero hi hj
    have hu : i/j ≠ 1 := mt (div_eq_one_iff_eq hj).mp (hij h)
    refine ⟨_, 0, aff_inj i _ hb, ?_, ?_⟩
    · have := affine_many L hL i _ hb hu
      omega
    intro x _
    unfold eqn
    rw [h, zero_mul, zero_mul, add_zero, mul_add, ← mul_assoc j, mul_div_cancel₀ _ hj,
      add_comm (j*i), ← add_assoc, twice, zero_add, mul_comm]
  let k := i*j*(1+d)/d^2
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hi hj)
    (mt zadd.mp (Ne.symm hd))) (pow_ne_zero _ h)
  refine ⟨_, j/d, recip_inj (i/d) (j/d) k hk, ?_, ?_⟩
  · have := inverse_many L hL hq (i/d) (j/d) k hk
    omega
  intro x hx
  let y := i/d + k / (x + j/d)
  have hn : x+j/d ≠ 0 := mt zadd.mp hx
  have hxy : (x+j/d)*(y+i/d) = k := by
    unfold y
    rw [add_right_comm (i/d), twice, zero_add, mul_div_cancel₀ _ hn]
  unfold eqn
  change i*x+j*y+d*x*y = _
  apply mul_left_cancel₀ h
  suffices d*(i*x+j*y+d*x*y)+i*j = d*(i*j)+i*j from add_right_cancel this
  calc
    d*(i*x+j*y+d*x*y)+i*j = d^2 * ((x+j/d)*(y+i/d)) := by field_simp; ring
    _ = d*(i*j) + i*j := by rw [hxy]; unfold k; field_simp; ring

-- Once y = x+h, there can be at most two solutions.
omit [Fintype F] in
private lemma roots (i j d h : F) (hij : d = 0 → i ≠ j) :
    ∃ u v : F, ∀ x, eqn i j d x (x+h) → x = u ∨ x = v := by
  by_cases e : ∃ u, eqn i j d u (u+h)
  · obtain ⟨u, hu⟩ := e
    refine ⟨u, (i+j+d*h)/d + u, ?_⟩
    intro x hx
    by_cases hxu : x = u
    · exact Or.inl hxu
    right
    have hp : (x+u)*(i+j+d*h + d*(x+u)) = 0 := by
      calc
        _ = (x+u)*(i+j+d*h + d*(x+u))+(j*h+j*h) := by rw [twice, add_zero]
        _ = (i*x+j*(x+h)+d*x*(x+h))+(i*u+j*(u+h)+d*u*(u+h))+(d*x*u+d*x*u) := by ring
        _ = 0 := by rw [show i*x+j*(x+h)+d*x*(x+h) = i*j from hx,
          show i*u+j*(u+h)+d*u*(u+h) = i*j from hu, twice, twice, zero_add]
    have hn := zadd.mp ((mul_eq_zero.mp hp).resolve_left (mt zadd.mp hxu))
    have hd : d ≠ 0 := by
      intro hd
      rw [hd, zero_mul, add_zero, zero_mul] at hn
      exact hij hd (zadd.mp hn)
    rw [← sw, eq_div_iff hd, mul_comm, hn]
  exact ⟨0, 0, fun x hx => False.elim (e ⟨x, hx⟩)⟩

-- Avoid the exceptional label and at most four pairs that could lose an edge.
private lemma route (L : F →+ ZMod 2) (hL : ∃ t, L t = 1)
    (hq : 128 ≤ Fintype.card F) (i j d h : F) (hi : i ≠ 0) (hj : j ≠ 0)
    (hd : d ≠ 1) (hij : d = 0 → i ≠ j) :
    ∃ x y, L x = 1 ∧ L y = 1 ∧ eqn i j d x y ∧
      i+x ≠ h ∧ y+j ≠ h ∧ x+y ≠ h := by
  obtain ⟨g, z, hg, hcard, he⟩ := many L hL hq i j d hi hj hd hij
  obtain ⟨u, v, huv⟩ := roots i j d h hij
  obtain ⟨w, hw⟩ := (Finite.injective_iff_surjective.mp hg) (h+j)
  obtain ⟨x, hx, hn⟩ : ∃ x ∈ good L g, x ∉ ({z, h+i, w, u, v} : Finset F) := by
    by_contra! no
    have := card_le_card (show good L g ⊆ ({z, h+i, w, u, v} : Finset F) from no)
    have := card_insert_le z {h+i, w, u, v}
    have := card_insert_le (h+i) {w, u, v}
    have := card_insert_le w {u, v}
    have := card_insert_le u {v}
    rw [card_singleton] at this
    omega
  simp only [mem_insert, mem_singleton, not_or] at hn
  obtain ⟨hz, hi', hw', hu, hv⟩ := hn
  obtain ⟨hl, hr⟩ := (mem_filter.mp hx).2
  refine ⟨x, g x, hl, hr, he x hz, ?_, ?_, ?_⟩
  · rw [add_comm, ne_eq, sw]; exact hi'
  · rw [ne_eq, sw, ← hw]; exact fun he => hw' (hg he)
  · intro hn
    rw [add_comm, sw, add_comm h] at hn
    have := he x hz
    rw [hn] at this
    exact (huv x this).elim hu hv

-- Determinant geometry and the graph with selected edges deleted.
private def det (P Q : F × F) := P.1*Q.2 + Q.1*P.2

omit [Fintype F] [CharP F 2] in
private lemma sym (P Q : F × F) : det P Q = det Q P := add_comm _ _

omit [Fintype F] in
private lemma diag (P : F × F) : det P P = 0 := twice _

omit [Fintype F] in
private lemma dbl (P Q : F × F) : P + (P + Q) = Q := by
  ext <;> simp only [Prod.fst_add, Prod.snd_add, ← add_assoc, twice, zero_add]

omit [Fintype F] in
private lemma shift (P Q : F × F) : det P (P+Q) = det P Q := by
  calc
    _ = det P P + det P Q := by simp only [det, Prod.fst_add, Prod.snd_add]; ring
    _ = _ := by rw [diag, zero_add]

omit [Fintype F] in
private lemma unique {P Q X Y : F × F} (hne : P ≠ Q)
    (a : det P X = 1) (b : det Q X = 1)
    (c : det P Y = 1) (d : det Q Y = 1) : X = Y := by
  have aux (P Q X : F × F) (a : det P X = 1) (b : det Q X = 1) :
      det P Q * X.1 = P.1 + Q.1 ∧ det P Q * X.2 = P.2 + Q.2 := by
    constructor
    · have h : det P Q * X.1 + (P.1*Q.1*X.2 + P.1*Q.1*X.2) =
            P.1 * det Q X + Q.1 * det P X := by unfold det; ring
      rw [a, b, twice, add_zero, mul_one, mul_one] at h
      exact h
    · have h : det P Q * X.2 + (P.2*Q.2*X.1 + P.2*Q.2*X.1) =
            P.2 * det Q X + Q.2 * det P X := by unfold det; ring
      rw [a, b, twice, add_zero, mul_one, mul_one] at h
      exact h
  obtain ⟨x, y⟩ := aux P Q X a b
  obtain ⟨x', y'⟩ := aux P Q Y c d
  have hn : det P Q ≠ 0 := by
    intro h
    rw [h, zero_mul] at x y
    exact hne (Prod.ext (zadd.mp x.symm) (zadd.mp y.symm))
  exact Prod.ext (mul_left_cancel₀ hn (x.trans x'.symm))
    (mul_left_cancel₀ hn (y.trans y'.symm))

private def liftPt (P : F × F) (x : F) : F × F := (x, (1+P.2*x)/P.1)

omit [Fintype F] in
private lemma onLine {P : F × F} (hn : P.1 ≠ 0) (x : F) : det P (liftPt P x) = 1 := by
  change P.1*((1+P.2*x)/P.1) + x*P.2 = 1
  rw [mul_div_cancel₀ _ hn, add_assoc, mul_comm x, twice, add_zero]

omit [Fintype F] in
private lemma recover {P X : F × F} (hn : P.1 ≠ 0) (a : det P X = 1) :
    liftPt P X.1 = X := by
  refine Prod.ext rfl ?_
  change (1+P.2*X.1)/P.1 = X.2
  rw [div_eq_iff hn, mul_comm X.2, mul_comm P.2]
  exact (sw.mp a).symm

omit [Fintype F] [CharP F 2] in
private lemma middle {P Q : F × F} (hn : P.1 ≠ 0) (hm : Q.1 ≠ 0)
    {x y : F} (e : eqn P.1 Q.1 (det P Q) x y) :
    det (liftPt P x) (liftPt Q y) = 1 := by
  apply mul_left_cancel₀ (mul_ne_zero hn hm)
  rw [mul_one]
  calc
    _ = P.1*x+Q.1*y+det P Q*x*y := by
      simp only [det, liftPt]
      field_simp
      ring
    _ = _ := e

private def verts (L : F →+ ZMod 2) (E : Finset (F × F)) :=
  ((fiber L 1) ×ˢ univ) ∪ E

omit [CharP F 2] in
private lemma memV {L : F →+ ZMod 2} {E : Finset (F × F)} {P : F × F} :
    P ∈ verts L E ↔ L P.1 = 1 ∨ P ∈ E := by simp [verts]

private structure Setup (L : F →+ ZMod 2) (E : Finset (F × F)) (h : F) : Prop where
  hn : h ≠ 0
  hz : L h = 0
  fst : ∀ P ∈ E, P.1 = h
  indep : ∀ P ∈ E, ∀ Q ∈ E, det P Q ≠ 1

variable {L : F →+ ZMod 2} {E : Finset (F × F)} {h : F}

omit [CharP F 2] in
private lemma Setup.nz (H : Setup L E h) (P : ↥(verts L E)) : P.val.1 ≠ 0 := by
  rcases memV.mp P.property with hp | hp
  · intro hn; rw [hn, map_zero] at hp; exact zero_ne_one hp
  · rw [H.fst _ hp]; exact H.hn

omit [Fintype F] [CharP F 2] in
private lemma Setup.notE (H : Setup L E h) {P : F × F} (hp : L P.1 = 1) : P ∉ E := by
  intro he
  rw [H.fst _ he, H.hz] at hp
  exact zero_ne_one hp

private def G (L : F →+ ZMod 2) (E : Finset (F × F)) : SimpleGraph ↥(verts L E) where
  Adj P Q := det P.val Q.val = 1 ∧ P.val + Q.val ∉ E
  symm := by
    constructor
    intro P Q e
    exact ⟨(sym _ _).trans e.1, by rw [add_comm]; exact e.2⟩
  loopless := by
    constructor
    intro P e
    exact zero_ne_one ((diag _).symm.trans e.1)

-- The switch at P interchanges each new neighbor with the old neighbor it costs.
private def switch (E : Finset (F × F)) (P X : F × F) : F × F :=
  if X ∈ E ∨ P+X ∈ E then P+X else X

omit [Fintype F] in
private lemma invol (P X : F × F) : switch E P (switch E P X) = X := by
  by_cases a : X ∈ E ∨ P+X ∈ E
  · simp only [switch, ite_eq_left a, dbl, ite_eq_left a.symm]
  · simp only [switch, ite_eq_right a]

omit [Fintype F] in
private lemma preserve (P X : F × F) : det P (switch E P X) = det P X := by
  unfold switch
  split
  · exact shift _ _
  · rfl

private lemma forward (H : Setup L E h) {P X : F × F} (hx : L X.1 = 1) :
    switch E P X ∈ verts L E ∧ P + switch E P X ∉ E := by
  have no := H.notE hx
  by_cases he : P+X ∈ E
  · rw [switch, ite_eq_left (Or.inr he), dbl]
    exact ⟨memV.mpr (Or.inr he), no⟩
  · rw [switch, ite_eq_right (not_or.mpr ⟨no, he⟩)]
    exact ⟨memV.mpr (Or.inl hx), he⟩

private lemma backward (H : Setup L E h) {P X : ↥(verts L E)} (a : (G L E).Adj P X) :
    L (switch E P.val X.val).1 = 1 := by
  have no : P.val + X.val ∉ E := a.2
  by_cases he : X.val ∈ E
  · have hp : L P.val.1 = 1 := (memV.mp P.property).resolve_right
      (fun hv => H.indep _ hv _ he a.1)
    rw [switch, ite_eq_left (Or.inl he), Prod.fst_add, map_add, hp, H.fst _ he, H.hz, add_zero]
  · rw [switch, ite_eq_right (not_or.mpr ⟨he, no⟩)]
    exact (memV.mp X.property).resolve_right he

section Graph

variable {V : Type} [Fintype V] (A : SimpleGraph V)

/-- Every vertex has exactly r neighbors. -/
def Regular (r : ℕ) : Prop :=
  ∀ P : V, (univ.filter fun X => A.Adj P X).card = r

/-- No triangles, and any two distinct vertices have at most one common neighbor. -/
def GirthAtLeastFive : Prop :=
  ∀ P Q : V, P ≠ Q → ∀ X, A.Adj P X → A.Adj Q X →
    ¬ A.Adj P Q ∧ ∀ Y, A.Adj P Y → A.Adj Q Y → X = Y

/-- Diameter is three (for a connected graph). -/
def DiamThree : Prop :=
  (∀ P Q : V, A.dist P Q ≤ 3) ∧ ∃ P Q : V, A.dist P Q = 3

/-- Twice the Wiener index: ordered instead of unordered pairs. -/
def W2 : ℕ := ∑ P : V, ∑ Q : V, A.dist P Q

end Graph

private lemma regular (H : Setup L E h) :
    Regular (G L E) (fiber L 1).card := by
  intro P
  let row := fun x => switch E P.val (liftPt P.val x)
  have fwd (x) (hx : x ∈ fiber L 1) : row x ∈ verts L E ∧ P.val + row x ∉ E :=
    forward H (P := P.val) (X := liftPt P.val x) (mf.mp hx)
  symm
  apply card_bij (fun x hx => (⟨row x, (fwd x hx).1⟩ : ↥(verts L E)))
  · intro x hx
    apply mem_filter.mpr
    exact ⟨mem_univ _, (preserve _ _).trans (onLine (H.nz P) x), (fwd x hx).2⟩
  · intro x _ y _ he
    have e : row x = row y := congrArg Subtype.val he
    unfold row at e
    have e' := congrArg (switch E P.val) e
    rw [invol, invol] at e'
    exact congrArg Prod.fst e'
  · intro X hx
    have a : (G L E).Adj P X := (mem_filter.mp hx).2
    refine ⟨(switch E P.val X.val).1, mf.mpr (backward H a), Subtype.ext ?_⟩
    change switch E P.val (liftPt P.val (switch E P.val X.val).1) = X.val
    rw [recover (H.nz P) ((preserve _ _).trans a.1), invol]

private lemma girth (L : F →+ ZMod 2) (E : Finset (F × F)) : GirthAtLeastFive (G L E) := by
  intro P Q ne X a b
  have hn : P.val ≠ Q.val := fun e => ne (Subtype.ext e)
  refine ⟨?_, fun Y c d => Subtype.ext (unique hn a.1 b.1 c.1 d.1)⟩
  intro e
  have ex : X.val = P.val + Q.val := unique hn a.1 b.1
    ((shift _ _).trans e.1) (by rw [add_comm, shift, sym]; exact e.1)
  have notExtra (A B C : ↥(verts L E)) (ab : (G L E).Adj A B)
      (ec : C.val = A.val + B.val) : L C.val.1 = 1 :=
    (memV.mp C.property).resolve_right (by rw [ec]; exact ab.2)
  have hp := notExtra Q X P b (by rw [ex, add_comm P.val, dbl])
  have hq := notExtra P X Q a (by rw [ex, dbl])
  have hx := notExtra P Q X e ex
  rw [ex, Prod.fst_add, map_add, hp, hq, twice] at hx
  exact zero_ne_one hx

-- A deleted edge is replaced by a two-step walk. For nonedges in the
-- determinant graph, use a route through two core vertices.
private lemma short (H : Setup L E h) (hL : ∃ t, L t = 1)
    (hq : 128 ≤ Fintype.card F) (P Q : ↥(verts L E)) :
    ∃ p : (G L E).Walk P Q, p.length ≤ 3 := by
  by_cases hn : P = Q
  · subst Q; exact ⟨.nil, by simp⟩
  by_cases hd : det P.val Q.val = 1
  · by_cases he : P.val + Q.val ∈ E
    · let Z : ↥(verts L E) := ⟨_, memV.mpr (Or.inr he)⟩
      have hp : (G L E).Adj P Z := by
        refine ⟨(shift _ _).trans hd, ?_⟩
        change P.val + (P.val + Q.val) ∉ E
        rw [dbl]
        intro hq'
        exact H.indep _ hq' _ he (by rw [add_comm P.val, shift, sym]; exact hd)
      have hq' : (G L E).Adj Z Q := by
        change det (P.val+Q.val) Q.val = 1 ∧ P.val+Q.val+Q.val ∉ E
        constructor
        · rw [sym, add_comm P.val, shift, sym]; exact hd
        rw [add_comm _ Q.val, add_comm P.val, dbl]
        intro hp'
        exact H.indep _ hp' _ he ((shift _ _).trans hd)
      exact ⟨.cons hp (.cons hq' .nil), by simp⟩
    have e : (G L E).Adj P Q := ⟨hd, he⟩
    exact ⟨.cons e .nil, by simp⟩
  have hij : det P.val Q.val = 0 → P.val.1 ≠ Q.val.1 := by
    intro hz eq
    unfold det at hz
    rw [← eq, zadd] at hz
    exact hn (Subtype.ext (Prod.ext eq (mul_left_cancel₀ (H.nz P) hz.symm)))
  obtain ⟨x, y, hx, hy, eq, a, b, c⟩ :=
    route L hL hq _ _ _ h (H.nz P) (H.nz Q) hd hij
  let R : ↥(verts L E) := ⟨liftPt P.val x, memV.mpr (Or.inl hx)⟩
  let S : ↥(verts L E) := ⟨liftPt Q.val y, memV.mpr (Or.inl hy)⟩
  have e₁ : (G L E).Adj P R := ⟨onLine (H.nz P) x, fun e => a (H.fst _ e)⟩
  have e₂ : (G L E).Adj R S := ⟨middle (H.nz P) (H.nz Q) eq, fun e => c (H.fst _ e)⟩
  have e₃ : (G L E).Adj S Q :=
    ⟨(sym _ _).trans (onLine (H.nz Q) y), fun e => b (H.fst _ e)⟩
  exact ⟨.cons e₁ (.cons e₂ (.cons e₃ .nil)), by simp⟩

section Moore

variable {V : Type} [Fintype V] {A : SimpleGraph V} {r : ℕ}

private def cnt (A : SimpleGraph V) (P Q : V) :=
  (univ.filter fun X => A.Adj P X ∧ A.Adj Q X).card

-- For P ≠ Q, dist + twice the adjacency indicator + common neighbor count
-- is at least three. Track the excess, correcting the diagonal to zero.
private def slack (A : SimpleGraph V) (P Q : V) : ℕ :=
  A.dist P Q + (if A.Adj P Q then 2 else 0) + cnt A P Q +
    (if P = Q then 3 else 0) - (3 + if P = Q then cnt A P P else 0)

private lemma twoStep {P Q : V} (hr : A.Reachable P Q) (hd : A.dist P Q = 2) :
    0 < cnt A P Q := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  rw [hd] at hp
  cases p with
  | nil => simp at hp
  | @cons _ X _ a p =>
    cases p with
    | nil => simp at hp
    | cons b p =>
      cases p with
      | nil =>
        exact card_pos.mpr ⟨X, mem_filter.mpr ⟨mem_univ _, a, b.symm⟩⟩
      | cons => simp at hp

private lemma identity (conn : A.Connected) (reg : Regular A r) (P Q : V) :
    A.dist P Q + (if A.Adj P Q then 2 else 0) + cnt A P Q + (if P = Q then 3 else 0) =
      slack A P Q + (3 + if P = Q then r else 0) := by
  have self : cnt A P P = r := by simpa [cnt] using reg P
  unfold slack
  rw [self]
  symm
  apply Nat.sub_add_cancel
  by_cases e : P = Q
  · subst Q; rw [self]; simp; omega
  rw [ite_eq_right e]
  have dp := (conn P Q).pos_dist_of_ne e
  have da := SimpleGraph.dist_eq_one_iff_adj (G := A) (u := P) (v := Q)
  by_cases a : A.Adj P Q
  · rw [ite_eq_left a]; omega
  have dn := mt da.mp a
  by_cases d : A.dist P Q = 2
  · have := twoStep (conn P Q) d
    omega
  omega

private lemma sumCnt (reg : Regular A r) (P : V) : ∑ Q, cnt A P Q = r^2 := by
  calc
    _ = ∑ Q : V, ∑ X : V, if A.Adj P X ∧ A.Adj Q X then 1 else (0 : ℕ) := by
      simp only [cnt, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    _ = ∑ X : V, if A.Adj P X then r else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro X _
      by_cases a : A.Adj P X
      · have e (Q : V) : A.Adj Q X ↔ A.Adj X Q := ⟨fun h => h.symm, fun h => h.symm⟩
        simp only [a, ite_true, true_and, e, ← sum_filter, sum_const, smul_eq_mul, mul_one, reg X]
      · simp [a]
    _ = _ := by rw [← sum_filter, sum_const, reg P, smul_eq_mul, sq]

private lemma formula (conn : A.Connected) (reg : Regular A r) :
    W2 A + Fintype.card V * (3 + r + r^2) =
      (∑ P : V, ∑ Q : V, slack A P Q) + Fintype.card V * (3 * Fintype.card V) := by
  have row (P : V) :
      (∑ Q : V, A.dist P Q) + (3 + r + r^2) =
        (∑ Q : V, slack A P Q) + 3 * Fintype.card V := by
    have e := sum_congr (show (univ : Finset V) = univ from rfl) (fun Q _ => identity conn reg P Q)
    have a : (∑ Q : V, if A.Adj P Q then 2 else (0 : ℕ)) = r*2 := by
      rw [← sum_filter, sum_const, reg P, smul_eq_mul]
    simp only [sum_add_distrib, a, sumCnt reg, sum_ite_eq, mem_univ, ite_true,
      sum_const, card_univ, smul_eq_mul] at e
    omega
  have e := sum_congr (show (univ : Finset V) = univ from rfl) (fun P _ => row P)
  simpa only [W2, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_add] using e

private lemma tight (girth5 : GirthAtLeastFive A) (small : ∀ P Q, A.dist P Q ≤ 3) (P Q : V) :
    slack A P Q = 0 := by
  unfold slack
  apply Nat.sub_eq_zero_of_le
  by_cases e : P = Q
  · subst Q
    simp [add_comm]
  rw [ite_eq_right e]
  by_cases h : 0 < cnt A P Q
  · obtain ⟨X, hx⟩ := card_pos.mp h
    obtain ⟨a, b⟩ := (mem_filter.mp hx).2
    obtain ⟨no, uniq⟩ := girth5 P Q e X a b
    have le : cnt A P Q ≤ 1 := by
      apply card_le_one.mpr
      intro Y hy Z hz
      exact (uniq Y (mem_filter.mp hy).2.1 (mem_filter.mp hy).2.2).symm.trans
        (uniq Z (mem_filter.mp hz).2.1 (mem_filter.mp hz).2.2)
    have d : A.dist P Q ≤ 2 :=
      SimpleGraph.dist_le (SimpleGraph.Walk.cons a (.cons b.symm .nil))
    rw [ite_eq_right no]; omega
  by_cases a : A.Adj P Q
  · have d := SimpleGraph.dist_eq_one_iff_adj.mpr a
    rw [ite_eq_left a]; omega
  have := small P Q
  rw [ite_eq_right a]; omega

/-- Prizmic's Moore bound at radius two, with the equality criterion. -/
theorem moore (conn : A.Connected) (reg : Regular A r)
    (large : 1 + r^2 < Fintype.card V) :
    (∃ P Q, 3 ≤ A.dist P Q) ∧
    Fintype.card V * (3 * Fintype.card V) ≤ W2 A + Fintype.card V * (3 + r + r^2) ∧
    (W2 A + Fintype.card V * (3 + r + r^2) = Fintype.card V * (3 * Fintype.card V) ↔
      DiamThree A ∧ GirthAtLeastFive A) := by
  have far : ∃ P Q, 3 ≤ A.dist P Q := by
    by_contra! h
    obtain ⟨P⟩ := conn.nonempty
    -- Count walks of length at most two, compensating for all returns at P.
    have near (Q : V) : 1 + (if P = Q then r else 0) ≤
        cnt A P Q + (if A.Adj P Q then 1 else 0) + (if P = Q then 1 else 0) := by
      by_cases e : P = Q
      · subst Q
        have self : cnt A P P = r := by simpa [cnt] using reg P
        simp [self, add_comm]
      rw [ite_eq_right e]
      by_cases a : A.Adj P Q
      · rw [ite_eq_left a]; omega
      have d := (conn P Q).pos_dist_of_ne e
      have ne : A.dist P Q ≠ 1 := mt SimpleGraph.dist_eq_one_iff_adj.mp a
      have le := h P Q
      have := twoStep (conn P Q) (by omega)
      omega
    have e := sum_le_sum (s := univ) (fun Q _ => near Q)
    have a : (∑ Q : V, if A.Adj P Q then 1 else (0 : ℕ)) = r := by
      rw [← sum_filter, sum_const, reg P, smul_eq_mul, mul_one]
    simp only [sum_add_distrib, a, sumCnt reg, sum_ite_eq, mem_univ, ite_true,
      sum_const, card_univ, smul_eq_mul, mul_one] at e
    omega
  have eq := formula conn reg
  refine ⟨far, by omega, ?_, ?_⟩
  · intro he
    have z : (∑ P : V, ∑ Q : V, slack A P Q) = 0 := by omega
    have off (P Q : V) (ne : P ≠ Q) :
        A.dist P Q + (if A.Adj P Q then 2 else 0) + cnt A P Q = 3 := by
      have zz := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z
      have zs := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (zz P (mem_univ _))
      simpa only [zs Q (mem_univ _), ite_eq_right ne, add_zero, zero_add]
        using identity conn reg P Q
    have sm (P Q : V) : A.dist P Q ≤ 3 := by
      by_cases e : P = Q
      · simp [e]
      have := off P Q e
      omega
    obtain ⟨P, Q, h⟩ := far
    refine ⟨⟨sm, P, Q, le_antisymm (sm P Q) h⟩, ?_⟩
    intro P Q ne X a b
    have e := off P Q ne
    have d := (conn P Q).pos_dist_of_ne ne
    have cp : 0 < cnt A P Q := card_pos.mpr ⟨X, mem_filter.mpr ⟨mem_univ _, a, b⟩⟩
    have no : ¬ A.Adj P Q := by
      intro adj
      rw [ite_eq_left adj] at e
      omega
    have dn : A.dist P Q ≠ 1 := mt SimpleGraph.dist_eq_one_iff_adj.mp no
    have one : cnt A P Q ≤ 1 := by omega
    refine ⟨no, ?_⟩
    intro Y c f
    exact card_le_one.mp one X (mem_filter.mpr ⟨mem_univ _, a, b⟩)
      Y (mem_filter.mpr ⟨mem_univ _, c, f⟩)
  · rintro ⟨diam, gh⟩
    simpa only [tight gh diam.1, sum_const_zero, zero_add] using eq

end Moore

omit [Fintype F] [CharP F 2] in
private lemma forms [Algebra (ZMod 2) F] :
    ∃ L : F →+ ZMod 2, ∃ t, L t = 1 := by
  let b := Module.Free.chooseBasis (ZMod 2) F
  have hn : b.repr 1 ≠ 0 := by
    rw [← map_zero b.repr]
    exact fun h => one_ne_zero (b.repr.injective h)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hn
  exact ⟨(b.coord i).toAddMonoidHom, 1, (bit (b.repr 1 i)).resolve_left hi⟩

omit [CharP F 2] in
private lemma extras (L : F →+ ZMod 2) (hL : ∃ t, L t = 1)
    (hq : 128 ≤ Fintype.card F) (m : ℕ) (hm : 2*m ≤ Fintype.card F) :
    ∃ E h, Setup L E h ∧ E.card = m := by
  have hf := half L hL 0
  obtain ⟨h, hz, hn⟩ : ∃ h ∈ fiber L 0, h ≠ 0 := by
    by_contra! no
    have := card_le_card (show fiber L 0 ⊆ {0} from fun x h => mem_singleton.mpr (no x h))
    rw [card_singleton] at this
    omega
  obtain ⟨U, hU, hc⟩ := exists_subset_card_eq (s := fiber L 0) (n := m) (by omega)
  obtain ⟨u, hu⟩ := hL
  have un : u ≠ 0 := by
    intro e
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  let f := fun t => (h, (u⁻¹*t)/h)
  have fi : Function.Injective f := by
    intro x y he
    have he' : (u⁻¹*x)/h = (u⁻¹*y)/h := congrArg Prod.snd he
    exact mul_left_cancel₀ (inv_ne_zero un) ((divInj hn) he')
  refine ⟨U.image f, h, ⟨hn, mf.mp hz, ?_, ?_⟩, (card_image_of_injective U fi).trans hc⟩
  · intro P hp; obtain ⟨x, _, rfl⟩ := mem_image.mp hp; rfl
  · intro P hp Q hq'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hq'
    change h*((u⁻¹*y)/h)+h*((u⁻¹*x)/h) ≠ 1
    rw [mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn, ← mul_add]
    intro he
    have hz' : y+x = u := by
      apply mul_left_cancel₀ (inv_ne_zero un)
      rw [he, inv_mul_cancel₀ un]
    have := congrArg L hz'
    rw [map_add, mf.mp (hU hx), mf.mp (hU hy), zero_add, hu] at this
    exact zero_ne_one this

/-- All conclusions at a fixed degree and order. -/
def BlockPoint (r n : ℕ) : Prop :=
  (∃ (V : Type) (_ft : Fintype V) (A : SimpleGraph V),
    Fintype.card V = n ∧ A.Connected ∧ Regular A r ∧ GirthAtLeastFive A ∧ DiamThree A ∧
    W2 A + n * (3 + r + r^2) = n * (3*n)) ∧
  ∀ (V : Type) [Fintype V] (A : SimpleGraph V), Fintype.card V = n →
    A.Connected → Regular A r →
    (∃ P Q, 3 ≤ A.dist P Q) ∧ n * (3*n) ≤ W2 A + n * (3 + r + r^2) ∧
    (W2 A + n * (3 + r + r^2) = n * (3*n) ↔ DiamThree A ∧ GirthAtLeastFive A)

private lemma construction [Algebra (ZMod 2) F] (hq : 128 ≤ Fintype.card F)
    {r n : ℕ} (hr : 2*r = Fintype.card F)
    (lo : r * Fintype.card F ≤ n) (hi : n ≤ r * Fintype.card F + r) :
    BlockPoint r n := by
  obtain ⟨L, hL⟩ := forms (F := F)
  obtain ⟨E, h, H, hc⟩ := extras L hL hq (n-r*Fintype.card F) (by omega)
  have hr' : (fiber L 1).card = r := by have := half L hL 1; omega
  have size : Fintype.card ↥(verts L E) = n := by
    have ds : Disjoint (fiber L 1 ×ˢ univ) E := by
      rw [disjoint_left]
      exact fun _ hp => H.notE (mf.mp (mem_product.mp hp).1)
    rw [Fintype.card_coe, verts, card_union_of_disjoint ds, card_product, hr', card_univ, hc]
    omega
  have large : 1 + r^2 < n := by
    rw [← hr] at lo
    have t : 64 ≤ r := by omega
    nlinarith
  constructor
  · have ne : Nonempty ↥(verts L E) := Fintype.card_pos_iff.mp (by omega)
    have conn : (G L E).Connected := by
      rw [SimpleGraph.connected_iff]
      refine ⟨fun P Q => ?_, ne⟩
      obtain ⟨p, _⟩ := short H hL hq P Q
      exact ⟨p⟩
    have sm (P Q) : (G L E).dist P Q ≤ 3 := by
      obtain ⟨p, hh⟩ := short H hL hq P Q
      exact (SimpleGraph.dist_le p).trans hh
    have reg := regular H
    rw [hr'] at reg
    have gh := girth L E
    have eq := formula conn reg
    simp only [tight gh sm, sum_const_zero, zero_add] at eq
    have dd := ((moore conn reg (by omega)).2.2.mp eq).1
    rw [size] at eq
    exact ⟨↥(verts L E), inferInstance, G L E, size, conn, reg, gh, dd, eq⟩
  · intro V ft A hc' c rg
    rw [← hc'] at large ⊢
    exact moore c rg large

/-- For q = 2^k ≥ 128, the whole interval rq through rq+r at degree r=q/2
has diameter-three girth-at-least-five examples with the sharp Wiener value.
All connected r-regular minimizers at these orders have minimum diameter. -/
theorem interval (k r n : ℕ) (hk : 128 ≤ 2^k) (hr : 2*r = 2^k)
    (lo : r * 2^k ≤ n) (hi : n ≤ r * 2^k + r) : BlockPoint r n := by
  have hn : k ≠ 0 := by intro h; subst k; norm_num at hk
  let _ : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  have e : Fintype.card (GaloisField 2 k) = 2^k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 k hn]
  exact construction (F := GaloisField 2 k) (by rw [e]; exact hk) (hr.trans e.symm)
    (by rw [e]; exact lo) (by rw [e]; exact hi)

end
end WienerDiameterGap
