import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Daykin's minimum-degree problem: an influential near-cover

All Walsh sums are unnormalised. We compress the spectrum to a set of
coordinates using the cubic cancellation from three-wise non-covering.
On a set where the outside trace has density at most one half, the compressed
energy is bounded. An independent counting argument bounds the number
of influential coordinates on any such set.
-/

namespace DaykinRWiseUnionDegree
open Finset

variable {ι : Type} [DecidableEq ι]

abbrev Family (ι : Type) := Finset (Finset ι)

def signAt (A : Finset ι) (i : ι) : ℚ := if i ∈ A then -1 else 1

def walsh (S A : Finset ι) : ℚ := ∏ i ∈ S, signAt A i

def coeff (F : Family ι) (S : Finset ι) : ℚ := ∑ A ∈ F, walsh S A

def degree (F : Family ι) (i : ι) : ℕ := #{A ∈ F | i ∈ A}

def Down (F : Family ι) : Prop := ∀ A ∈ F, ∀ B ⊆ A, B ∈ F

lemma walsh_abs (S A : Finset ι) : |walsh S A| = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [walsh]
  | @insert i S h ih =>
    rw [walsh, prod_insert h, abs_mul, show |∏ j ∈ S, signAt A j| = 1 from ih]
    by_cases hi : i ∈ A <;> simp [signAt, hi]

lemma singleton_coeff (F : Family ι) (i : ι) :
    coeff F {i} = (F.card : ℚ) - 2 * degree F i := by
  have he (A : Finset ι) : walsh {i} A = 1 - 2 * (if i ∈ A then (1:ℚ) else 0) := by
    by_cases h : i ∈ A <;> norm_num [walsh, signAt, h]
  simp only [coeff, he, sum_sub_distrib, ← mul_sum, ← sum_filter, degree]
  simp

/-- Pair each member containing i with its deletion. Their signs cancel. -/
lemma coeff_bound {F : Family ι} {S : Finset ι} {i : ι} (hi : i ∈ S)
    (h : ∀ A ∈ F, A.erase i ∈ F) :
    |coeff F S| ≤ coeff F {i} := by
  let L := F.filter fun A => i ∈ A
  let R := L.image fun A => A.erase i
  have hL : L ⊆ F := filter_subset _ _
  have memL : ∀ A ∈ L, i ∈ A := fun _ hA => (mem_filter.mp hA).2
  have hR : R ⊆ F := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    exact h A (hL hA)
  have dis : Disjoint L R := by
    refine disjoint_left.mpr ?_
    intro B hB hr
    obtain ⟨A,_,rfl⟩ := mem_image.mp hr
    exact notMem_erase i A (memL _ hB)
  have inj : Set.InjOn (fun A : Finset ι => A.erase i) ↑L := by
    intro A hA B hB e
    simpa [insert_erase (memL A hA), insert_erase (memL B hB)] using
      congrArg (insert i) (show A.erase i = B.erase i from e)
  have cancel (A : Finset ι) (hA : A ∈ L) :
      walsh S (A.erase i) = -walsh S A := by
    have pe : (∏ j ∈ S.erase i, signAt (A.erase i) j) = ∏ j ∈ S.erase i, signAt A j := by
      refine prod_congr rfl fun j hj => ?_
      simp [signAt, (mem_erase.mp hj).1]
    unfold walsh
    rw [← prod_erase_mul _ _ hi, ← prod_erase_mul S (signAt A) hi, pe]
    simp [signAt, memL A hA]
  have zero : ∑ A ∈ L ∪ R, walsh S A = 0 := by
    unfold R at *
    rw [sum_union dis, sum_image inj, sum_congr rfl cancel,
      sum_neg_distrib, add_neg_cancel]
  have sub : L ∪ R ⊆ F := union_subset hL hR
  have size : (L ∪ R).card = 2 * degree F i := by
    unfold R at *
    rw [card_union_of_disjoint dis, card_image_of_injOn inj, two_mul]
    rfl
  rw [singleton_coeff, coeff, ← sum_sdiff sub, zero, add_zero]
  calc
    _ ≤ ∑ A ∈ F \ (L ∪ R), |walsh S A| := abs_sum_le_sum_abs _ _
    _ = ((F \ (L ∪ R)).card : ℚ) := by simp [walsh_abs]
    _ = _ := by
      rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub), size]
      push_cast
      ring

lemma square_kernel (K A B : Finset ι) :
    ∑ S ∈ K.powerset, walsh S A * walsh S B =
      if A ∩ K = B ∩ K then (2:ℚ)^K.card else 0 := by
  simp only [walsh, ← prod_mul_distrib]
  rw [← prod_one_add]
  split_ifs with h
  · have eq : ∀ i ∈ K, 1 + signAt A i * signAt B i = 2 := by
      intro i hi
      have ha : i ∈ A ↔ i ∈ B := by
        simpa [hi] using (show i ∈ A ∩ K ↔ i ∈ B ∩ K from h ▸ Iff.rfl)
      by_cases hb : i ∈ B <;> norm_num [signAt, ha, hb]
    rw [prod_congr rfl eq, prod_const]
  · by_contra hn
    apply h
    ext i
    by_cases hi : i ∈ K
    · have ne : 1 + signAt A i * signAt B i ≠ 0 :=
        fun e => hn (prod_eq_zero hi e)
      by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
        simp [ha,hb,hi,signAt] at ne ⊢
    · simp [hi]

lemma energy (F : Family ι) (K : Finset ι) :
    ∑ S ∈ K.powerset, coeff F S ^ 2 =
      ∑ A ∈ F, (2:ℚ)^K.card * (F.filter fun B => A ∩ K = B ∩ K).card := by
  simp only [coeff, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]
  simp_rw [square_kernel, ← sum_filter]
  simp [mul_comm, eq_comm]

variable [Fintype ι]

def ThreeUnion (F : Family ι) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ∪ B ∪ C ≠ univ

lemma cube_kernel {A B C : Finset ι} (habc : A ∪ B ∪ C ≠ univ) :
    ∑ S ∈ (univ : Finset ι).powerset,
      walsh S univ * walsh S A * walsh S B * walsh S C = 0 := by
  simp only [walsh, ← prod_mul_distrib]
  rw [← prod_one_add]
  obtain ⟨i,hi⟩ : ∃ i, i ∉ A ∪ B ∪ C := by
    by_contra! h
    exact habc (eq_univ_of_forall h)
  apply prod_eq_zero (mem_univ i)
  simp only [mem_union, not_or] at hi
  norm_num [signAt, hi.1.1, hi.1.2, hi.2]

lemma cubic {F : Family ι} (h : ThreeUnion F) :
    ∑ S ∈ (univ : Finset ι).powerset, walsh S univ * coeff F S ^ 3 = 0 := by
  have e (S : Finset ι) :
      walsh S univ * coeff F S ^ 3 =
        ∑ A ∈ F, ∑ B ∈ F, ∑ C ∈ F,
          walsh S univ * walsh S A * walsh S B * walsh S C := by
    simp only [coeff, ← mul_sum, ← sum_mul]
    ring
  simp_rw [e]
  rw [sum_comm]
  refine sum_eq_zero fun A hA => ?_
  rw [sum_comm]
  refine sum_eq_zero fun B hB => ?_
  rw [sum_comm]
  exact sum_eq_zero fun C hC => cube_kernel (h _ hA _ hB _ hC)

abbrev vol (ι : Type) [Fintype ι] : ℚ := 2 ^ Fintype.card ι

lemma total_energy (F : Family ι) :
    ∑ S ∈ (univ : Finset ι).powerset, coeff F S ^ 2 = vol ι * F.card := by
  rw [energy]
  have e (A : Finset ι) (hA : A ∈ F) :
      (F.filter fun B => A ∩ univ = B ∩ univ) = {A} := by
    ext B
    simp only [inter_univ, mem_filter, mem_singleton]
    exact ⟨fun h => h.2.symm, by rintro rfl; exact ⟨hA,rfl⟩⟩
  calc
    _ = ∑ _A ∈ F, vol ι := by
      refine sum_congr rfl fun A hA => ?_
      rw [e A hA]
      simp [vol]
    _ = _ := by simp [mul_comm]

def outside (F : Family ι) (K : Finset ι) : Family ι :=
  F.image fun A => A \ K

def Small (F : Family ι) (K : Finset ι) : Prop :=
  (2:ℚ) * 2^K.card * (outside F K).card ≤ vol ι

omit [Fintype ι] in
lemma fibre_le (F : Family ι) (K T : Finset ι) :
    (F.filter fun B => T = B ∩ K).card ≤ (outside F K).card := by
  apply card_le_card_of_injOn (fun B => B \ K)
  · intro B hB
    exact mem_image.mpr ⟨B,(mem_filter.mp hB).1,rfl⟩
  · intro A hA B hB e
    calc
      A = A \ K ∪ (A ∩ K) := (sdiff_union_inter _ _).symm
      _ = B \ K ∪ (B ∩ K) := by
        rw [show A \ K = B \ K from e, ← (mem_filter.mp hA).2, (mem_filter.mp hB).2]
      _ = B := sdiff_union_inter _ _

lemma small_energy {F : Family ι} {K : Finset ι} (hs : Small F K) :
    ∑ S ∈ K.powerset, coeff F S ^ 2 ≤ vol ι * F.card / 2 := by
  rw [energy]
  calc
    _ ≤ ∑ _A ∈ F, vol ι / 2 := by
      refine sum_le_sum fun A _ => ?_
      have hc : ((F.filter fun B => A ∩ K = B ∩ K).card : ℚ) ≤ (outside F K).card :=
        by exact_mod_cast fibre_le F K (A ∩ K)
      unfold Small at hs
      linarith only [hs, mul_le_mul_of_nonneg_left hc (show (0:ℚ) ≤ 2^K.card by positivity)]
    _ = _ := by simp; ring

/-- This threshold is affine in the density; it works simultaneously for the
spectral estimate and the counting bound on 43 coordinates. -/
def cutoff (F : Family ι) : ℚ := (69 / 100 * vol ι + 3 * F.card) / 43

def heavy (F : Family ι) : Finset ι :=
  univ.filter fun i => cutoff F ≤ coeff F {i}

omit [Fintype ι] in
lemma weight (A K : Finset ι) :
    (∑ i ∈ K, walsh {i} A) = (K.card : ℚ) - 2 * (A ∩ K).card := by
  have he (i : ι) : walsh {i} A = 1 - 2 * (if i ∈ A then (1:ℚ) else 0) := by
    by_cases h : i ∈ A <;> norm_num [walsh,signAt,h]
  have hK : K.filter (fun i => i ∈ A) = A ∩ K := by ext; simp [and_comm]
  simp only [he, sum_sub_distrib, ← mul_sum, ← sum_filter, hK]
  simp

def excess (k : ℕ) : ℚ := max (40 - 2 * (k:ℚ)) 0

set_option maxHeartbeats 1500000 in
omit [DecidableEq ι] [Fintype ι] in
lemma excess_sum (K : Finset ι) (hK : K.card = 43) :
    ∑ T ∈ K.powerset, excess T.card < (2:ℚ) * 2^K.card * (69 / 100) := by
  rw [sum_powerset_apply_card, hK]
  have ch (j : ℕ) (hj : j ≤ 43) : Nat.choose 43 j =
      Nat.factorial 43 / (Nat.factorial j * Nat.factorial (43-j)) :=
    Nat.choose_eq_factorial_div_factorial hj
  simp only [Finset.sum_range_succ, sum_range_zero, nsmul_eq_mul]
  simp (disch := decide) only [ch]
  norm_num [excess, Nat.factorial]

lemma small_heavy {F : Family ι} {K : Finset ι}
    (hs : Small F K) (hk : K.card = 43) (hin : K ⊆ heavy F) : False := by
  have hv : 0 < vol ι := by unfold vol; positivity
  have he : ∑ A ∈ F, excess (A ∩ K).card < (69:ℚ) / 100 * vol ι := by
    calc
      _ = ∑ T ∈ K.powerset, ∑ A ∈ F, if T = A ∩ K then excess T.card else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun A _ => ?_
        simp [inter_subset_right]
      _ ≤ ∑ T ∈ K.powerset, (outside F K).card * excess T.card := by
        refine sum_le_sum fun T _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast fibre_le F K T) (le_max_right _ _)
      _ < _ := by
        rw [← mul_sum]
        have e := excess_sum K hk
        have h0 : 0 ≤ ∑ T ∈ K.powerset, excess T.card :=
          sum_nonneg fun _ _ => le_max_right _ _
        unfold Small at hs
        apply lt_of_mul_lt_mul_left _ (show (0:ℚ) ≤ 2 * 2^K.card by positivity)
        linarith only [mul_le_mul_of_nonneg_right hs h0, mul_lt_mul_of_pos_left e hv]
  have lower : (69:ℚ) / 100 * vol ι + 3 * F.card ≤ ∑ i ∈ K, coeff F {i} := by
    calc
      _ = ∑ _i ∈ K, cutoff F := by rw [sum_const, nsmul_eq_mul, hk, cutoff]; push_cast; ring
      _ ≤ _ := sum_le_sum fun i hi => (mem_filter.mp (hin hi)).2
  simp only [coeff] at lower
  rw [sum_comm] at lower
  have upper : (∑ A ∈ F, ∑ i ∈ K, walsh {i} A) ≤
      ∑ A ∈ F, (excess (A ∩ K).card + 3) := by
    refine sum_le_sum fun A _ => ?_
    rw [weight, hk]
    unfold excess
    push_cast
    linarith only [le_max_left (40 - 2 * ((A ∩ K).card:ℚ)) 0]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at upper
  linarith only [he, upper, lower]

lemma spectral {F : Family ι} (h3 : ThreeUnion F) (K : Finset ι) (M R : ℚ)
    (hbig : ∀ S : Finset ι, S.Nonempty → |coeff F S| ≤ M)
    (hsmall : ∀ S : Finset ι, ¬ S ⊆ K → |coeff F S| ≤ R) :
    (F.card : ℚ)^3 + M * (F.card : ℚ)^2 ≤
      R * (vol ι * F.card) + (M - R) * ∑ S ∈ K.powerset, coeff F S ^ 2 := by
  let U := (univ : Finset ι).powerset
  have hh (S : Finset ι) (r : ℚ) (hr : |coeff F S| ≤ r) :
      -(walsh S univ * coeff F S ^ 3) ≤ r * coeff F S ^ 2 := by
    have le : -(walsh S univ * coeff F S) ≤ r := by
      exact (neg_le_abs _).trans (by rw [abs_mul, walsh_abs, one_mul]; exact hr)
    linarith only [mul_le_mul_of_nonneg_right le (sq_nonneg (coeff F S))]
  have hl (S : Finset ι) (_ : S ∈ U) :
      -(walsh S univ * coeff F S ^ 3) +
          (if S = ∅ then (F.card : ℚ)^3 + M * (F.card : ℚ)^2 else 0) ≤
        R * coeff F S ^ 2 + (M - R) * (if S ⊆ K then coeff F S ^ 2 else 0) := by
    by_cases h : S = ∅
    · subst S; simp [walsh, coeff]; linarith
    rw [ite_eq_right h, add_zero]
    by_cases hk : S ⊆ K
    · rw [ite_eq_left hk]
      linarith only [hh S M (hbig S (nonempty_iff_ne_empty.mpr h))]
    · rw [ite_eq_right hk, mul_zero, add_zero]
      exact hh S R (hsmall S hk)
  have he := sum_le_sum hl
  have hp : U.filter (fun S => S ⊆ K) = K.powerset := by ext; simp [U]
  rw [sum_add_distrib, sum_neg_distrib, sum_ite_eq', sum_add_distrib, ← mul_sum,
      ← mul_sum, ← sum_filter, hp] at he
  unfold U at he
  rw [cubic h3, total_energy, ite_eq_left (by simp), neg_zero, zero_add] at he
  exact he

lemma algebra {A N : ℚ} (_ha : 0 < A) (hn : 0 < N) :
    ((69/100 * N + 3*A)/43) * N < 4*A^2 - 5/4*N*A + 1/8*N^2 := by
  have h : 0 < (A - 227/1376 * N)^2 + (N/1000)^2 := by positivity
  linarith only [h, sq_nonneg N]

/-- At the Daykin threshold, the heavy core itself has large outside trace. -/
lemma large_at {F : Family ι} (h3 : ThreeUnion F) (hd : Down F)
    (ha : 0 < (F.card : ℚ))
    (hdeg : ∀ i, vol ι < 16 * (degree F i : ℚ))
    {R : ℚ} (limit : R * vol ι <
      4 * (F.card : ℚ)^2 - 5/4 * vol ι * F.card + 1/8 * vol ι ^ 2) :
    ¬ Small F (univ.filter fun i => R ≤ coeff F {i}) := by
  intro hs
  let M := (F.card : ℚ) - vol ι / 8
  have hn : 0 < vol ι := by unfold vol; positivity
  have hbig (S : Finset ι) (hS : S.Nonempty) : |coeff F S| ≤ M := by
    obtain ⟨i,hi⟩ := hS
    apply (coeff_bound hi (fun A hA => hd A hA _ (erase_subset _ _))).trans
    rw [singleton_coeff]
    unfold M
    linarith only [hdeg i]
  have hsmall (S : Finset ι) (hS : ¬ S ⊆ (univ.filter fun i => R ≤ coeff F {i})) : |coeff F S| ≤ R := by
    obtain ⟨i,hi,ho⟩ := not_subset.mp hS
    apply (coeff_bound hi (fun A hA => hd A hA _ (erase_subset _ _))).trans
    have : ¬ R ≤ coeff F {i} := fun h => ho (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact le_of_not_ge this
  have fw := spectral h3 univ M M hbig (by intro S h; exact (h (subset_univ _)).elim)
  rw [sub_self, zero_mul, add_zero] at fw
  have cmp : 0 ≤ M - R := by
    apply nonneg_of_mul_nonneg_right _ hn
    apply nonneg_of_mul_nonneg_right _ ha
    unfold M at *
    linarith only [fw, mul_lt_mul_of_pos_right limit ha]
  have he := spectral h3 _ _ _ hbig hsmall
  have hb := mul_le_mul_of_nonneg_left (small_energy hs) cmp
  unfold M at he hb
  linarith only [he, hb, mul_lt_mul_of_pos_right limit ha]

lemma heavy_large {F : Family ι} (h3 : ThreeUnion F) (hd : Down F)
    (ha : 0 < (F.card : ℚ))
    (hdeg : ∀ i, vol ι < 16 * (degree F i : ℚ)) :
    ¬ Small F (heavy F) := by
  exact large_at h3 hd ha hdeg (R := cutoff F) (algebra ha (by unfold vol; positivity))

/-- Localisation: a counterexample has a large outside trace after deleting
at most 43 coordinates, each with a large singleton Walsh coefficient. -/
theorem localise {F : Family ι} (h3 : ThreeUnion F) (hd : Down F)
    (ha : 0 < (F.card : ℚ))
    (hdeg : ∀ i, vol ι < 16 * (degree F i : ℚ)) :
    ∃ K : Finset ι, K.card ≤ 43 ∧ K ⊆ heavy F ∧ ¬ Small F K := by
  by_cases h : 43 ≤ (heavy F).card
  · have pos : 0 < ((heavy F).powersetCard 43).card := by
      rw [card_powersetCard]
      exact Nat.choose_pos h
    obtain ⟨K,hK⟩ := card_pos.mp pos
    obtain ⟨hin,hk⟩ := mem_powersetCard.mp hK
    exact ⟨K, hk.le, hin, fun hs => small_heavy hs hk hin⟩
  · exact ⟨heavy F, le_of_not_ge h, Subset.rfl, heavy_large h3 hd ha hdeg⟩

/-! ### A sharper obstruction from one further deletion

We work with sections on K, keeping the fixed coordinates in their
representatives but taking the Walsh transform only on the remaining
coordinates Y. -/

def fibre (F : Family ι) (K T : Finset ι) : Family ι :=
  F.filter fun A => T = A ∩ K

def room (K : Finset ι) : ℚ := 2 ^ (univ \ K).card

lemma room_vol (K : Finset ι) : (2:ℚ) ^ K.card * room K = vol ι := by
  unfold room vol
  rw [← pow_add, card_sdiff_of_subset (subset_univ _), card_univ,
    Nat.add_sub_of_le (card_le_univ _)]

lemma small_fibre {F : Family ι} {K : Finset ι} (hs : Small F K) (T : Finset ι) :
    2 * ((fibre F K T).card : ℚ) ≤ room K := by
  have hc : ((fibre F K T).card : ℚ) ≤ (outside F K).card := by
    exact_mod_cast fibre_le F K T
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 2 ^ K.card by positivity)
  rw [room_vol]
  unfold Small at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hc (show (0:ℚ) ≤ 2 ^ K.card by positivity)]

lemma fibre_energy (F : Family ι) (K T : Finset ι) :
    ∑ S ∈ (univ \ K).powerset, coeff (fibre F K T) S ^ 2 =
      room K * (fibre F K T).card := by
  rw [energy]
  let L := fibre F K T
  let Y : Finset ι := univ \ K
  have e (A : Finset ι) (hA : A ∈ L) :
      (L.filter fun B => A ∩ Y = B ∩ Y) = {A} := by
    ext B
    simp only [mem_filter, mem_singleton]
    refine ⟨fun ⟨hB,h⟩ => ?_, by rintro rfl; exact ⟨hA,rfl⟩⟩
    have eK := (mem_filter.mp hB).2.symm.trans (mem_filter.mp hA).2
    ext i
    by_cases hi : i ∈ K
    · simpa [hi] using (show i ∈ B ∩ K ↔ i ∈ A ∩ K from eK ▸ Iff.rfl)
    · simpa [Y,hi] using (show i ∈ B ∩ Y ↔ i ∈ A ∩ Y from h ▸ Iff.rfl)
  calc
    _ = ∑ _A ∈ L, room K := by
      refine sum_congr rfl fun A hA => ?_
      change _ * (↑(L.filter fun B => A ∩ Y = B ∩ Y).card : ℚ) = _
      rw [e A hA]
      simp [room]
    _ = _ := by simp [L,mul_comm]

lemma fibre_bound {F : Family ι} (hd : Down F) (K T : Finset ι)
    (hs : ∀ i, Small F (insert i K)) {S : Finset ι} (hS : S ⊆ univ \ K)
    (h : S.Nonempty) :
    |coeff (fibre F K T) S| ≤ room K / 2 - (fibre F K T).card := by
  obtain ⟨i,hi⟩ := h
  have hout : i ∉ K := (mem_sdiff.mp (hS hi)).2
  let L := fibre F K T
  have he (A : Finset ι) (hA : A ∈ L) : A.erase i ∈ L := by
    refine mem_filter.mpr ⟨hd A (mem_filter.mp hA).1 _ (erase_subset _ _), ?_⟩
    rw [(mem_filter.mp hA).2]
    ext x
    by_cases hxi : x = i
    · subst x; simp [hout]
    · simp [hxi]
  apply (coeff_bound hi he).trans
  rw [singleton_coeff]
  have sub : (L.filter fun A => i ∉ A) ⊆ fibre F (insert i K) T := by
    intro A hA
    obtain ⟨ha,hnot⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨(mem_filter.mp ha).1, ?_⟩
    rw [(mem_filter.mp ha).2]
    ext x
    by_cases hxi : x = i
    · subst x; simp [hnot]
    · simp [hxi]
  have size : (L.card : ℚ) = degree L i + (↑(L.filter fun A => i ∉ A).card : ℚ) := by
    unfold degree
    exact_mod_cast (card_filter_add_card_filter_not (s := L) (fun A => i ∈ A)).symm
  have scale : 2 * room (insert i K) = room K := by
    apply mul_left_cancel₀ (show (2:ℚ)^K.card ≠ 0 by positivity)
    rw [← mul_assoc, ← pow_succ, ← card_insert_of_notMem hout, room_vol, room_vol]
  have hn : (↑(L.filter fun A => i ∉ A).card : ℚ) ≤ (fibre F (insert i K) T).card :=
    by exact_mod_cast card_le_card sub
  change (L.card : ℚ) - 2 * degree L i ≤ room K / 2 - L.card
  linarith only [hn, size, scale, small_fibre (hs i) T]

lemma cross_cubic {F : Family ι} (h3 : ThreeUnion F)
    {K T U W : Finset ι} (hc : K ⊆ T ∪ U ∪ W) :
    ∑ S ∈ (univ \ K).powerset, walsh S univ * coeff (fibre F K T) S *
      coeff (fibre F K U) S * coeff (fibre F K W) S = 0 := by
  simp only [coeff, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun A hA => ?_
  rw [sum_comm]
  refine sum_eq_zero fun B hB => ?_
  rw [sum_comm]
  refine sum_eq_zero fun C hC => ?_
  obtain ⟨ha, rfl⟩ := mem_filter.mp hA
  obtain ⟨hb, rfl⟩ := mem_filter.mp hB
  obtain ⟨hc', rfl⟩ := mem_filter.mp hC
  obtain ⟨i,hi⟩ : ∃ i, i ∉ A ∪ B ∪ C := by
    by_contra! h
    exact h3 A ha B hb C hc' (eq_univ_of_forall h)
  have out : i ∉ K := by
    intro h
    have hh := hc h
    simp only [mem_union,mem_inter] at hh hi
    tauto
  simp only [walsh, ← prod_mul_distrib]
  rw [← prod_one_add]
  apply prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i,out⟩)
  simp only [mem_union, not_or] at hi
  norm_num [signAt, hi.1.1, hi.1.2, hi.2]

lemma cross_ineq {F : Family ι} (h3 : ThreeUnion F) (hd : Down F)
    {K T U W : Finset ι} (hs : Small F K) (hi : ∀ i, Small F (insert i K))
    (hc : K ⊆ T ∪ U ∪ W) :
    let a : ℚ := (fibre F K T).card
    let b : ℚ := (fibre F K U).card
    let c : ℚ := (fibre F K W).card
    2*a*b*c ≤ (room K/2-a)*(b*(room K-b)+c*(room K-c)) := by
  intro a b c
  let M := room K/2-a
  have hm : 0 ≤ M := by unfold M a; linarith only [small_fibre hs T]
  have hp (S : Finset ι) (hS : S ∈ (univ \ K).powerset) :
      -2 * (walsh S univ * coeff (fibre F K T) S *
        coeff (fibre F K U) S * coeff (fibre F K W) S) +
      (if S = ∅ then 2*a*b*c + M*(b^2+c^2) else 0) ≤
      M * (coeff (fibre F K U) S ^ 2 + coeff (fibre F K W) S ^ 2) := by
    by_cases h : S = ∅
    · subst S; simp [walsh,coeff,a,b,c]; linarith
    rw [ite_eq_right h, add_zero]
    have bound := fibre_bound hd K T hi (mem_powerset.mp hS) (nonempty_iff_ne_empty.mpr h)
    generalize coeff (fibre F K T) S = x at bound ⊢
    generalize coeff (fibre F K U) S = y
    generalize coeff (fibre F K W) S = z
    calc
      _ ≤ |-2 * (walsh S univ * x * y * z)| := le_abs_self _
      _ = |x| * (2 * |y| * |z|) := by
        simp only [abs_mul, abs_neg, walsh_abs, abs_of_pos (show (0:ℚ) < 2 by norm_num)]
        ring
      _ ≤ M * (y^2 + z^2) := by
        have le : 2 * |y| * |z| ≤ y^2+z^2 := by
          have e := sq_nonneg (|y|-|z|)
          rw [sub_sq, sq_abs, sq_abs] at e
          linarith
        exact mul_le_mul bound le (by positivity) hm
  have h := sum_le_sum hp
  rw [sum_add_distrib, ← mul_sum, cross_cubic h3 hc, sum_ite_eq',
    ite_eq_left (by simp), ← mul_sum, sum_add_distrib, fibre_energy, fibre_energy] at h
  unfold M a b c at *
  linarith only [h]

lemma three_numbers {a b c v : ℚ} (ha : 2*a ≤ v)
    (hb : b ≤ a) (hc : c ≤ a)
    (h : 2*a*b*c ≤ (v/2-a)*(b*(v-b)+c*(v-c))) : a+b+c ≤ v := by
  by_contra! hsum
  have hp : 0 < a := by linarith
  have bp : 0 < b := by linarith
  have cp : 0 < c := by linarith
  have q : v/2 - a < b/2 := by linarith
  have r : v/2 - a < c/2 := by linarith
  have h1 : (v/2-a)*(v-b) < c*a := by
    linarith only [mul_le_mul_of_nonneg_left (show v-b ≤ 2*a by linarith)
      (show 0 ≤ v/2-a by linarith),mul_lt_mul_of_pos_right r hp]
  have h2 : (v/2-a)*(v-c) < b*a := by
    linarith only [mul_le_mul_of_nonneg_left (show v-c ≤ 2*a by linarith)
      (show 0 ≤ v/2-a by linarith),mul_lt_mul_of_pos_right q hp]
  linarith only [h,mul_lt_mul_of_pos_left h1 bp, mul_lt_mul_of_pos_left h2 cp]

def mass (F : Family ι) (K T : Finset ι) : ℚ := (fibre F K T).card

lemma cross_sum {F : Family ι} (h3 : ThreeUnion F) (hd : Down F)
    {K T U W : Finset ι} (hs : Small F K) (hi : ∀ i, Small F (insert i K))
    (hc : K ⊆ T ∪ U ∪ W) :
    mass F K T + mass F K U + mass F K W ≤ room K := by
  have aux (A B C : Finset ι) (h : K ⊆ A ∪ B ∪ C)
      (hb : mass F K B ≤ mass F K A) (hc' : mass F K C ≤ mass F K A) :
      mass F K A + mass F K B + mass F K C ≤ room K :=
    three_numbers (small_fibre hs A) hb hc' (cross_ineq h3 hd hs hi h)
  have h1 : K ⊆ U ∪ T ∪ W := by rw [union_comm U T]; exact hc
  have h2 : K ⊆ W ∪ T ∪ U := by rw [union_assoc,union_comm W]; exact hc
  let a := mass F K T
  let b := mass F K U
  let c := mass F K W
  rcases le_total b a with he|he
  · rcases le_total c a with hf|hf
    · exact aux T U W hc he hf
    · linarith only [aux W T U h2 hf (he.trans hf)]
  · rcases le_total c b with hf|hf
    · linarith only [aux U T W h1 he hf]
    · linarith only [aux W T U h2 (he.trans hf) hf]

/-! ### Symmetrising the fibre inequalities on 24 points -/

def perms (K : Finset ι) : Finset (Equiv.Perm ι) :=
  univ.filter fun σ => K.image σ = K

def symmMass (F : Family ι) (K T : Finset ι) : ℚ :=
  ∑ σ ∈ perms K, mass F K (T.image σ)

omit [Fintype ι] in
lemma mass_anti {F : Family ι} (hd : Down F) (K : Finset ι)
    {U T : Finset ι} (h : U ⊆ T) : mass F K T ≤ mass F K U := by
  unfold mass
  norm_cast
  apply card_le_card_of_injOn (fun A => A \ K ∪ U)
  · intro A hA
    obtain ⟨ha,rfl⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨hd A ha _ (union_subset sdiff_subset
      (Subset.trans h inter_subset_left)), ?_⟩
    ext x
    have hu : x ∈ U → x ∈ K := fun hx => (mem_inter.mp (h hx)).2
    simp only [mem_inter, mem_union, mem_sdiff]
    tauto
  · intro A hA B hB e
    have eK := (mem_filter.mp hA).2.symm.trans (mem_filter.mp hB).2
    have hu : U ⊆ K := by
      rw [(mem_filter.mp hA).2] at h
      exact Subset.trans h inter_subset_right
    ext x
    by_cases hx : x ∈ K
    · simpa [hx] using (show x ∈ A ∩ K ↔ x ∈ B ∩ K from eK ▸ Iff.rfl)
    · have hnot : x ∉ U := fun h' => hx (hu h')
      change A \ K ∪ U = B \ K ∪ U at e
      simpa [hx,hnot] using (show x ∈ A \ K ∪ U ↔ x ∈ B \ K ∪ U from e ▸ Iff.rfl)

lemma symm_swap (F : Family ι) {K T : Finset ι} {x y : ι}
    (hx : x ∈ K) (hy : y ∈ K) :
    symmMass F K (T.image (Equiv.swap x y)) = symmMass F K T := by
  let τ := Equiv.swap x y
  have inv (σ : Equiv.Perm ι) : σ * τ * τ = σ := by
    ext
    simp [τ]
  have fixe : K.image τ = K := by
    have stable (i : ι) (hi : i ∈ K) : τ i ∈ K := by
      by_cases h : i = x
      · subst i; simpa [τ] using hy
      by_cases h' : i = y
      · subst i; simpa [τ] using hx
      simpa [τ,Equiv.swap_apply_of_ne_of_ne h h'] using hi
    ext i
    refine ⟨fun h => ?_, fun h => mem_image.mpr ⟨τ i, stable _ h, by simp [τ]⟩⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact stable j hj
  have act (σ : Equiv.Perm ι) (hσ : σ ∈ perms K) : σ * τ ∈ perms K := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change K.image (σ ∘ τ) = K
    rw [← image_image, fixe, (mem_filter.mp hσ).2]
  unfold symmMass
  refine sum_bij (fun σ _ => σ * τ) act ?_ ?_ ?_
  · intro σ _ ρ _ h
    exact mul_right_cancel h
  · intro σ hσ
    exact ⟨σ * τ, act σ hσ, inv σ⟩
  · intro σ _
    simp only [image_image]; try rfl

lemma symm_anti {F : Family ι} (hd : Down F) {K T U : Finset ι}
    (ht : T ⊆ K) (hu : U ⊆ K) (hsize : U.card ≤ T.card) :
    symmMass F K T ≤ symmMass F K U := by
  suffices ∀ n : ℕ, ∀ A ⊆ K, U.card ≤ A.card → (U \ A).card ≤ n →
      symmMass F K A ≤ symmMass F K U from this _ T ht hsize le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A ha hc hn
    by_cases sub : U ⊆ A
    · exact sum_le_sum fun σ _ => mass_anti hd K (image_mono (⇑σ) sub)
    obtain ⟨x,hx,hxa⟩ := not_subset.mp sub
    have hnsub : ¬ A ⊆ U := fun h => sub (eq_of_subset_of_card_le h hc).ge
    obtain ⟨y,hy,hyu⟩ := not_subset.mp hnsub
    let B := A.image (Equiv.swap x y)
    have xb : x ∈ B := mem_image.mpr ⟨y,hy,by simp⟩
    have step : U \ B ⊂ U \ A := by
      refine ⟨?_,fun h => (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hx,hxa⟩))).2 xb⟩
      intro i hi
      obtain ⟨hiu,hib⟩ := mem_sdiff.mp hi
      refine mem_sdiff.mpr ⟨hiu,fun h => hib (mem_image.mpr ⟨i,h,?_⟩)⟩
      exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
        (by rintro rfl; contradiction)
    have bk : B ⊆ K := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      by_cases h : j = x
      · subst j; simpa using ha hy
      by_cases h' : j = y
      · subst j; simpa using hu hx
      rw [Equiv.swap_apply_of_ne_of_ne h h']
      exact ha hj
    have eb : B.card = A.card := card_image_of_injective _ (Equiv.swap x y).injective
    rw [← symm_swap F (hu hx) (ha hy)]
    exact ih _ ((card_lt_card step).trans_le hn) B bk (by omega) le_rfl

lemma symm_cross {F : Family ι} (h3 : ThreeUnion F) (hd : Down F)
    {K : Finset ι} (hs : Small F K) (hi : ∀ i, Small F (insert i K))
    {A B : Finset ι} (ha : A ⊆ K) (hb : B ⊆ K)
    (hk : A.card + 2 * B.card = K.card) :
    symmMass F K A + 2 * symmMass F K B ≤ (perms K).card * room K := by
  have e : (K \ A).card = 2 * B.card := by rw [card_sdiff_of_subset ha]; omega
  have pos : 0 < ((K \ A).powersetCard B.card).card := by
    rw [card_powersetCard]; apply Nat.choose_pos; omega
  obtain ⟨C,hC⟩ := card_pos.mp pos
  obtain ⟨hCk,hc⟩ := mem_powersetCard.mp hC
  let D := (K \ A) \ C
  have hd' : D.card = B.card := by unfold D; rw [card_sdiff_of_subset hCk]; omega
  have cover : K ⊆ A ∪ C ∪ D := by
    intro x h
    simp only [D,mem_sdiff,mem_union]
    tauto
  have tot : symmMass F K A + symmMass F K C + symmMass F K D ≤
      (perms K).card * room K := by
    unfold symmMass
    rw [← sum_add_distrib, ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro σ hσ
    apply cross_sum h3 hd hs hi
    have sub : K.image σ ⊆ (A ∪ C ∪ D).image σ := image_mono (⇑σ) cover
    rwa [(mem_filter.mp hσ).2, image_union, image_union] at sub
  have ck : C ⊆ K := Subset.trans hCk sdiff_subset
  have dk : D ⊆ K := Subset.trans sdiff_subset sdiff_subset
  linarith only [tot,symm_anti hd hb ck hc.le,symm_anti hd hb dk hd'.le]

lemma symm_weight (F : Family ι) (K : Finset ι) (w : ℕ → ℚ) :
    ∑ T ∈ K.powerset, w T.card * symmMass F K T =
      (perms K).card * ∑ T ∈ K.powerset, w T.card * mass F K T := by
  simp only [symmMass,mul_sum]
  rw [sum_comm]
  have eq (σ : Equiv.Perm ι) (hσ : σ ∈ perms K) :
      ∑ T ∈ K.powerset, w T.card * mass F K (T.image σ) =
      ∑ T ∈ K.powerset, w T.card * mass F K T := by
    refine sum_bij (fun T _ => T.image σ) ?_ ?_ ?_ ?_
    · intro T h
      have sub := image_mono (f := ⇑σ) (mem_powerset.mp h)
      rw [(mem_filter.mp hσ).2] at sub
      exact mem_powerset.mpr sub
    · intro T _ U _ e
      simpa [image_image] using congrArg (fun V : Finset ι => V.image σ.symm) e
    · intro T h
      refine ⟨T.image σ.symm, mem_powerset.mpr ?_, by simp [image_image]⟩
      have sub := image_mono (f := ⇑σ.symm) (mem_powerset.mp h)
      have e : K.image σ.symm = K := by
        simpa [image_image] using congrArg (fun V : Finset ι => V.image σ.symm)
          (mem_filter.mp hσ).2.symm
      exact Subset.trans sub e.le
    · intro T _
      rw [card_image_of_injective _ σ.injective]
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, mul_sum]

def wt (j : ℕ) : ℚ := max (24 - 2 * (j:ℚ)) 0

def ceilingAt (v a b : ℚ) (j : ℕ) : ℚ :=
  if j < 6 then v/2 else if j < 8 then a else if j = 8 then v/3 else b

set_option maxHeartbeats 1500000 in
omit [DecidableEq ι] [Fintype ι] in
lemma bin_bound (K : Finset ι) (hk : K.card = 24)
    (v a b : ℚ) (hv : 0 < v) (ha : a+2*b ≤ v) (hb : b ≤ v/3) :
    ∑ T ∈ K.powerset, wt T.card * ceilingAt v a b T.card <
      24 * (109/4000) * 2^K.card * v := by
  let w := fun j => wt j * ceilingAt v a b j
  change (∑ T ∈ K.powerset, w T.card) < _
  rw [sum_powerset_apply_card, hk]
  unfold w
  have ch (j : ℕ) (hj : j ≤ 24) : Nat.choose 24 j =
      Nat.factorial 24 / (Nat.factorial j * Nat.factorial (24-j)) :=
    Nat.choose_eq_factorial_div_factorial hj
  simp only [Finset.sum_range_succ, sum_range_zero, nsmul_eq_mul]
  simp (disch := decide) only [ch]
  norm_num [wt, ceilingAt, Nat.factorial]
  linarith

omit [DecidableEq ι] [Fintype ι] in
lemma subset_size {K : Finset ι} {k : ℕ} (h : k ≤ K.card) :
    ∃ T ⊆ K, T.card = k := by
  have pos : 0 < (K.powersetCard k).card := by
    rw [card_powersetCard]
    exact Nat.choose_pos h
  obtain ⟨T,ht⟩ := card_pos.mp pos
  exact ⟨T, mem_powersetCard.mp ht⟩

lemma bound24 {F : Family ι} (h3 : ThreeUnion F) (hd : Down F)
    {K : Finset ι} (hs : Small F K) (hi : ∀ i, Small F (insert i K))
    (hk : K.card = 24) :
    ∑ i ∈ K, coeff F {i} < 24 * (109/4000) * vol ι := by
  have pos : 0 < ((perms K).card : ℚ) := by
    have h : Equiv.refl ι ∈ perms K := by simp [perms]
    exact_mod_cast card_pos.mpr ⟨_,h⟩
  let v := (perms K).card * room K
  have hv : 0 < v := by unfold v room; positivity
  obtain ⟨A,ha,ca⟩ := subset_size (show 6 ≤ K.card by omega)
  obtain ⟨B,hb,cb⟩ := subset_size (show 8 ≤ K.card by omega)
  obtain ⟨C,hc,cc⟩ := subset_size (show 9 ≤ K.card by omega)
  have e1 : symmMass F K A + 2 * symmMass F K C ≤ v :=
    symm_cross h3 hd hs hi ha hc (by omega)
  have e2 : symmMass F K B ≤ v/3 := by
    have e : symmMass F K B + 2 * symmMass F K B ≤ v :=
      symm_cross h3 hd hs hi hb hb (by omega)
    linarith
  have e3 := (symm_anti hd hc hb (by omega)).trans e2
  have hm (T : Finset ι) (ht : T ⊆ K) :
      symmMass F K T ≤ ceilingAt v (symmMass F K A) (symmMass F K C) T.card := by
    unfold ceilingAt
    split_ifs with h h' h''
    · have hhalf : symmMass F K T ≤ ∑ _σ ∈ perms K, room K / 2 := by
        apply sum_le_sum
        intro σ _
        unfold mass
        linarith only [small_fibre hs (T.image σ)]
      rw [sum_const,nsmul_eq_mul] at hhalf
      unfold v
      linarith
    · exact symm_anti hd ht ha (by omega)
    · exact (symm_anti hd ht hb (by omega)).trans e2
    · exact symm_anti hd ht hc (by omega)
  have hwt : (∑ T ∈ K.powerset, wt T.card * mass F K T) < 24 * (109/4000) * vol ι := by
    apply lt_of_mul_lt_mul_left _ pos.le
    rw [← symm_weight]
    calc
      _ ≤ ∑ T ∈ K.powerset, wt T.card *
          ceilingAt v (symmMass F K A) (symmMass F K C) T.card := by
        refine sum_le_sum fun T h => ?_
        exact mul_le_mul_of_nonneg_left (hm T (mem_powerset.mp h)) (le_max_right _ _)
      _ < _ := by
        have h := bin_bound K hk _ _ _ hv e1 e3
        unfold v at h
        rw [← room_vol K]
        linarith only [h]
  simp only [coeff]
  rw [sum_comm]
  apply lt_of_le_of_lt _ hwt
  calc
    _ ≤ ∑ A ∈ F, wt (A ∩ K).card := by
      refine sum_le_sum fun A _ => ?_
      rw [weight, hk]
      push_cast
      exact le_max_left _ _
    _ = ∑ T ∈ K.powerset, ∑ A ∈ F, if T = A ∩ K then wt T.card else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun A _ => ?_
      simp [inter_subset_right]
    _ = _ := by
      refine sum_congr rfl fun T _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rfl

def core (F : Family ι) : Finset ι :=
  univ.filter fun i => max (cutoff F) (109/4000 * vol ι) ≤ coeff F {i}

lemma core_large {F : Family ι} (h3 : ThreeUnion F) (hd : Down F)
    (ha : 0 < (F.card : ℚ))
    (hdeg : ∀ i, vol ι < 16 * (degree F i : ℚ)) :
    ¬ Small F (core F) := by
  apply large_at h3 hd ha hdeg (R := max (cutoff F) (109/4000 * vol ι))
  have hn : 0 < vol ι := by unfold vol; positivity
  rcases le_total (109/4000 * vol ι) (cutoff F) with h|h
  · rw [max_eq_left h]; exact algebra ha hn
  · rw [max_eq_right h]
    linarith only [sq_nonneg ((F.card : ℚ) - 5/32 * vol ι),sq_pos_of_pos hn]

/-- A smaller set of heavy coordinates suffices at the cost of allowing
one extra unrestricted point. -/
theorem localise25 {F : Family ι} (h3 : ThreeUnion F) (hd : Down F)
    (ha : 0 < (F.card : ℚ))
    (hdeg : ∀ i, vol ι < 16 * (degree F i : ℚ)) :
    ∃ K : Finset ι, K.card ≤ 24 ∧ K ⊆ core F ∧
      (¬ Small F K ∨ ∃ i, ¬ Small F (insert i K)) := by
  by_cases h : 24 ≤ (core F).card
  · obtain ⟨K,hin,hk⟩ := subset_size h
    refine ⟨K,hk.le,hin,?_⟩
    by_contra! hno
    have low : 24 * (109/4000) * vol ι ≤ ∑ i ∈ K, coeff F {i} := by
      calc
        _ = ∑ _i ∈ K, 109/4000 * vol ι := by rw [sum_const,nsmul_eq_mul,hk]; push_cast; ring
        _ ≤ _ := sum_le_sum fun i hi => (le_max_right _ _).trans (mem_filter.mp (hin hi)).2
    exact (bound24 h3 hd hno.1 hno.2 hk).not_ge low
  · exact ⟨core F,le_of_not_ge h,Subset.rfl,Or.inl (core_large h3 hd ha hdeg)⟩

lemma outside_small (F : Family ι) (K : Finset ι)
    (h : ∀ A ∈ F, ∀ B ∈ F, 26 ≤ (univ \ (A ∪ B)).card)
    (hk : K.card ≤ 25) : Small F K := by
  let Y : Finset ι := univ \ K
  let L := outside F K
  have sub : L ⊆ Y.powerset := by
    intro T ht
    obtain ⟨A,_,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (by intro i hi; exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩)
  let R := L.image fun T => Y \ T
  have subR : R ⊆ Y.powerset := by
    intro T ht
    obtain ⟨A,_,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr sdiff_subset
  have rev (T : Finset ι) (hT : T ∈ L) : Y \ (Y \ T) = T := by
    have hh := mem_powerset.mp (sub hT)
    ext i
    by_cases hti : i ∈ T
    · simp [hti, hh hti]
    · simp [hti]
  have hie : Set.InjOn (fun T => Y \ T) ↑L := by
    intro A hA B hB e
    simpa only [rev A hA, rev B hB] using congrArg (fun T => Y \ T)
      (show Y \ A = Y \ B from e)
  have size : R.card = L.card := card_image_of_injOn hie
  have dis : Disjoint L R := by
    refine disjoint_left.mpr ?_
    intro T ht hr
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hr
    obtain ⟨A,ha,e⟩ := mem_image.mp ht
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hB
    have subK : univ \ (A ∪ C) ⊆ K := by
      intro i hi
      have hh := (mem_sdiff.mp hi).2
      rw [mem_union, not_or] at hh
      by_contra hy
      have hY : i ∈ Y \ (C \ K) := by simp [Y,hy,hh.2]
      rw [← e] at hY
      exact hh.1 (mem_sdiff.mp hY).1
    exact (by have := card_le_card subK; have := h A ha C hc; omega)
  have half := card_le_card (union_subset sub subR)
  rw [card_union_of_disjoint dis, size, card_powerset, ← two_mul] at half
  have power : K.card + Y.card = Fintype.card ι := by
    unfold Y
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have := card_le_univ K
    omega
  have half' : 2 * (L.card : ℚ) ≤ 2 ^ Y.card := by exact_mod_cast half
  unfold Small vol
  rw [← power, pow_add]
  change 2 * 2 ^ K.card * (L.card : ℚ) ≤ _
  linarith only [mul_le_mul_of_nonneg_left half' (show (0:ℚ) ≤ 2 ^ K.card by positivity)]

/-- Daykin's r=3 inequality in the range where any two members leave
at least 26 points uncovered. No maximality or downset assumption. -/
theorem daykin_of_pair_gap (hn : 4 ≤ Fintype.card ι) (F : Family ι)
    (cover : ∀ i, ∃ A ∈ F, i ∈ A)
    (three : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ∪ B ∪ C ≠ univ)
    (gap : ∀ A ∈ F, ∀ B ∈ F, 26 ≤ (univ \ (A ∪ B)).card) :
    ∃ i, (F.filter fun A => i ∈ A).card ≤ 2 ^ (Fintype.card ι - 4) := by
  let D := F.biUnion fun A => A.powerset
  have memD (T : Finset ι) : T ∈ D ↔ ∃ A ∈ F, T ⊆ A := by simp [D]
  have sub : F ⊆ D := fun A ha => (memD A).mpr ⟨A,ha,Subset.rfl⟩
  have down : Down D := by
    intro A ha B hb
    obtain ⟨C,hC,hAC⟩ := (memD A).mp ha
    exact (memD B).mpr ⟨C,hC,Subset.trans hb hAC⟩
  have h3 : ThreeUnion D := by
    intro A hA B hB C hC e
    obtain ⟨P,hP,hAP⟩ := (memD A).mp hA
    obtain ⟨Q,hQ,hBQ⟩ := (memD B).mp hB
    obtain ⟨R,hR,hCR⟩ := (memD C).mp hC
    apply three P hP Q hQ R hR
    apply Subset.antisymm (subset_univ _)
    rw [← e]
    exact union_subset_union (union_subset_union hAP hBQ) hCR
  have hgap : ∀ A ∈ D, ∀ B ∈ D, 26 ≤ (univ \ (A ∪ B)).card := by
    intro A hA B hB
    obtain ⟨P,hP,hAP⟩ := (memD A).mp hA
    obtain ⟨Q,hQ,hBQ⟩ := (memD B).mp hB
    apply (gap P hP Q hQ).trans
    apply card_le_card
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hi).2 (union_subset_union hAP hBQ h)⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨A,hA,_⟩ := cover i
  have hd : 0 < (D.card : ℚ) := by exact_mod_cast card_pos.mpr ⟨A,sub hA⟩
  by_contra! h
  have hdeg (j : ι) : vol ι < 16 * (degree D j : ℚ) := by
    have le : 2 ^ (Fintype.card ι - 4) < degree D j :=
      (h j).trans_le (card_le_card (filter_subset_filter _ sub))
    have lt : (2:ℕ) ^ Fintype.card ι < 16 * degree D j := by
      conv_lhs => rw [show Fintype.card ι = 4 + (Fintype.card ι - 4) by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_left le (by decide)
    unfold vol
    exact_mod_cast lt
  obtain ⟨K,hK,_,hno⟩ := localise25 h3 down hd hdeg
  rcases hno with hno|⟨j,hno⟩
  · exact hno (outside_small D K hgap (by omega))
  · exact hno (outside_small D (insert j K) hgap (by
      have := card_insert_le j K
      omega))

end DaykinRWiseUnionDegree
