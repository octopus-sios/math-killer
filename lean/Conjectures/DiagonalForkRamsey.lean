/-
Induced diagonal fork Ramsey numbers, in the notation of
Axenovich & Winter, arXiv:2402.13423, Theorem 4.
-/
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DiagonalForkRamsey

open Finset
open Nat (choose)

def M (t : ℕ) := choose t (t / 2)

private lemma diag (n k : ℕ) :
    (k+1) * choose (n+1) (k+1) = (n+1) * choose n k := by
  rw [Nat.add_one_mul_choose_eq, mul_comm]

private lemma row {n k : ℕ} (_h : k ≤ n) :
    (n+1-k) * choose (n+1) k = (n+1) * choose n k := by
  rw [mul_comm, ← Nat.choose_mul_succ_eq, mul_comm]

private lemma odd_eq (m : ℕ) : (m+1) * M (2*m+1) = (2*m+1) * M (2*m) := by
  unfold M
  rw [show (2*m+1)/2 = m by omega, show 2*m/2 = m by omega]
  simpa only [show 2*m+1-m = m+1 by omega] using row (n := 2*m) (k := m) (by omega)

private lemma even_eq (m : ℕ) : M (2*m+1+1) = 2 * M (2*m+1) := by
  unfold M
  rw [show (2*m+1+1)/2 = m+1 by omega, show (2*m+1)/2 = m by omega]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < m+1 by omega)
  rw [diag]
  ring

private lemma growD {m : ℕ} (hm : 2 ≤ m) :
    7 * M (2*m+1) ≤ 2 * M (2*(m+1)+1) := by
  rw [show 2*(m+1) = 2*m+1+1 by omega]
  have e := odd_eq (m+1)
  rw [show 2*(m+1) = 2*m+1+1 by omega, even_eq] at e
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m+1+1 by omega)
  nlinarith only [e, Nat.mul_le_mul_right (M (2*m+1)) hm]

private lemma growB {n k : ℕ} (h : 5*k ≤ n) :
    4 * choose (n+1) k ≤ 5 * choose n k := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1-k by omega)
  rw [mul_left_comm _ 4, row (by omega)]
  rw [← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Beyond this cutoff, a single blue base already suffices. -/
private lemma cutoffBase {k : ℕ} (hk : 1 ≤ k) :
    2 * choose (5*k) k ≤ M (2*(2*k)+1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have step : choose (5*(k+1)) (k+1) = 5 * choose (5*k+4) k := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < k+1 by omega)
      rw [show 5*(k+1) = 5*k+4+1 by omega, diag]
      ring
    rw [step, show 2*(k+1) = 2*k+1+1 by omega]
    have a := growB (n := 5*k) (k := k) (by omega)
    have b := growB (n := 5*k+1) (k := k) (by omega)
    have c := growB (n := 5*k+2) (k := k) (by omega)
    have d := growB (n := 5*k+3) (k := k) (by omega)
    rw [show 5*k+1+1 = 5*k+2 by omega] at b
    rw [show 5*k+2+1 = 5*k+3 by omega] at c
    rw [show 5*k+3+1 = 5*k+4 by omega] at d
    have e := growD (m := 2*k) (by omega)
    have f := growD (m := 2*k+1) (by omega)
    omega

private lemma cutoff {m k : ℕ} (hk : 1 ≤ k) (h : 2*k ≤ m) :
    2 * choose (2*m+k) k ≤ M (2*m+1) := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [show 2*(2*k)+k = 5*k by omega]
    exact cutoffBase hk
  | succ m hm ih =>
    have a := growB (n := 2*m+k) (k := k) (by omega)
    have b := growB (n := 2*m+k+1) (k := k) (by omega)
    have e := growD (m := m) (by omega)
    rw [show 2*(m+1)+k = 2*m+k+1+1 by omega]
    omega

-- Compare the two binomial coefficients by adding one to both
-- arguments at each step. Each factor in the ratio is at least 3/2.
private lemma ratios {m q : ℕ} (h : q+1 ≤ m) :
    3^q * choose (m+1+q) q ≤ 2^q * choose (2*m+1+q) q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e := Nat.mul_le_mul (show 3 * (m+1+q+1) ≤ 2 * (2*m+1+q+1) by omega)
      (ih (by omega))
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q+1 by omega)
    rw [mul_left_comm (q+1) (3^(q+1)), mul_left_comm (q+1) (2^(q+1)),
        ← add_assoc (m+1) q 1, ← add_assoc (2*m+1) q 1, diag, diag,
        pow_succ, pow_succ]
    convert e using 1 <;> ring

private lemma gap {m k : ℕ} (hk : 4 ≤ k) (hm : k ≤ m) (h : m < 2*k) :
    3 * choose (m+k) k ≤ 2 * choose (2*m+k) (k-1) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hk
  let k := 4 + q
  have a : 3 * choose (m+k) (k-1) ≤ choose (2*m+k) (k-1) := by
    have e := ratios (m := m) (q := 3+q) (by omega)
    rw [show m+1+(3+q) = m+k by unfold k; omega,
        show 2*m+1+(3+q) = 2*m+k by unfold k; omega,
        pow_add, pow_add, show 3+q = k-1 by unfold k; omega] at e
    have p : 2^q ≤ (3:ℕ)^q := Nat.pow_le_pow_left (by decide) _
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^3 * 2^q by positivity)
    nlinarith only [e, Nat.mul_le_mul_right (choose (m+k) (k-1)) p,
      Nat.zero_le (2^q * choose (m+k) (k-1))]
  have b : k * choose (m+k) k = (m+1) * choose (m+k) (k-1) := by
    have u := diag (m+(k-1)) (k-1)
    have v := row (n := m+(k-1)) (k := k-1) (by omega)
    rw [show m+(k-1)+1 = m+k by unfold k; omega, show k-1+1 = k by unfold k; omega] at u
    rw [show m+(k-1)+1 = m+k by unfold k; omega,
      show m+k-(k-1) = m+1 by unfold k; omega] at v
    exact u.trans v.symm
  have c : choose (m+k) k ≤ 2 * choose (m+k) (k-1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by unfold k; omega)
    rw [b, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold k; omega)
  change 3 * choose (m+k) k ≤ 2 * choose (2*m+k) (k-1)
  omega

-- All pairs below k = 4 that survive the cutoff.
private lemma small {m k : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) (h : m < 2*k) (h' : k < 4) :
    let l := min (M (2*m)) (choose (2*m+k) k) - 1
    2*l < M (2*m+1) ∨
    l * choose (k+m) k < (choose (2*m+k+1) k - l) * (M (2*m+1) - l) := by
  have p : (k = 1 ∧ m = 1) ∨ (k = 2 ∧ m = 2) ∨ (k = 2 ∧ m = 3) ∨
      (k = 3 ∧ m = 3) ∨ (k = 3 ∧ m = 4) ∨ (k = 3 ∧ m = 5) := by omega
  rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    decide

private lemma numerical {t k l : ℕ} (hk : 1 ≤ k) (hm : k ≤ t/2)
    (ht : l < M t) (hb : l < choose (t+k) k) (hd : M (t+1) ≤ 2*l) :
    l * choose (k+(t+1)/2) k < (choose (t+k+1) k - l) * (M (t+1) - l) := by
  let m := t/2
  have te : t = 2*m := by
    by_contra h
    have e := even_eq m
    rw [show 2*m+1 = t by omega] at e
    omega
  change k ≤ m at hm
  rw [te] at hb ht hd ⊢
  rw [show (2*m+1)/2 = m by omega]
  have h : m < 2*k := by
    by_contra! h
    have := cutoff hk h
    omega
  by_cases u : k < 4
  · have a : l ≤ min (M (2*m)) (choose (2*m+k) k) - 1 := by omega
    rcases small hk (show k ≤ m from hm) h u with b|b
    · omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ a)
      (lt_of_lt_of_le b (Nat.mul_le_mul (Nat.sub_le_sub_left a _) (Nat.sub_le_sub_left a _)))
  have g : 3 * choose (k+m) k < 2 * (choose (2*m+k+1) k - l) := by
    have e := gap (le_of_not_gt u) (show k ≤ m from hm) h
    have p : choose (2*m+k+1) k = choose (2*m+k) (k-1) + choose (2*m+k) k := by
      simpa only [show k-1+1 = k by omega] using Nat.choose_succ_succ' (2*m+k) (k-1)
    rw [add_comm k m]
    omega
  have f : 2*l < 3 * (M (2*m+1) - l) := by
    have e := odd_eq m
    have p : 5 * M (2*m) ≤ 3 * M (2*m+1) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < m+1 by omega)
      nlinarith only [e, Nat.mul_le_mul_right (M (2*m)) (show 2 ≤ m by omega)]
    omega
  nlinarith only [Nat.mul_lt_mul_of_pos_right g (show 0 < M (2*m+1) - l by omega),
    Nat.mul_le_mul_right (choose (k+m) k) f.le]

/-- A base and exactly j pairwise incomparable leaves strictly above it,
all in the base color. -/
def HasFork {N : ℕ} (j : ℕ) (c : Finset (Fin N) → Bool) : Prop :=
  ∃ (x : Finset (Fin N)) (A : Finset (Finset (Fin N))),
    #A = j ∧ IsAntichain (· ⊆ ·) (A : Set (Finset (Fin N))) ∧
    ∀ a ∈ A, x ⊂ a ∧ c a = c x

def Forces (j N : ℕ) : Prop := ∀ c : Finset (Fin N) → Bool, HasFork j c

private lemma layer_bound {N l : ℕ} {c : Finset (Fin N) → Bool}
    (h : ¬ HasFork (l+1) c) (x : Finset (Fin N)) (r : ℕ)
    (A : Finset (Finset (Fin N))) (ha : ∀ a ∈ A, #a = r ∧ x ⊂ a ∧ c a = c x) :
    #A ≤ l := by
  by_contra! h'
  obtain ⟨B,hB,e⟩ := exists_subset_card_eq (show l+1 ≤ #A from h')
  apply h
  refine ⟨x, B, e, ?_, fun a hb => (ha a (hB hb)).2⟩
  intro a ha' b hb' ne hab
  exact ne (eq_of_subset_of_card_le hab ((ha b (hB hb')).1.trans
    (ha a (hB ha')).1.symm).le)

private lemma above_count {N k d : ℕ} (hn : N = k+d) (x : Finset (Fin N)) (hx : #x = k) :
    M d ≤ #((powersetCard (k+d/2) (univ : Finset (Fin N))).filter (x ⊆ ·)) := by
  have hc : #(univ \ x) = d := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  unfold M
  rw [← hc, ← card_powersetCard]
  apply card_le_card_of_injOn (fun a => x ∪ a)
  · intro a ha
    obtain ⟨hs,he⟩ := mem_powersetCard.mp ha
    have dis : Disjoint x a := disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp (hs hz)).2 hy
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_left⟩
    rw [card_union_of_disjoint dis, hx, he]
  · intro a ha b hb e
    have f : ∀ y : Finset (Fin N), y ⊆ univ \ x → (x ∪ y) \ x = y := by
      intro y hy
      ext z
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h,(mem_sdiff.mp (hy h)).2⟩⟩
    exact (f a (mem_powersetCard.mp ha).1).symm.trans
      ((congrArg (· \ x) e).trans (f b (mem_powersetCard.mp hb).1))

/-- The order on the two levels is inclusion, counted from both ends.
Here l is one less than the number of leaves. -/
theorem incidence {N k d l : ℕ} (hn : N = k+d) (hk : 0 < k) (hd : 2 ≤ d)
    (hb : l < choose N k) (h : ¬ Forces (l+1) N) :
    M d ≤ 2*l ∧
    (choose N k - l) * (M d - l) ≤ l * choose (k+d/2) k := by
  unfold Forces at h
  obtain ⟨c,h⟩ := not_forall.mp h
  let L := fun i => powersetCard i (univ : Finset (Fin N))
  -- Red means the color of the empty set; B consists of blue k-sets.
  let R := fun i => (L i).filter (fun x => c x = c ∅)
  let B := (L k).filter (fun x => c x ≠ c ∅)
  let s := k+d/2
  have red : ∀ i, 0 < i → #(R i) ≤ l := by
    intro i hi
    apply layer_bound h ∅ i
    intro a ha
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    have ae := (mem_powersetCard.mp ha).2
    exact ⟨ae, ⟨empty_subset _, fun h' => by have := card_le_card h'; simp [ae, hi.ne'] at this⟩, e⟩
  have blue : choose N k - l ≤ #B := by
    have e : #(R k) + #B = choose N k := by
      have eq : #(R k) + #B = #(L k) := card_filter_add_card_filter_not (fun z => c z = c ∅)
      exact eq.trans (by simp [L])
    have := red k hk
    omega
  have top := red s (by unfold s; omega)
  -- Count red supersets of each blue base, then blue subsets of each red set.
  have lower : ∀ x ∈ B, M d - l ≤ #((R s).bipartiteAbove (· ⊆ ·) x) := by
    intro x hx
    obtain ⟨hL,hc⟩ := mem_filter.mp hx
    have he := (mem_powersetCard.mp hL).2
    let A := (L s).filter (x ⊆ ·)
    have count : M d ≤ #A := above_count hn x he
    have upper : #(A.filter (fun y => c y ≠ c ∅)) ≤ l := by
      apply layer_bound h x s
      intro y hy
      obtain ⟨hy,cy⟩ := mem_filter.mp hy
      obtain ⟨hy,hxy⟩ := mem_filter.mp hy
      have ey := (mem_powersetCard.mp hy).2
      refine ⟨ey, ⟨hxy, fun h' => by have := card_le_card h'; unfold s at ey; omega⟩, ?_⟩
      revert cy hc
      cases c y <;> cases c x <;> cases c ∅ <;> simp
    have e : #(A.filter (fun y => c y = c ∅)) + #(A.filter (fun y => c y ≠ c ∅)) = #A :=
      card_filter_add_card_filter_not (fun z => c z = c ∅)
    have f : (R s).bipartiteAbove (· ⊆ ·) x = A.filter (fun y => c y = c ∅) := by
      ext y
      simp [R,A,bipartiteAbove, and_comm, and_left_comm]
    rw [f]
    omega
  have upper : ∀ y ∈ R s, #(B.bipartiteBelow (· ⊆ ·) y) ≤ choose s k := by
    intro y hy
    have ey := (mem_powersetCard.mp (mem_filter.mp hy).1).2
    rw [← ey, ← card_powersetCard]
    apply card_le_card
    intro x hx
    obtain ⟨hx,hxy⟩ := mem_filter.mp hx
    exact mem_powersetCard.mpr ⟨hxy, (mem_powersetCard.mp (mem_filter.mp hx).1).2⟩
  constructor
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #B by omega)
    have e := (lower x hx).trans (show #((R s).bipartiteAbove (· ⊆ ·) x) ≤ #(R s) from
      card_le_card (filter_subset _ _))
    omega
  · exact (Nat.mul_le_mul_right _ blue).trans
      ((card_mul_le_card_mul (· ⊆ ·) lower upper).trans (Nat.mul_le_mul_right _ top))

/-- The two thresholds specifying t and k, with both minimality clauses. -/
structure Threshold (j t k : ℕ) : Prop where
  two : 2 ≤ j
  width : j ≤ M t
  minWidth : ∀ i < t, M i < j
  rank : j ≤ choose (t+k) k
  minRank : ∀ r < k, choose (t+r) r < j

theorem parameters {j : ℕ} (hj : 2 ≤ j) : ∃ t k, Threshold j t k := by
  have ex : ∃ t, j ≤ M t := ⟨j, by
    simpa [M] using Nat.choose_le_middle 1 j⟩
  let t := Nat.find ex
  have ht : j ≤ M t := Nat.find_spec ex
  have ex' : ∃ k, j ≤ choose (t+k) k :=
    ⟨t/2, ht.trans (Nat.choose_le_choose _ (by omega))⟩
  exact ⟨t, Nat.find ex', hj, ht, fun _ hi => lt_of_not_ge (Nat.find_min ex hi),
    Nat.find_spec ex', fun _ hi => lt_of_not_ge (Nat.find_min ex' hi)⟩

private lemma monoRank {n a b : ℕ} (h : a ≤ b) (hb : b ≤ n/2) :
    choose n a ≤ choose n b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

variable {j t k : ℕ}

lemma Threshold.bounds (h : Threshold j t k) : 0 < k ∧ k ≤ t/2 := by
  constructor
  · by_contra! e
    have := h.two.trans h.rank
    simp [show k = 0 by omega] at this
  · by_contra! e
    exact (h.minRank _ e).not_ge (h.width.trans (Nat.choose_le_choose _ (by omega)))

/-- AW's defining maximum, writing N − β(N,j) < t as
"no rank r ≤ N − t has size ≥ j". -/
theorem Threshold.star (h : Threshold j t k) :
    IsGreatest {N : ℕ | t ≤ N ∧ ∀ r ≤ N-t, choose N r < j} (t+k-1) := by
  obtain ⟨hk,hm⟩ := h.bounds
  constructor
  · refine ⟨by omega, fun r hr => ?_⟩
    have e := h.minRank (k-1) (by omega)
    rw [show t+(k-1) = t+k-1 by omega] at e
    exact lt_of_le_of_lt (monoRank (b := k-1) (by omega) (by omega)) e
  · intro N hN
    change t ≤ N ∧ ∀ r ≤ N-t, choose N r < j at hN
    by_contra! e
    exact (hN.2 k (by omega)).not_ge (h.rank.trans (Nat.choose_le_choose _ (by omega)))

/-- Universal upper bound, one above AW's general lower bound. -/
theorem upper (h : Threshold j t k) : Forces j (t+k+1) := by
  obtain ⟨hk,hm⟩ := h.bounds
  have hj := h.two
  let l := j-1
  have ht : l < M t := lt_of_lt_of_le (by unfold l; omega) h.width
  have hb : l < choose (t+k) k := lt_of_lt_of_le (by unfold l; omega) h.rank
  rw [show j = l+1 by unfold l; omega]
  by_contra e
  obtain ⟨a,b⟩ := incidence (d := t+1) (by omega) hk (by omega)
    (lt_of_lt_of_le hb (Nat.choose_le_succ _ _)) e
  exact (numerical hk hm ht hb a).not_ge b

private lemma low_bound {N b : ℕ} (bh : 0 < b) (A : Finset (Finset (Fin N)))
    (ha : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin N))))
    (he : ∀ a ∈ A, choose N (#a) ≤ b) : #A ≤ b := by
  have p : 0 < (b : ℚ) := by exact_mod_cast bh
  have a : ∑ _x ∈ A, (b : ℚ)⁻¹ ≤ 1 := by
    refine le_trans (b := ∑ x ∈ A, (choose (Fintype.card (Fin N)) (#x) : ℚ)⁻¹)
      (sum_le_sum ?_) (lubell_yamamoto_meshalkin_inequality_sum_inv_choose ha)
    intro x hx
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le
    · exact_mod_cast Nat.choose_pos x.card_le_univ
    · rw [Fintype.card_fin]; exact_mod_cast he x hx
  simpa [mul_inv_le_iff₀' p] using a

private lemma high_bound {N : ℕ} (x : Finset (Fin N)) (A : Finset (Finset (Fin N)))
    (ha : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin N))))
    (he : ∀ a ∈ A, x ⊆ a) : #A ≤ M (N-#x) := by
  let f := fun a : Finset (Fin N) => a.subtype (· ∈ xᶜ)
  have reflect : ∀ a b, b ∈ A → f a ⊆ f b → a ⊆ b := by
    intro a b hb h u hu
    by_cases h' : u ∈ x
    · exact he b hb h'
    · have h'' : (⟨u, mem_compl.mpr h'⟩ : ↥(xᶜ)) ∈ f a := mem_subtype.mpr hu
      exact mem_subtype.mp (h h'')
  have e : #(A.image f) = #A := by
    apply card_image_of_injOn
    intro a ha' b hb' eq
    exact Subset.antisymm (reflect _ _ hb' (le_of_eq eq)) (reflect _ _ ha' (le_of_eq eq.symm))
  have g : IsAntichain (· ⊆ ·) (↑(A.image f) : Set (Finset ↥(xᶜ))) := by
    intro a ha' b hb' ne h
    obtain ⟨a,ma,rfl⟩ := mem_image.mp ha'
    obtain ⟨b,mb,rfl⟩ := mem_image.mp hb'
    exact ha ma mb (fun h => ne (congrArg f h)) (reflect _ _ mb h)
  simpa [e, M, card_compl] using g.sperner

/-- The lower bound (Axenovich & Winter). -/
theorem lower (h : Threshold j t k) {N : ℕ} (hn : N < t+k) : ¬ Forces j N := by
  intro f
  obtain ⟨hk,hm⟩ := h.bounds
  obtain ⟨x,A,he,ha,ha'⟩ := f (fun a => decide (#a < k))
  by_cases hx : #x < k
  · have cut : #A ≤ choose (t+k-1) (k-1) := by
      apply low_bound (Nat.choose_pos (by omega)) A ha
      intro a ma
      have g := (ha' a ma).2
      have : #a < k := of_decide_eq_true (g.trans (decide_eq_true hx))
      exact (Nat.choose_le_choose _ (show N ≤ t+k-1 by omega)).trans
        (monoRank (by omega) (by omega))
    have v := h.minRank (k-1) (by omega)
    rw [show t+(k-1) = t+k-1 by omega] at v
    omega
  · have cut := high_bound x A ha (fun a ma => (ha' a ma).1.1)
    have v := h.minWidth (N-#x) (by omega)
    omega

/-- Every diagonal fork Ramsey number (at least two leaves) is one of
these two consecutive integers. -/
theorem two_values (hj : 2 ≤ j) :
    ∃ t k R, Threshold j t k ∧ IsLeast {N | Forces j N} R ∧
      (R = t+k ∨ R = t+k+1) := by
  obtain ⟨t,k,h⟩ := parameters hj
  by_cases e : Forces j (t+k)
  · exact ⟨t,k,t+k,h,⟨e,fun _ f => le_of_not_gt (fun hn => lower h hn f)⟩,Or.inl rfl⟩
  refine ⟨t,k,t+k+1,h,⟨upper h,?_⟩,Or.inr rfl⟩
  intro N hN
  change Forces j N at hN
  have : t+k ≤ N := le_of_not_gt (fun hn => lower h hn hN)
  exact lt_of_le_of_ne this (fun he => e (he.symm ▸ hN))

/-- The incidence test for the lower of the two values. -/
theorem exact_test (h : Threshold j t k)
    (test : (j-1) * choose (k+t/2) k <
      (choose (t+k) k - (j-1)) * (M t - (j-1))) :
    IsLeast {N | Forces j N} (t+k) := by
  refine ⟨?_,fun _ f => le_of_not_gt (fun hn => lower h hn f)⟩
  obtain ⟨hk,hm⟩ := h.bounds
  have hj := h.two
  change Forces j (t+k)
  rw [show j = j-1+1 by omega]
  by_contra e
  exact test.not_ge (incidence (d := t) (by omega) hk (by omega)
    (lt_of_lt_of_le (show j-1 < j by omega) h.rank) e).2

/-- An upper-end value must be in a short interval at the top
of its (t,k)-block. This is the finite estimate used for density one. -/
theorem exception_bound (h : Threshold j t k)
    (exc : IsLeast {N | Forces j N} (t+k+1)) :
    (min (choose (t+k) k) (M t) - (j-1))^2 ≤ (j-1) * choose (k+t/2) k := by
  have fail : ¬ Forces j (t+k) := by
    intro f
    have := exc.2 (show t+k ∈ {N | Forces j N} from f)
    omega
  have bound : (choose (t+k) k - (j-1)) * (M t - (j-1)) ≤
      (j-1) * choose (k+t/2) k := le_of_not_gt fun test => fail (exact_test h test).1
  rw [sq]
  exact (Nat.mul_le_mul (Nat.sub_le_sub_right (min_le_left _ _) _)
    (Nat.sub_le_sub_right (min_le_right _ _) _)).trans bound

end DiagonalForkRamsey
