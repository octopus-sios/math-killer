import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A counterexample to LP tightness at r = 58

Bence-Muk, arXiv:2612.17085, concluding question (q:tight). The final
theorem gives a feasible real point strictly above the two-star.
The proof counts sets using a two-term recurrence on prefix counts.
-/

namespace EmcK3LpTightness

open Finset
open scoped Classical

abbrev Edge := Finset ℕ

def edges (n r : ℕ) := (range n).powersetCard r

/-- Componentwise order, with coordinates numbered from 0. -/
def Dom (r : ℕ) (u v : Edge) : Prop :=
  ∃ (hu : u.card = r) (hv : v.card = r),
    ∀ i : Fin r, v.orderEmbOfFin hv i ≤ u.orderEmbOfFin hu i

/-- Dominating (2, 5, ..., 3r-1). -/
def Threshold (r : ℕ) (e : Edge) : Prop :=
  ∃ h : e.card = r, ∀ i : Fin r, 3 * i.val + 2 ≤ e.orderEmbOfFin h i

def Triple (a b c : Edge) : Prop := Disjoint a b ∧ Disjoint a c ∧ Disjoint b c

/-- All four families of inequalities, without reduction to canonical rows. -/
structure Feasible (n r : ℕ) (x : Edge → ℝ) : Prop where
  box : ∀ e ∈ edges n r, 0 ≤ x e ∧ x e ≤ 1
  shift : ∀ u ∈ edges n r, ∀ v ∈ edges n r, Dom r u v → x u ≤ x v
  threshold : ∀ e ∈ edges n r, Threshold r e → x e = 0
  matching : ∀ a ∈ edges n r, ∀ b ∈ edges n r, ∀ c ∈ edges n r,
    Triple a b c → x a + x b + x c ≤ 2
  pair : ∀ e ∈ edges n r, ∀ c ∈ edges n r,
    (∃ a ∈ edges n r, ∃ b ∈ edges n r, Triple a b c ∧ Dom r e a ∧ Dom r e b) →
      x e + x c ≤ 1

def U (n r : ℕ) : ℝ := (n.choose r : ℝ) - ((n-2).choose r : ℝ)

def hits (e : Edge) (k : ℕ) := (e ∩ range k).card

lemma hits_sorted {r : ℕ} (e : Edge) (he : e.card = r) (k : ℕ) :
    hits e k = (univ.filter fun i : Fin r => e.orderEmbOfFin he i < k).card := by
  have h : e ∩ range k = e.filter (fun a => a < k) := by
    ext; simp
  unfold hits
  rw [h]
  conv_lhs => arg 1; arg 2; rw [← image_orderEmbOfFin_univ e he]
  rw [filter_image, card_image_of_injective _ (e.orderEmbOfFin he).injective]

lemma Dom.hits_le {r : ℕ} {u v : Edge} (h : Dom r u v) (k : ℕ) :
    hits u k ≤ hits v k := by
  obtain ⟨hu, hv, hl⟩ := h
  rw [hits_sorted u hu, hits_sorted v hv]
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (hl i) (mem_filter.mp hi).2⟩

lemma Threshold.bound {r : ℕ} {e : Edge} (h : Threshold r e) (k : ℕ) :
    hits e k ≤ k / 3 := by
  obtain ⟨he, ht⟩ := h
  rw [hits_sorted e he]
  refine le_trans ?_ (card_range (k / 3)).le
  apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
  intro i hi
  have hi' := (mem_filter.mp hi).2
  have := ht i
  exact mem_range.mpr (by omega)

lemma Triple.bound {a b c : Edge} (t : Triple a b c) (k : ℕ) :
    hits a k + hits b k + hits c k ≤ k := by
  have h {u v : Edge} (d : Disjoint u v) : Disjoint (u ∩ range k) (v ∩ range k) :=
    d.mono inter_subset_left inter_subset_left
  unfold hits
  rw [← card_union_of_disjoint (h t.1),
      ← card_union_of_disjoint (disjoint_union_left.mpr ⟨h t.2.1, h t.2.2⟩)]
  refine le_trans (card_le_card ?_) (card_range k).le
  exact union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right

/-- A prefix test takes the length and current number of hits. -/
abbrev Test := ℕ → ℕ → Bool

def Pass (f : Test) (n : ℕ) (e : Edge) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n → f k (hits e k) = true

def bd (k : ℕ) := min ((k+1)/2) (min ((k+11)/3) ((175+k+8)/6))
def low (k z : ℕ) : Bool := decide (z < bd k)
def high (k z : ℕ) : Bool := decide ((k ≠ 1 ∨ z > 0) ∧ k < z + 2 * bd k)

lemma bd_gt {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 175) : k / 3 < bd k := by
  unfold bd
  omega

noncomputable def point (e : Edge) : ℝ :=
  (1 - (if Pass low 175 e then 1 else 0) + (if Pass high 175 e then 1 else 0)) / 2

lemma first_hit {e : Edge} (h : Pass high 175 e) : 0 < hits e 1 := by
  simpa [high] using (of_decide_eq_true (h 1 le_rfl (by decide)) :
    (1 ≠ (1:ℕ) ∨ hits e 1 > 0) ∧ 1 < hits e 1 + 2 * bd 1).1

lemma no_both {e : Edge} (h : Pass low 175 e) : ¬ Pass high 175 e := by
  have h0 : hits e 1 < bd 1 := of_decide_eq_true (h 1 le_rfl (by decide))
  have : bd 1 = 1 := rfl
  intro hh
  have := first_hit hh
  omega

lemma point_zero {e : Edge} (h : Pass low 175 e) : point e = 0 := by
  simp [point, h, no_both h]

lemma point_box (e : Edge) : 0 ≤ point e ∧ point e ≤ 1 := by
  unfold point
  split_ifs <;> norm_num

lemma point_half {e : Edge} (h : ¬ Pass high 175 e) : point e ≤ 1/2 := by
  unfold point
  rw [ite_eq_right h]
  split <;> norm_num

lemma point_shift {r : ℕ} {u v : Edge} (d : Dom r u v) : point u ≤ point v := by
  have hl (h : Pass low 175 v) : Pass low 175 u := by
    intro k hk hk'
    have hv : hits v k < bd k := of_decide_eq_true (h k hk hk')
    exact decide_eq_true (lt_of_le_of_lt (d.hits_le k) hv)
  have hh (h : Pass high 175 u) : Pass high 175 v := by
    intro k hk hk'
    have hu := h k hk hk'
    simp only [high, decide_eq_true_eq] at hu ⊢
    have := d.hits_le k
    omega
  unfold point
  split_ifs <;> norm_num <;> tauto

lemma point_matching {a b c : Edge} (t : Triple a b c) :
    point a + point b + point c ≤ 2 := by
  have ha := (point_box a).2
  have hb := (point_box b).2
  have hc := (point_box c).2
  have ht := t.bound 1
  by_cases a' : Pass high 175 a
  · have := first_hit a'
    have b' := point_half (e := b) (fun h => by have := first_hit h; omega)
    have c' := point_half (e := c) (fun h => by have := first_hit h; omega)
    linarith
  have ha' := point_half a'
  by_cases b' : Pass high 175 b
  · have := first_hit b'
    have c' := point_half (e := c) (fun h => by have := first_hit h; omega)
    linarith
  linarith [point_half b']

lemma point_pair {r : ℕ} {a b c e : Edge} (t : Triple a b c)
    (da : Dom r e a) (db : Dom r e b) : point e + point c ≤ 1 := by
  have he : ¬ Pass high 175 e := by
    intro h
    have := first_hit h
    have := t.bound 1
    have := da.hits_le 1
    have := db.hits_le 1
    omega
  by_cases hc : Pass high 175 c
  · have hl : Pass low 175 e := by
      intro k hk hk'
      have h := hc k hk hk'
      simp only [high, decide_eq_true_eq] at h
      have := t.bound k
      have := da.hits_le k
      have := db.hits_le k
      simp only [low, decide_eq_true_eq]
      omega
    rw [point_zero hl, zero_add]
    exact (point_box c).2
  linarith [point_half he, point_half hc]

theorem point_feasible : Feasible 175 58 point where
  box e _ := point_box e
  shift _ _ _ _ h := point_shift h
  threshold _ _ h := point_zero fun k hk hk' =>
    decide_eq_true (lt_of_le_of_lt (h.bound k) (bd_gt hk hk'))
  matching _ _ _ _ _ _ t := point_matching t
  pair _ _ _ _ h := by
    obtain ⟨_, _, _, _, t, da, db⟩ := h
    exact point_pair t da db

/-! ### Counting by prefix tests -/

noncomputable def kept (f : Test) (n j : ℕ) :=
  (edges n j).filter (Pass f n)

lemma mem_kept {f : Test} {n j : ℕ} {e : Edge} :
    e ∈ kept f n j ↔ (e ⊆ range n ∧ e.card = j) ∧ Pass f n e := by
  simp only [kept, edges, mem_filter, mem_powersetCard]

lemma not_mem_last {f : Test} {n j : ℕ} {e : Edge} (he : e ∈ kept f n j) : n ∉ e := by
  intro hn
  exact lt_irrefl n (mem_range.mp ((mem_kept.mp he).1.1 hn))

lemma pass_insert (f : Test) (n : ℕ) (e : Edge) : Pass f n (insert n e) ↔ Pass f n e := by
  have eq (k : ℕ) (hk : k ≤ n) : hits (insert n e) k = hits e k := by
    unfold hits
    congr 1
    ext x
    simp only [mem_inter, mem_insert, mem_range]
    constructor
    · rintro ⟨h | h, hx⟩
      · omega
      exact ⟨h, hx⟩
    · exact fun h => ⟨Or.inr h.1, h.2⟩
  unfold Pass
  exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun hk => by rw [eq k hk]

lemma last_test (f : Test) (n j : ℕ) : kept f (n+1) j =
    if f (n+1) j then (edges (n+1) j).filter (Pass f n) else ∅ := by
  ext e
  unfold kept
  by_cases he : e ∈ edges (n+1) j
  · have hh : hits e (n+1) = j := by
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp he
      rw [hits, inter_eq_left.mpr hs, hc]
    have eq : Pass f (n+1) e ↔ Pass f n e ∧ f (n+1) j = true := by
      constructor
      · intro h
        exact ⟨fun k hk hk' => h k hk (by omega), hh ▸ h (n+1) (by omega) le_rfl⟩
      · rintro ⟨h, hl⟩ k hk hk'
        by_cases hkn : k = n+1
        · rw [hkn, hh]; exact hl
        exact h k hk (by omega)
    split <;> simp_all
  · split <;> simp [he]

lemma step_count (f : Test) (n j : ℕ) :
    ((edges (n+1) j).filter (Pass f n)).card =
    (kept f n j).card + if j = 0 then 0 else (kept f n (j-1)).card := by
  cases j with
  | zero => simp [edges, kept, powersetCard_zero]
  | succ j =>
    have dis : Disjoint (kept f n (j+1)) ((kept f n j).image (insert n)) := by
      rw [disjoint_left]
      intro e he hf
      obtain ⟨s, _, rfl⟩ := mem_image.mp hf
      exact not_mem_last he (mem_insert_self _ _)
    have inj : Set.InjOn (insert n) (↑(kept f n j) : Set Edge) := by
      intro a ha b hb hab
      have h := congrArg (fun s : Edge => s.erase n) hab
      simpa only [erase_insert (not_mem_last ha), erase_insert (not_mem_last hb)] using h
    have eq : (edges (n+1) (j+1)).filter (Pass f n) =
        kept f n (j+1) ∪ (kept f n j).image (insert n) := by
      unfold kept edges
      rw [range_add_one, powersetCard_succ_insert (notMem_range_self), filter_union, filter_image]
      simp_rw [pass_insert]
    rw [eq, card_union_of_disjoint dis, card_image_iff.mpr inj]
    simp

/-- Count prefixes keeping track of the number chosen. The `Nat.rec`
form lets kernel reduction share subproblems. -/
def dp (f : Test) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0)
    (fun k a z => if f (k+1) z then
      a z + (if z = 0 then 0 else a (z-1)) else 0) n

theorem dp_correct (f : Test) (n j : ℕ) : (kept f n j).card = dp f n j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero =>
      have h : Pass f 0 ∅ := by intro k hk hk'; omega
      simp [kept, edges, powersetCard_zero, filter_singleton, h, dp]
    | succ j =>
      have h : edges 0 (j+1) = ∅ := powersetCard_eq_empty.mpr (by simp)
      simp [kept, h, dp]
  | succ n ih =>
    change _ = if f (n+1) j then dp f n j + (if j = 0 then 0 else dp f n (j-1)) else 0
    rw [last_test]
    split
    · rw [step_count, ih, ih]
    · rfl

/-! ### Exact evaluations and violation -/

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

lemma count_low : dp low 175 58 = 20214888838118865955412356212076483574678428480 :=
  by decide +kernel

lemma count_high : dp high 175 58 = 33342715132119616861459651400211164246420767494 :=
  by decide +kernel

lemma total_count : Nat.choose 175 58 = 120499357810674686969470587353270181342721401000 :=
  by decide +kernel

lemma outside_count : Nat.choose 173 58 = 53708285195615003334964033220314709398470110160 :=
  by decide +kernel
end

lemma point_sum : (∑ e ∈ edges 175 58, point e) =
    ((Nat.choose 175 58 : ℝ) - dp low 175 58 + dp high 175 58) / 2 := by
  have hc : (edges 175 58).card = Nat.choose 175 58 := by
    simp [edges, card_powersetCard]
  simp only [point, div_eq_mul_inv, ← sum_mul, sum_add_distrib, sum_sub_distrib,
    sum_boole, sum_const, nsmul_eq_mul, mul_one, hc]
  rw [← dp_correct, ← dp_correct]
  rfl

theorem point_beats_U : U 175 58 < ∑ e ∈ edges 175 58, point e := by
  rw [point_sum, U, total_count, show 175 - 2 = 173 by rfl, outside_count, count_low, count_high]
  norm_num

/-- Negative answer to the LP question, not to the integer matching conjecture. -/
theorem counterexample :
    ∃ r : ℕ, 2 ≤ r ∧ ∃ x : Edge → ℝ, Feasible (3*r+1) r x ∧
      U (3*r+1) r < ∑ e ∈ edges (3*r+1) r, x e :=
  ⟨58, by decide, point, point_feasible, point_beats_U⟩

end EmcK3LpTightness
