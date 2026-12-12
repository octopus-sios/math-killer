import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.DeriveFintype

/-!
# Coordinate directions and induced saturation

For the specific 53-point poset in the written proof:
* any saturated family separates the coordinates;
* consequently all saturated sizes tend to infinity;
* given the paper's sparse-family upper bound, the minimum-size
  coordinate-pair assertion fails.

This file handles the reduction, not the four-axis construction.
-/

namespace SaturationCoordinatePairs

open Finset

/-- Two forks of each orientation, each orientation with 2 and 8 leaves. -/
def arity (k : Fin 4) : ℕ := if k.val % 2 = 0 then 2 else 8

inductive Point where
  | iso (i : Fin 29)
  | center (k : Fin 4)
  | leaf (k : Fin 4) (i : Fin (arity k))
  deriving DecidableEq, Fintype

open Point

def edge : Point → Point → Prop
  | center k, leaf l _ => k = l ∧ k.val < 2
  | leaf k _, center l => k = l ∧ 2 ≤ k.val
  | _, _ => False

def rel (p q : Point) : Prop := p = q ∨ edge p q

private theorem edge_asymm {p q : Point} (h : edge p q) : ¬ edge q p := by
  cases p <;> cases q <;> simp only [edge] at h ⊢ <;> grind

private theorem edge_trans {p q r : Point} (h : edge p q) (e : edge q r) : edge p r := by
  cases q <;> cases p <;> cases r <;> simp only [edge] at h e <;> grind

instance : PartialOrder Point where
  le := rel
  le_refl _ := Or.inl rfl
  le_trans p q r hp hq := by
    rcases hp with rfl | hp
    · exact hq
    rcases hq with rfl | hq
    · exact Or.inr hp
    exact Or.inr (edge_trans hp hq)
  le_antisymm p q hp hq := by
    rcases hp with hp | hp
    · exact hp
    rcases hq with hq | hq
    · exact hq.symm
    exact False.elim (edge_asymm hp hq)

private theorem noGreatest (p : Point) : ∃ q : Point, ¬ q ≤ p := by
  change ∃ q, ¬rel q p
  cases p with
  | iso i =>
    exact ⟨center 0, by simp [rel, edge]⟩
  | center k =>
    exact ⟨iso 0, by simp [rel, edge]⟩
  | leaf k i =>
    exact ⟨iso 0, by simp [rel, edge]⟩

private theorem other (k : Fin 4) (i : Fin (arity k)) :
    ∃ j : Fin (arity k), j ≠ i := by
  have ha : 2 ≤ arity k := by unfold arity; split <;> omega
  by_cases h : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp [h] at this⟩
  exact ⟨⟨0, by omega⟩, fun e => h (congrArg Fin.val e.symm)⟩

private theorem twin {p q : Point} (h : edge p q) :
    ∃ w, ((p ≤ w ∧ ¬ q ≤ w) ∨ (w ≤ q ∧ ¬ w ≤ p)) ∧ w ≠ p ∧ w ≠ q := by
  change ∃ w, ((rel p w ∧ ¬ rel q w) ∨ (rel w q ∧ ¬ rel w p)) ∧ w ≠ p ∧ w ≠ q
  cases p <;> cases q <;> simp only [edge] at h <;> try contradiction
  · rename_i k l i
    obtain ⟨rfl, hk⟩ := h
    obtain ⟨j, hj⟩ := other k i
    exact ⟨leaf k j, by simp [rel, edge, hk, hj, Ne.symm hj]⟩
  · rename_i k i l
    obtain ⟨rfl, hk⟩ := h
    obtain ⟨j, hj⟩ := other k i
    exact ⟨leaf k j, by simp [rel, edge, hk, hj, Ne.symm hj]⟩

variable {n : ℕ}
abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def Contains (F : Family n) : Prop :=
  ∃ f : Point → Finset (Fin n), (∀ p, f p ∈ F) ∧
    ∀ p q, f p ⊆ f q ↔ p ≤ q

def Saturated (F : Family n) : Prop :=
  ¬Contains F ∧ ∀ X, X ∉ F → Contains (insert X F)

def Minimum (F : Family n) : Prop :=
  Saturated F ∧ ∀ G : Family n, Saturated G → F.card ≤ G.card

def Paired (F : Family n) (i : Fin n) : Prop :=
  ∃ A ∈ F, i ∉ A ∧ insert i A ∈ F

private theorem top_mem {F : Family n} (hs : Saturated F) : univ ∈ F := by
  by_contra ht
  obtain ⟨f, hf, he⟩ := hs.2 _ ht
  apply hs.1
  refine ⟨f, fun p => ?_, he⟩
  rcases mem_insert.mp (hf p) with e | h
  · obtain ⟨q, hq⟩ := noGreatest p
    exact False.elim (hq ((he q p).mp (by rw [e]; exact subset_univ _)))
  exact h

/-- Inserting a comparable twin cannot create the poset. -/
private theorem notTwin {F : Family n} (hs : Saturated F)
    {A X : Finset (Fin n)} (ha : A ∈ F) (hx : X ∉ F) (hsu : X ⊆ A)
    (hl : ∀ B ∈ F, B ≠ A → (B ⊆ X ↔ B ⊆ A))
    (hu : ∀ B ∈ F, X ⊆ B ↔ A ⊆ B) : False := by
  obtain ⟨f, hf, he⟩ := hs.2 X hx
  have inj : Function.Injective f := by
    intro p q eq
    exact le_antisymm ((he p q).mp (by rw [eq]))
      ((he q p).mp (by rw [eq]))
  have used : ∃ p, f p = X := by
    by_contra h
    exact hs.1 ⟨f, fun p => (mem_insert.mp (hf p)).resolve_left
      (fun e => h ⟨p, e⟩), he⟩
  obtain ⟨p, ep⟩ := used
  have mem : ∀ q, q ≠ p → f q ∈ F := fun q hq =>
    (mem_insert.mp (hf q)).resolve_left (fun e => hq (inj (e.trans ep.symm)))
  have skipA : ∀ q, q ≠ p → f q ≠ A := by
    intro q hq eq
    have pq : p ≤ q := (he p q).mp (by rw [ep, eq]; exact hsu)
    obtain ⟨w, hw, wp, wq⟩ := twin ((show rel p q from pq).resolve_left (Ne.symm hq))
    have wm := mem w wp
    rcases hw with ⟨h, hn⟩ | ⟨h, hn⟩
    · apply hn
      apply (he q w).mp
      rw [eq, ← hu _ wm, ← ep]
      exact (he p w).mpr h
    · apply hn
      apply (he w p).mp
      rw [ep, hl _ wm (fun e => wq (inj (e.trans eq.symm))), ← eq]
      exact (he w q).mpr h
  apply hs.1
  let g : Point → Finset (Fin n) := fun q => if q = p then A else f q
  have gp : g p = A := if_pos rfl
  have gq : ∀ q, q ≠ p → g q = f q := fun _ h => if_neg h
  refine ⟨g, ?_, ?_⟩
  · intro q
    by_cases h : q = p
    · rw [h, gp]; exact ha
    rw [gq q h]
    exact mem q h
  · intro q r
    by_cases eq : q = p
    · subst q
      by_cases er : r = p
      · subst r; simp
      rw [gp, gq r er, ← hu _ (mem r er), ← ep]
      exact he p r
    by_cases er : r = p
    · subst r
      rw [gq q eq, gp, ← hl _ (mem q eq) (skipA q eq), ← ep]
      exact he q p
    rw [gq q eq, gq r er]
    exact he q r

theorem distinguish {F : Family n} (hs : Saturated F) (i j : Fin n)
    (dup : ∀ B ∈ F, i ∈ B ↔ j ∈ B) : i = j := by
  by_contra hn
  have non : (F.filter (i ∈ ·)).Nonempty :=
    ⟨univ, mem_filter.mpr ⟨top_mem hs, mem_univ i⟩⟩
  obtain ⟨A, h, hmin⟩ := exists_min_image _ Finset.card non
  obtain ⟨ha, hi⟩ := mem_filter.mp h
  have hj := (dup A ha).mp hi
  have hx : A.erase i ∉ F := by
    intro ht
    exact notMem_erase i A ((dup _ ht).mpr (mem_erase.mpr ⟨Ne.symm hn, hj⟩))
  apply notTwin hs ha hx (erase_subset _ _)
  · intro B hb hba
    refine ⟨fun hsub => hsub.trans (erase_subset _ _), fun hsub => ?_⟩
    have ni : i ∉ B := by
      intro hi'
      have hle := hmin B (mem_filter.mpr ⟨hb, hi'⟩)
      exact hba (eq_of_subset_of_card_le hsub hle)
    intro x hxt
    exact mem_erase.mpr ⟨fun e => ni (e ▸ hxt), hsub hxt⟩
  · intro B hb
    refine ⟨fun hsub => ?_, fun hsub => (erase_subset _ _).trans hsub⟩
    have bi := (dup B hb).mpr (hsub (mem_erase.mpr ⟨Ne.symm hn, hj⟩))
    intro x hx'
    by_cases e : x = i
    · exact e.symm ▸ bi
    exact hsub (mem_erase.mpr ⟨e, hx'⟩)

theorem logBound {F : Family n} (hs : Saturated F) : n ≤ 2 ^ F.card := by
  have h : (univ : Finset (Fin n)).card ≤ F.powerset.card := by
    apply card_le_card_of_injOn (fun i => F.filter (i ∈ ·))
    · intro i _
      exact mem_powerset.mpr (filter_subset _ _)
    · intro i _ j _ eq
      apply distinguish hs
      intro B hb
      change F.filter (i ∈ ·) = F.filter (j ∈ ·) at eq
      have := congrArg (fun T => B ∈ T) eq
      simpa [hb] using this
  simpa using h

theorem diverges : ∀ b : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ F : Family n, Saturated F → b ≤ F.card := by
  intro b
  refine ⟨2 ^ b + 1, fun n hn F hs => ?_⟩
  by_contra! h
  have hle : n ≤ 2 ^ b := (logBound hs).trans (Nat.pow_le_pow_right (by decide) h.le)
  omega

private theorem countDirections (T : Finset (Fin n)) :
    ∀ F : Family n, F.Nonempty → (∀ i ∈ T, Paired F i) → T.card < F.card := by
  induction T using Finset.induction_on with
  | empty =>
    intro F h _
    simpa using card_pos.mpr h
  | @insert i T hi ih =>
    intro F hF hp
    let drop : Finset (Fin n) → Finset (Fin n) := fun A => A.erase i
    have hlt : (F.image drop).card < F.card := by
      obtain ⟨A, ha, hia, ha'⟩ := hp i (mem_insert_self _ _)
      refine lt_of_le_of_ne card_image_le ?_
      intro heq
      have inj := card_image_iff.mp heq
      have eq : insert i A = A := inj ha' ha (by simp [drop, hia])
      exact hia (eq ▸ mem_insert_self i A)
    have hsmall : T.card < (F.image drop).card := by
      apply ih _ (hF.image drop)
      intro j hj
      have hne : j ≠ i := fun e => hi (e ▸ hj)
      obtain ⟨A, ha, hja, ha'⟩ := hp j (mem_insert_of_mem hj)
      refine ⟨drop A, mem_image_of_mem _ ha, fun h => hja (mem_of_mem_erase h), ?_⟩
      have eq : drop (insert j A) = insert j (drop A) := by
        ext x
        by_cases hx : x = j
        · simp [drop, hx, hne]
        simp [drop, hx]
      rw [← eq]
      exact mem_image_of_mem _ ha'
    rw [card_insert_of_notMem hi]
    omega

theorem directionBound {F : Family n} (hs : Saturated F)
    (h : ∀ i, Paired F i) : n < F.card := by
  simpa using countDirections univ F ⟨univ, top_mem hs⟩ (fun i _ => h i)

def dim (m : ℕ) := 2 * 14 ^ 5 * m ^ 2
def bound (m : ℕ) := 8 * 14 ^ 3 * m + 2

/-- This hypothesis is the construction proved in the written argument. -/
def SparseConstruction : Prop :=
  ∀ m : ℕ, 128 < m → Nat.Coprime m 14 →
    ∃ F : Family (dim m), Saturated F ∧ F.card ≤ bound m

private theorem small {m : ℕ} (hm : 128 < m) : bound m ≤ dim m := by
  have hh : m ≤ m ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ (by omega)
  unfold bound dim
  omega

private theorem minExists {F : Family n} (hs : Saturated F) : ∃ G : Family n, Minimum G := by
  classical
  have hne : ((univ : Finset (Family n)).filter Saturated).Nonempty :=
    ⟨F, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
  obtain ⟨G, hg, hmin⟩ := exists_min_image _ Finset.card hne
  exact ⟨G, (mem_filter.mp hg).2, fun H hh => hmin H (mem_filter.mpr ⟨mem_univ _, hh⟩)⟩

theorem reduction (construction : SparseConstruction) (N : ℕ) :
    ∃ n ≥ N, (∃ F : Family n, Minimum F) ∧
      ∀ F : Family n, Minimum F → ∃ i, ¬ Paired F i := by
  let m := 1 + (N + 10) * 14
  have hm : 128 < m := by unfold m; omega
  have hc : Nat.Coprime m 14 := by simp [m]
  obtain ⟨G, hs, hb⟩ := construction m hm hc
  have hle := small hm
  have hn : N ≤ bound m := by unfold bound m; omega
  refine ⟨dim m, hn.trans hle, minExists hs, fun F hf => ?_⟩
  by_contra! h
  exact (Nat.not_lt_of_ge ((hf.2 _ hs).trans (hb.trans hle))) (directionBound hf.1 h)

end SaturationCoordinatePairs
