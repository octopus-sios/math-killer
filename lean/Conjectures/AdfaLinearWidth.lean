import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic

/-!
A width bound for finite languages (D. A. Spenner, arXiv:2612.05989, §5).
We use complete deterministic machines. Languages of factors may repeat;
a finset discards such repetitions. No minimality is required: take N to be
the index in the final theorem. Times in this file start at zero.
-/
namespace AdfaLinearWidth

open Finset
open scoped Classical
noncomputable section

variable {α Q : Type}

abbrev Lang (α : Type) := Set (List α)

structure Machine (α Q : Type) where
  start : Q
  step : Q → α → Q
  final : Q → Prop

def Machine.lang (A : Machine α Q) : Lang α :=
  {w | A.final (w.foldl A.step A.start)}

/-- L is recognized with strictly fewer than N states. -/
def Smaller (L : Lang α) (N : ℕ) :=
  ∃ (R : Type) (_ : Fintype R) (A : Machine α R), Fintype.card R < N ∧ L = A.lang

/-- An intersection representation by at most B smaller machines. -/
def WidthLE (L : Lang α) (N B : ℕ) :=
  ∃ S : Finset (Lang α), S.Nonempty ∧ S.card ≤ B ∧
    (∀ X ∈ S, Smaller X N) ∧ ∀ w, w ∈ L ↔ ∀ X ∈ S, w ∈ X

def word (a : ℕ → α) (t : ℕ) : List α := (List.range t).map a

@[simp] theorem word_len (a : ℕ → α) (t : ℕ) : (word a t).length = t := by
  simp [word]

theorem present [Nonempty α] (w : List α) : ∃ a : ℕ → α, word a w.length = w := by
  refine ⟨fun i => if h : i < w.length then w[i] else Classical.arbitrary _, ?_⟩
  apply List.ext_getElem <;> simp [word]
  exact fun _ h => dite_eq_left h

def Machine.run (A : Machine α Q) (a : ℕ → α) (i : ℕ) :=
  (word a i).foldl A.step A.start

variable {N B C n : ℕ} {a : ℕ → α} {L : Lang α}

@[simp] theorem run_zero (A : Machine α Q) (a : ℕ → α) : A.run a 0 = A.start := rfl

theorem run_next (A : Machine α Q) (a : ℕ → α) (i : ℕ) :
    A.run a (i+1) = A.step (A.run a i) (a i) := by
  simp [Machine.run, word, List.range_succ, List.foldl_append]

theorem segment (A : Machine α Q) {a b : ℕ → α} {i j t : ℕ}
    (h : A.run a i = A.run b j) (hab : ∀ k < t, a (i+k) = b (j+k)) :
    A.run a (i+t) = A.run b (j+t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, run_next, run_next,
      ih (fun k hk => hab k (by omega)), hab t (by omega)]

theorem restrict_states [Nonempty α] (A : Machine α Q) (S : Finset Q)
    (small : S.card < N) (hs : A.start ∈ S)
    (step : ∀ q ∈ S, ∀ c, A.step q c ∈ S) : Smaller A.lang N := by
  let D : Machine α S := ⟨⟨A.start, hs⟩, fun q c => ⟨_, step q.1 q.2 c⟩, fun q => A.final q⟩
  refine ⟨S, inferInstance, D, by simpa using small, ?_⟩
  ext w
  obtain ⟨a, h⟩ := present w
  rw [← h]
  change A.final (A.run a w.length) ↔ A.final (D.run a w.length).val
  have E (i) : (D.run a i).val = A.run a i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run_next, run_next]
      exact congrArg (fun q => A.step q (a i)) ih
  rw [E]

def Safe (L : Lang α) (N : ℕ) (A : Machine α Q) :=
  Smaller A.lang N ∧ ∀ a t, word a t ∈ L → A.final (A.run a t)

def Batch (L : Lang α) (N B : ℕ) (P : (ℕ → α) → ℕ → Prop) :=
  ∃ S : Finset (Lang α), S.card ≤ B ∧ (∀ X ∈ S, Smaller X N) ∧
    (∀ a t, word a t ∈ L → ∀ X ∈ S, word a t ∈ X) ∧
    ∀ a t, (∀ X ∈ S, word a t ∈ X) → P a t

variable {P R : (ℕ → α) → ℕ → Prop}

theorem Batch.many {I : Type} (s : Finset I) (A : I → Machine α Q)
    (size : s.card ≤ B) (ok : ∀ i ∈ s, Safe L N (A i))
    (use : ∀ a t, (∀ i ∈ s, (A i).final ((A i).run a t)) → P a t) :
    Batch L N B P := by
  refine ⟨s.image (fun i => (A i).lang), le_trans card_image_le size, ?_, ?_, ?_⟩
  · intro X h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact (ok i hi).1
  · intro a t ha X h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact (ok i hi).2 a t ha
  · intro a t h
    exact use a t fun i hi => h _ (mem_image_of_mem _ hi)

theorem Safe.one {A : Machine α Q} (h : Safe L N A) :
    Batch L N 1 (fun a t => A.final (A.run a t)) :=
  Batch.many ({()} : Finset Unit) (fun _ => A) (by simp) (fun _ _ => h)
    (fun _ _ hh => hh () (by simp))

theorem Batch.merge (h : Batch L N B P) (k : Batch L N C R) :
    Batch L N (B+C) (fun a t => P a t ∧ R a t) := by
  obtain ⟨s, hs, ss, as, rs⟩ := h
  obtain ⟨t, ht, st, at', rt⟩ := k
  refine ⟨s ∪ t, le_trans (card_union_le _ _) (Nat.add_le_add hs ht), ?_, ?_, ?_⟩
  · intro X hx
    exact (mem_union.mp hx).elim (ss X) (st X)
  · intro a i ha X hx
    exact (mem_union.mp hx).elim (as a i ha X) (at' a i ha X)
  · intro a i ha
    exact ⟨rs a i fun X hx => ha X (mem_union_left _ hx),
      rt a i fun X hx => ha X (mem_union_right _ hx)⟩

theorem Batch.weaken (h : Batch L N B P) (le : B ≤ C)
    (use : ∀ a t, P a t → R a t) : Batch L N C R := by
  obtain ⟨s, hs, ss, ha, hr⟩ := h
  exact ⟨s, le_trans hs le, ss, ha, fun a t h => use a t (hr a t h)⟩

theorem Batch.finish [Nonempty α] (h : Batch L N B (fun a t => word a t ∈ L))
    (a : ℕ → α) (t : ℕ) (bad : word a t ∉ L) : WidthLE L N B := by
  obtain ⟨s, hs, ss, ha, hr⟩ := h
  refine ⟨s, ?_, hs, ss, ?_⟩
  · by_contra he
    exact bad (hr a t fun X hx => (he ⟨X,hx⟩).elim)
  · intro w
    obtain ⟨b, hb⟩ := present w
    rw [← hb]
    exact ⟨ha b _, hr b _⟩

/-- Two visits during the first n+1 transitions of any smaller factor. -/
theorem repeat_run [Fintype Q] (A : Machine α Q) (h : Fintype.card Q < n+2)
    (a : ℕ → α) : ∃ i j, i < j ∧ j ≤ n+1 ∧ A.run a i = A.run a j := by
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n+2) => A.run a i.val) (by simpa using h)
  have := Fin.val_ne_of_ne hne
  by_cases hij : i.val < j.val
  · exact ⟨i,j,hij,by omega,he⟩
  · exact ⟨j,i,by omega,by omega,he.symm⟩

theorem unary_obstruction {B : ℕ} (hw : WidthLE L (n+2) B)
    (bound : ∀ a t, word a t ∈ L → t ≤ n) (c : α) :
    word (fun _ => c) n ∉ L := by
  let a := fun _ : ℕ => c
  obtain ⟨S, _, _, hs, hd⟩ := hw
  intro hc
  have P (X) (hx : X ∈ S) : word a (n+(n+1).factorial) ∈ X := by
    have acc : word a n ∈ X := (hd _).mp hc _ hx
    obtain ⟨Q, f, A, ha, rfl⟩ := hs X hx
    obtain ⟨i,j,hij,hj,e⟩ := repeat_run A ha a
    have period (k : ℕ) (hk : i ≤ k) : A.run a k = A.run a (k+(j-i)) := by
      have hh := segment A (t := k-i) e (fun _ _ => rfl)
      rwa [show i+(k-i) = k by omega, show j+(k-i) = k+(j-i) by omega] at hh
    have loop (r : ℕ) : A.run a (n+(j-i)*r) = A.run a n := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, ← period _ (by omega), ih]
    obtain ⟨r, hr⟩ := Nat.dvd_factorial (show 0 < j-i by omega) (show j-i ≤ n+1 by omega)
    change A.final (A.run a (n+(n+1).factorial))
    rw [hr, loop]
    exact acc
  have := bound a _ ((hd _).mpr P)
  have := Nat.factorial_pos (n+1)
  omega

structure Chain (α : Type) (n : ℕ) extends Machine α ℕ where
  init : start = 0
  rise : ∀ i c, min (i+1) (n+1) ≤ step i c
  cap : ∀ i c, step i c ≤ n+1
  live : ∀ i, final i → i ≤ n
  last : final n

namespace Chain

variable (A : Chain α n)

theorem ge_time (a : ℕ → α) (t : ℕ) :
    min t (n+1) ≤ A.run a t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [run_next]
    exact le_trans (by omega) (A.rise _ _)

theorem end_bound (a : ℕ → α) (t : ℕ) (h : word a t ∈ A.lang) :
    t ≤ n := by
  have := A.live _ (show A.final (A.run a t) from h)
  have := A.ge_time a t
  omega

/-- Zero-based: i is good for c when step i sends i to i+1. -/
def Hard (a : ℕ → α) (m : ℕ) :=
  n < m ∧ ∀ t < m, ∀ i < n, i ≤ t → n+t ≤ i+m → A.step i (a t) = i+1

theorem on_chain {m : ℕ} (h : A.Hard a m) (t : ℕ) (ht : t ≤ n) : A.run a t = t := by
  induction t with
  | zero => exact A.init
  | succ t ih =>
    rw [run_next, ih (by omega)]
    have := h.1
    exact h.2 t (by omega) t (by omega) le_rfl (by omega)

theorem march (D : Machine α ℕ) (a : ℕ → α) {j t b : ℕ}
    (h : b ≤ D.run a j) (hb : b ≤ n+1) (inc : ∀ q ≥ b, ∀ c, min (q+1) (n+1) ≤ D.step q c)
    (ht : j ≤ t) : min (b+(t-j)) (n+1) ≤ D.run a t := by
  induction t, ht using Nat.le_induction with
    | base => omega
    | succ t ht ih =>
      rw [run_next]
      exact le_trans (by omega) (inc _ (by omega) _)

/-- Spenner's dotted machine: delete i+1. -/
def dot (i : ℕ) : Machine α ℕ where
  start := 0
  step q c :=
    if q < i then if A.step q c = i+1 then i else A.step q c
    else if q = i then if A.step i c = i+1 then i else i+2
    else min (q+1) (n+1)
  final q := q ≤ n

theorem omitState [Nonempty α] (D : Machine α ℕ) (i : ℕ) (hi : i < n)
    (start : D.start = 0)
    (step : ∀ q ≤ n+1, q ≠ i+1 → ∀ c, D.step q c ≤ n+1 ∧ D.step q c ≠ i+1) :
    Smaller D.lang (n+2) := by
  apply restrict_states D ((range (n+2)).erase (i+1))
  · simpa using card_erase_lt_of_mem (show i+1 ∈ range (n+2) by simp; omega)
  · simp [start]
  · intro q hq c
    simp only [mem_erase, mem_range] at hq ⊢
    have := step q (by omega) hq.1 c
    omega

theorem dot_safe [Nonempty α] (i : ℕ) (hi : i < n) :
    Safe A.lang (n+2) (A.dot i) := by
  constructor
  · refine omitState _ i hi rfl ?_
    intro q hq hn c
    have := A.cap q c
    simp only [dot]
    split_ifs <;> omega
  · intro a t ha
    have inv (k) : (A.dot i).run a k ≤ A.run a k ∧
        ((A.dot i).run a k < i → (A.dot i).run a k = A.run a k) := by
      induction k with
      | zero => simp [dot, A.init]
      | succ k ih =>
        rw [run_next, run_next]
        generalize (A.dot i).run a k = p at *
        generalize A.toMachine.run a k = q at *
        have hr := A.rise q (a k)
        change (if p < i then if A.step p (a k) = i+1 then i else A.step p (a k)
                else if p = i then if A.step i (a k) = i+1 then i else i+2
                else min (p+1) (n+1)) ≤ A.step q (a k) ∧ _
        by_cases hp : p < i
        · have := ih.2 hp
          subst q
          simp only [dot, ite_eq_left hp]
          split <;> omega
        · simp only [dot, ite_eq_right hp]
          by_cases hq : q = i
          · subst q
            split_ifs <;> omega
          · split_ifs <;> omega
    exact le_trans (inv t).1 (A.live _ ha)

theorem dot_high (a : ℕ → α) (i : ℕ) (hi : i < n)
    (j : ℕ) (hj : i+2 ≤ (A.dot i).run a j) (m : ℕ)
    (hm : j ≤ m) (len : n+1+j ≤ i+2+m) : n < (A.dot i).run a m := by
  have := march (n := n) (A.dot i) a hj (by omega) (by
    intro q hq c
    simp [dot, show ¬ q < i by omega, show q ≠ i by omega]) hm
  omega

theorem dot_hard (a : ℕ → α) (m : ℕ) (hm : n < m)
    (hd : ∀ i < n, (A.dot i).run a m ≤ n) : A.Hard a m := by
  refine ⟨hm, ?_⟩
  intro t ht i hi hit hlen
  by_contra hb
  have pre (k : ℕ) : min i k ≤ (A.dot i).run a k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [run_next]
      generalize (A.dot i).run a k = p at *
      have := A.rise p (a k)
      simp only [dot]
      split_ifs <;> omega
  apply (not_lt.mpr (hd i hi))
  apply A.dot_high a i hi (t+1) _ m (by omega) (by omega)
  have := pre t
  rw [run_next]
  generalize (A.dot i).run a t = p at *
  simp only [dot]
  split_ifs <;> omega

theorem dot_short (a : ℕ → α) (m : ℕ) (hm : m ≤ n)
    (hd : ∀ i < n, (A.dot i).run a m ≤ n) : A.run a m ≤ n := by
  by_contra hb
  have hex : ∃ t, n+1+t ≤ A.run a t + m := ⟨m, by omega⟩
  obtain ⟨u, hu, hu', hmin⟩ : ∃ u, u+1 ≤ m ∧ n+1+(u+1) ≤ A.run a (u+1) + m ∧
      ∀ k ≤ u, A.run a k + m < n+1+k := by
    have hh := Nat.find_spec hex
    have hle := Nat.find_min' hex (m := m) (by omega)
    have hn : Nat.find hex ≠ 0 := by
      intro he
      rw [he, run_zero, A.init] at hh
      omega
    refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
    · rwa [Nat.sub_add_cancel (by omega)]
    · intro k hk
      exact lt_of_not_ge (Nat.find_min hex (by omega))
  let i := n+u-m
  have hi : i < n := by unfold i; omega
  have hs (k : ℕ) (hk : k ≤ u) : (A.dot i).run a k = A.run a k := by
    induction k with
    | zero => exact A.init.symm
    | succ k ih =>
      have h1 := hmin k (by omega)
      have h2 := hmin (k+1) hk
      rw [run_next] at h2
      rw [run_next, run_next, ih (by omega)]
      simp only [dot, ite_eq_left (show A.run a k < i by unfold i; omega),
        ite_eq_right (show A.step (A.run a k) (a k) ≠ i+1 by unfold i; omega)]
  apply (not_lt.mpr (hd i hi))
  apply A.dot_high a i hi (u+1) _ m hu (by unfold i; omega)
  rw [run_next, hs u le_rfl]
  rw [run_next] at hu'
  have := hmin u le_rfl
  have high : i+2 ≤ A.step (A.run a u) (a u) := by unfold i; omega
  have low : A.run a u ≤ i := by unfold i; omega
  by_cases he : A.run a u = i
  · rw [he] at high ⊢
    simp [dot, show A.step i (a u) ≠ i+1 by omega]
  · simp only [dot]
    split_ifs <;> omega

theorem dotted [Nonempty α] :
    Batch A.lang (n+2) n (fun a m => A.run a m ≤ n ∨ A.Hard a m) := by
  refine Batch.many (range n) A.dot (by simp) (fun i hi => A.dot_safe i (mem_range.mp hi)) ?_
  intro a m hd
  rcases Nat.lt_or_ge n m with hm | hm
  · exact Or.inr (A.dot_hard a m hm fun i hi => hd i (mem_range.mpr hi))
  · exact Or.inl (A.dot_short a m hm fun i hi => hd i (mem_range.mpr hi))

/-! The all-live-states-accept case. -/

def Crossing (j : ℕ) :=
  ∀ c, A.step j c = j+1 → ∃ b < j, j+1 ≤ A.step b c

theorem crossing [Nonempty α] {B : ℕ} (hw : WidthLE A.lang (n+2) B)
    (pos : 0 < n) (yes : ∀ i ≤ n, A.final i) : ∃ j < n, A.Crossing j := by
  by_contra he
  have pick (i : ℕ) : ∃ c, i < n → A.step i c = i+1 ∧ ∀ b < i, A.step b c ≤ i := by
    by_cases hi : i < n
    · have hnot : ¬ A.Crossing i := fun hi' => he ⟨i, hi, hi'⟩
      unfold Crossing at hnot
      push Not at hnot
      obtain ⟨c,hc,hle⟩ := hnot
      exact ⟨c,fun _ => ⟨hc,fun b hb => Nat.le_of_lt_succ (hle b hb)⟩⟩
    · exact ⟨Classical.arbitrary _,fun h => (hi h).elim⟩
  choose c hc using pick
  let a := fun k => c (min k (n-1))
  have ok (k) (hk : k < n) : A.step k (a k) = k+1 ∧ ∀ b < k, A.step b (a k) ≤ k := by
    simpa [a, min_eq_left (show k ≤ n-1 by omega)] using hc k hk
  have hn : word a (n+1) ∉ A.lang := fun h => (Nat.not_succ_le_self n) (A.end_bound a _ h)
  obtain ⟨S,_,_,hs,hd⟩ := hw
  apply hn
  apply (hd _).mpr
  intro X hx
  obtain ⟨Q,f,D,sz,rfl⟩ := hs _ hx
  obtain ⟨i,j,hij,hj,e⟩ := repeat_run D sz a
  let b := fun k => if k < i then a k else a (j+(k-i))
  have same {R : Type} (M : Machine α R) : M.run b i = M.run a i := by
    simpa using segment M (a := b) (b := a) (i := 0) (j := 0) (t := i) rfl
      (fun k hk => by simp [b, hk])
  have pre (k : ℕ) (hk : k ≤ n) : A.run a k = k := by
    induction k with
    | zero => exact A.init
    | succ k ih => rw [run_next, ih (by omega), (ok k hk).1]
  have low (t : ℕ) (ht : j+t ≤ n+1) :
      A.run b (i+t) < j+t := by
    induction t with
    | zero => simpa [same, pre i (by omega)] using hij
    | succ t ih =>
      have lt := ih (by omega)
      rw [← Nat.add_assoc, run_next]
      have hbt : b (i+t) = a (j+t) := by simp [b]
      rw [hbt]
      by_cases hk : j+t < n
      · have := (ok _ hk).2 _ lt
        omega
      · have ht' : j+t = n := by omega
        have ha : a (j+t) = a (n-1) := by simp [a,ht']
        rw [ha]
        rcases Nat.lt_or_ge (A.run b (i+t)) (n-1) with hl | hl
        · have := (ok (n-1) (by omega)).2 _ hl
          omega
        · rw [show A.run b (i+t) = n-1 by omega, (ok (n-1) (by omega)).1]
          omega
  have hacc : word b (i+(n+1-j)) ∈ A.lang :=
    yes (A.run b _) (by have := low (n+1-j) (by omega); omega)
  have heq := segment D (t := n+1-j) ((same D).trans e) (fun k _ => by simp [b])
  rw [Nat.add_sub_of_le hj] at heq
  change D.final (D.run a (n+1))
  rw [← heq]
  exact (hd _).mp hacc _ hx

/-- A cycle on b,...,j-1; success at b skips deleted state j. -/
def cycleTest (j b : ℕ) : Machine α ℕ where
  start := 0
  step q c :=
    if q < b then if A.step q c = j then b else A.step q c
    else if j ≤ q then min (q+1) (n+1)
    else if q = b ∧ j+1 ≤ A.step b c then j+1
    else if q+1 = j then b else q+1
  final q := q ≤ n

theorem cycle_safe [Nonempty α] {j b : ℕ} (hj : j < n) (hb : b < j) :
    Safe A.lang (n+2) (A.cycleTest j b) := by
  constructor
  · apply omitState _ (j-1) (by omega : j-1 < n) rfl
    intro q hq hn c
    have := A.cap q c
    simp only [cycleTest]
    split_ifs <;> omega
  · intro a t ha
    let I := fun p q : ℕ => p ≤ q ∧ (p < b → p = q) ∧ (p = b → q = b ∨ j ≤ q)
    have inv (k) : I ((A.cycleTest j b).run a k) (A.run a k) := by
      induction k with
      | zero => simp [I,cycleTest,A.init]; omega
      | succ k ih =>
        rw [run_next, run_next]
        generalize (A.cycleTest j b).run a k = p at *
        generalize A.toMachine.run a k = q at *
        have hr := A.rise q (a k)
        unfold I at *
        by_cases hp : p < b
        · have := ih.2.1 hp
          subst q
          simp only [cycleTest, ite_eq_left hp]
          split <;> omega
        · simp only [cycleTest, ite_eq_right hp]
          by_cases hq : q = b
          · subst q
            split_ifs <;> omega
          · split_ifs <;> omega
    exact le_trans (inv t).1 (A.live _ ha)

theorem cycle_kill {j b m : ℕ} (hj : j < n) (hb : b < j) (h : A.Hard a m)
    (jump : j+1 ≤ A.step b (a j)) : n < (A.cycleTest j b).run a m := by
  have hm := h.1
  have pre (k : ℕ) (hk : k < j) : (A.cycleTest j b).run a k = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [run_next, ih (by omega)]
      have good := h.2 k (by omega) k (by omega) le_rfl (by omega)
      have no : ¬(k = b ∧ j+1 ≤ A.step b (a k)) := by
        rintro ⟨rfl,hb'⟩
        omega
      simp only [cycleTest, good, ite_eq_right no]
      split_ifs <;> omega
  have back : (A.cycleTest j b).run a j = b := by
    conv => lhs; arg 3; rw [← Nat.sub_add_cancel (show 1 ≤ j by omega)]
    rw [run_next, pre _ (by omega)]
    have good := h.2 (j-1) (by omega) (j-1) (by omega) le_rfl (by omega)
    have no : ¬(j-1 = b ∧ j+1 ≤ A.step b (a (j-1))) := by
      rintro ⟨he,hb'⟩
      rw [← he] at hb'
      omega
    simp only [cycleTest, ite_eq_right no]
    split_ifs <;> omega
  have hit : j+1 ≤ (A.cycleTest j b).run a (j+1) := by
    rw [run_next, back]
    simp [cycleTest, Nat.not_le.mpr hb, jump]
  have := march (n := n) (A.cycleTest j b) a hit (by omega) (by
    intro q hq c
    simp [cycleTest, show ¬ q < b by omega, show j ≤ q by omega]) (show j+1 ≤ m by omega)
  omega

theorem cycles [Nonempty α] {j : ℕ} (hj : j < n) (hc : A.Crossing j) :
    Batch A.lang (n+2) n (fun a m => ¬ A.Hard a m) := by
  refine Batch.many (range j) (A.cycleTest j) (by simp; omega)
    (fun _ hb => A.cycle_safe hj (mem_range.mp hb)) ?_
  intro a m hd h
  have := h.1
  obtain ⟨b,hb,hc'⟩ := hc (a j) (h.2 j (by omega) j hj le_rfl (by omega))
  exact not_lt.mpr (hd b (mem_range.mpr hb)) (A.cycle_kill hj hb h hc')

/-! The one-gate construction. f counts steps starting at one. -/

variable (f : α → ℕ)

def LastBad : Prop := ∀ c, 0 < f c ∧ f c ≤ n ∧ A.step (f c - 1) c ≠ f c ∧
  ∀ i < n, f c ≤ i → A.step i c = i+1

theorem bad_exists {B : ℕ} (hw : WidthLE A.lang (n+2) B) :
    ∃ f, A.LastBad f := by
  let bad := fun c i => A.step i c ≠ i+1
  have hex (c : α) : ∃ i < n, bad c i := by
    by_contra hb
    have hu (i : ℕ) (hi : i ≤ n) : A.run (fun _ => c) i = i := by
      induction i with
      | zero => exact A.init
      | succ i ih =>
        rw [run_next, ih (by omega)]
        by_contra he
        exact hb ⟨i,hi,he⟩
    apply unary_obstruction hw A.end_bound c
    change A.final (A.run _ n)
    rw [hu n le_rfl]
    exact A.last
  let p := fun c i => i < n ∧ bad c i
  refine ⟨fun c => Nat.findGreatest (p c) n + 1, ?_⟩
  intro c
  obtain ⟨i,hi,hb⟩ := hex c
  have hs := Nat.findGreatest_spec (P := p c) (Nat.le_of_lt hi) ⟨hi,hb⟩
  refine ⟨Nat.succ_pos _,hs.1,hs.2,?_⟩
  intro j hj hle
  by_contra he
  exact Nat.not_lt_of_le (Nat.le_findGreatest (P := p c) (Nat.le_of_lt hj) ⟨hj,he⟩) hle

variable {f} {m d : ℕ}

theorem late (hf : A.LastBad f) (h : A.Hard a m) {y : ℕ} (hy : y < m)
    (ht : f (a (m-1-y)) ≤ m-y) : f (a (m-1-y)) + y < n := by
  have hs := hf (a (m-1-y))
  by_contra hb
  have he := h.2 (m-1-y) (by omega) (f (a (m-1-y))-1) (by omega) (by omega) (by omega)
  exact hs.2.2.1 (by rwa [Nat.sub_add_cancel hs.1] at he)

/-- Wait at k for a letter whose last bad step lies in [lo,k].
On an advance at n, reset to d-r. -/
def gate (f : α → ℕ) (d k lo r : ℕ) : Machine α ℕ where
  start := 0
  step q c :=
    if q < d then min n (A.step q c)
    else if q = k ∧ ¬(lo ≤ f c ∧ f c ≤ k) then q
    else if q = n then d-r else q+1
  final q := q ≠ d

theorem gate_safe [Nonempty α] (hd : d < n) (no : ¬ A.final d) (f : α → ℕ)
    (k lo r : ℕ) (hk : d < k) : Safe A.lang (n+2) (A.gate f d k lo r) := by
  constructor
  · apply restrict_states _ (range (n+1)) (by simp) (by simp [gate])
    intro q hq c
    rw [mem_range] at hq ⊢
    simp only [gate]
    split_ifs <;> omega
  · intro a t ha
    let I := fun p q : ℕ => q ≤ n → p = q ∨ (d < p ∧ p ≤ q)
    have inv (u) : I ((A.gate f d k lo r).run a u) (A.run a u) := by
      induction u with
      | zero => simp [I,gate,A.init]
      | succ u ih =>
        rw [run_next, run_next]
        generalize (A.gate f d k lo r).run a u = p at *
        generalize A.toMachine.run a u = q at *
        have hr := A.rise q (a u)
        intro hq
        have h := ih (by omega)
        by_cases hp : p < d
        · have : p = q := by omega
          subst p
          simp only [gate, ite_eq_left hp]
          omega
        · simp only [gate, ite_eq_right hp]
          split_ifs <;> omega
    have eq := inv t (A.live _ ha)
    intro he
    have : A.run a t = d := by omega
    apply no
    rw [← this]
    exact ha

/-- Gate reached after k letters, held until T letters remain after the
release, then reset with exactly r letters left. -/
theorem gate_kill (hd : d < n) (hf : A.LastBad f) (h : A.Hard a m)
    {k lo T r : ℕ} (hk : d < k) (kn : k ≤ n) (kt : k+T < m)
    (timing : r+n = T+k) (rd : r ≤ d)
    (wait : ∀ i, k ≤ i → i < m-1-T → ¬(lo ≤ f (a i) ∧ f (a i) ≤ k))
    (pass : lo ≤ f (a (m-1-T)) ∧ f (a (m-1-T)) ≤ k)
    (tail : ∀ y < r, f (a (m-1-y))+y < d) :
    (A.gate f d k lo r).run a m = d := by
  let D := A.gate f d k lo r
  have hm := h.1
  have pre (i) (hi : i ≤ k) : D.run a i = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run_next, ih (by omega)]
      have good := h.2 i (by omega) i (by omega) le_rfl (by omega)
      simp only [D,gate,good]
      split_ifs <;> omega
  let u := m-1-T
  have hu : k ≤ u := by unfold u; omega
  have hold (i) (hi : k ≤ i) (hi' : i ≤ u) : D.run a i = k := by
    induction i, hi using Nat.le_induction with
    | base => exact pre k le_rfl
    | succ i hi ih =>
      rw [run_next, ih (by omega)]
      simp [D,gate, Nat.not_lt.mpr hk.le, wait i hi hi']
  have go (s) (hs : k+s ≤ n) : D.run a (u+s) = k+s := by
    induction s with
    | zero => exact hold u hu le_rfl
    | succ s ih =>
      rw [← Nat.add_assoc, run_next, ih (by omega)]
      have no : ¬ (k+s = k ∧ ¬(lo ≤ f (a (u+s)) ∧ f (a (u+s)) ≤ k)) := by
        rintro ⟨he,hb⟩
        rw [show s = 0 by omega] at hb
        exact hb pass
      simp only [D,gate,ite_eq_right no]
      split_ifs <;> omega
  have reset : D.run a (m-r) = d-r := by
    rw [show m-r = u+(n-k)+1 by unfold u; omega, run_next, go _ (by omega),
      Nat.add_sub_of_le kn]
    have no : ¬ (n = k ∧ ¬(lo ≤ f (a (u+(n-k))) ∧ f (a (u+(n-k))) ≤ k)) := by
      rintro ⟨he,hb⟩
      rw [he,Nat.sub_self] at hb
      exact hb pass
    simp only [D,gate,ite_eq_right (Nat.not_lt.mpr hd.le),ite_eq_right no,ite_true]
  have finish (s) (hs : s ≤ r) : D.run a (m-r+s) = d-r+s := by
    induction s with
    | zero => exact reset
    | succ s ih =>
      rw [← Nat.add_assoc, run_next, ih (by omega)]
      have last := tail (r-1-s) (by omega)
      rw [show m-1-(r-1-s) = m-r+s by omega] at last
      have good := (hf _).2.2.2 (d-r+s) (by omega) (by omega : f (a (m-r+s)) ≤ _)
      simp [D,gate, show d-r+s < d by omega, good, Nat.add_assoc]; omega
  simpa [Nat.sub_add_cancel rd,Nat.sub_add_cancel (by omega : r ≤ m)] using finish r le_rfl

def test (f : α → ℕ) (d : ℕ) (z : Option α × ℕ) : Machine α ℕ :=
  match z.1 with
  | none => A.gate f d n 0 z.2
  | some c => A.gate f d (max (d+1) (n-z.2)) (f c) (z.2+max (d+1) (n-z.2)-n)

theorem gate_choice (hd : d < n) (hf : A.LastBad f) (h : A.Hard a m) :
    ∃ c : Option α, ∃ T < n, (A.test f d (c,T)).run a m = d := by
  let E := m-1-n
  have hm := h.1
  have he : E+n+1 = m := by unfold E; omega
  have hx : ∃ y, y = E ∨ d ≤ f (a (m-1-y))+y := ⟨E,Or.inl rfl⟩
  let x := Nat.find hx
  have hxe : x ≤ E := Nat.find_min' hx (Or.inl rfl)
  have tail (y) (hy : y < x) : f (a (m-1-y))+y < d :=
    Nat.lt_of_not_ge fun h' => Nat.find_min hx hy (Or.inr h')
  have hxd : x ≤ d := by
    by_contra hb
    have := tail d (by omega)
    omega
  by_cases eq : x = E
  · refine ⟨none,E,by omega,?_⟩
    change (A.gate f d n 0 E).run a m = d
    exact A.gate_kill hd hf h (T := E) hd le_rfl (by omega) rfl (by omega)
      (by intros; omega) ⟨Nat.zero_le _,(hf _).2.1⟩ (by rwa [eq] at tail)
  let c := a (m-1-x)
  have fx : d ≤ f c + x := (Nat.find_spec hx).resolve_left eq
  let P := fun y => d+2+y ≤ m ∧ f c ≤ f (a (m-1-y)) ∧ f (a (m-1-y))+y < n
  have px : P x := by
    exact ⟨by omega,le_rfl,A.late hf h (by omega) (by have := (hf c).2.1; unfold c at this; omega)⟩
  let T := Nat.findGreatest P n
  have ht : P T := Nat.findGreatest_spec (by omega : x ≤ n) px
  unfold P at ht
  let k := max (d+1) (n-T)
  let r := T+k-n
  refine ⟨some c,T,by omega,?_⟩
  change (A.gate f d k (f c) r).run a m = d
  have k1 : d < k := by unfold k; omega
  have k2 : k ≤ n := by unfold k; omega
  have rk : r+n = T+k := by unfold r k; omega
  have rx : r ≤ x := by unfold r k; omega
  apply A.gate_kill hd hf h (T := T) k1 k2 (by unfold k; omega) rk (by omega) _
    ⟨ht.2.1,by unfold k; omega⟩ (fun y hy => tail y (by omega))
  intro i hi hi' hp
  let y := m-1-i
  have ey : m-1-y = i := by unfold y; omega
  have ly := A.late hf h (y := y) (by unfold y; omega)
    (by rw [ey]; unfold y; omega)
  have py : P y := ⟨by unfold y; omega,by rw [ey]; exact hp.1,ly⟩
  have le : y ≤ T := Nat.le_findGreatest (by omega : y ≤ n) py
  unfold y at le
  omega

theorem gates [Nonempty α] [Fintype α] (hd : d < n) (no : ¬ A.final d)
    (hf : A.LastBad f) :
    Batch A.lang (n+2) ((Fintype.card α + 1)*n) (fun a m => ¬ A.Hard a m) := by
  refine Batch.many ((univ : Finset (Option α)) ×ˢ range n) (A.test f d) (by simp) ?_ ?_
  · rintro ⟨_|c,T⟩ _
    · exact A.gate_safe hd no f _ _ _ hd
    · exact A.gate_safe hd no f _ _ _ (by omega)
  · intro a m ht h
    obtain ⟨c,T,hT,kill⟩ := A.gate_choice hd hf h
    have := ht (c,T) (by simp [hT])
    rw [kill] at this
    cases c <;> exact this rfl

theorem clip [Nonempty α] :
    Batch A.lang (n+2) 1 (fun a t => A.run a t ≤ n → word a t ∈ A.lang) := by
  let D : Machine α ℕ := ⟨0,fun q c => min n (A.step q c),A.final⟩
  have eq (a : ℕ → α) (t : ℕ) (ht : A.run a t ≤ n) : D.run a t = A.run a t := by
    induction t with
    | zero => exact A.init.symm
    | succ t ih =>
      rw [run_next] at ht
      have := A.rise (A.run a t) (a t)
      rw [run_next,run_next,ih (by omega)]
      exact min_eq_right ht
  have safe : Safe A.lang (n+2) D := by
    constructor
    · exact restrict_states _ (range (n+1)) (by simp) (by simp [D])
        (by intros; simp [D])
    · intro a t ha
      rw [eq a t (A.live _ ha)]
      exact ha
  apply safe.one.weaken le_rfl
  intro a t h ht
  rw [eq a t ht] at h
  exact h

theorem linear [Nonempty α] [Fintype α] {B : ℕ} (hw : WidthLE A.lang (n+2) B) :
    WidthLE A.lang (n+2) ((Fintype.card α + 3)*(n+2)) := by
  obtain ⟨f,hf⟩ := A.bad_exists hw
  let a := fun _ : ℕ => Classical.arbitrary α
  have pos : 0 < n := lt_of_lt_of_le (hf (a 0)).1 (hf (a 0)).2.1
  have other : Batch A.lang (n+2) ((Fintype.card α+1)*n) (fun b m => ¬ A.Hard b m) := by
    by_cases h : ∀ i ≤ n, A.final i
    · obtain ⟨j,hj,hc⟩ := A.crossing hw pos h
      apply (A.cycles hj hc).weaken _ (by intros; assumption)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · push Not at h
      obtain ⟨d,hd,no⟩ := h
      have hn : d ≠ n := by rintro rfl; exact no A.last
      exact A.gates (by omega : d < n) no hf
  apply Batch.finish _ a (n+1) (fun h => Nat.not_succ_le_self n (A.end_bound a _ h))
  apply ((A.clip.merge A.dotted).merge other).weaken
  · simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul]
    omega
  · rintro b t ⟨⟨hc,hl⟩,hh⟩
    exact hc (hl.resolve_right hh)

end Chain

/-! Passing from an arbitrary complete DFA to the chain case.
The rank of a reachable live state is the longest time at which it is reached. -/
namespace Machine

variable (A : Machine α Q)

def Live (q : Q) : Prop := ∃ w : List α, A.final (w.foldl A.step q)

theorem final_live {q : Q} (h : A.final q) : A.Live q := ⟨[],h⟩

theorem prev_live {q : Q} {c : α} (h : A.Live (A.step q c)) : A.Live q := by
  obtain ⟨w,hw⟩ := h
  exact ⟨c::w,hw⟩

theorem live_before (a : ℕ → α) {i j : ℕ} (h : A.Live (A.run a j)) (le : i ≤ j) :
    A.Live (A.run a i) := by
  induction j, le using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    rw [run_next] at h
    exact ih (A.prev_live h)

def Level (q : Q) (i : ℕ) := ∃ w : List α, w.length = i ∧ w.foldl A.step A.start = q

def rank (n : ℕ) (q : Q) := Nat.findGreatest (A.Level q) n

variable {A} (bound : ∀ w ∈ A.lang, List.length w ≤ n)

include bound in
theorem level_le {q : Q} {i : ℕ} (l : A.Live q) (e : A.Level q i) : i ≤ n := by
  obtain ⟨w,rfl,rfl⟩ := e
  obtain ⟨v,hv⟩ := l
  have hh : w ++ v ∈ A.lang := by
    change A.final ((w ++ v).foldl A.step A.start)
    rwa [List.foldl_append]
  have := bound _ hh
  rw [List.length_append] at this
  omega

include bound in
theorem level_run (a : ℕ → α) {i : ℕ} (l : A.Live (A.run a i)) :
    i ≤ A.rank n (A.run a i) ∧ A.Level (A.run a i) (A.rank n (A.run a i)) := by
  have e : A.Level (A.run a i) i := ⟨word a i, word_len _ _,rfl⟩
  have h := level_le bound l e
  exact ⟨Nat.le_findGreatest h e,Nat.findGreatest_spec h e⟩

include bound in
theorem rank_edge (a : ℕ → α) (i : ℕ) (c : α) (l : A.Live (A.step (A.run a i) c)) :
    A.rank n (A.run a i) < A.rank n (A.step (A.run a i) c) := by
  obtain ⟨w,hw,eq⟩ := (level_run bound a (A.prev_live l)).2
  have e : A.Level (A.step (A.run a i) c) (A.rank n (A.run a i)+1) := by
    refine ⟨w ++ [c],by simp [hw],?_⟩
    simp [List.foldl_append,eq]
  exact Nat.le_findGreatest (level_le bound l e) e

include bound in
theorem rank_segment (a : ℕ → α) {j : ℕ} (l : A.Live (A.run a j)) (i : ℕ) (hi : i ≤ j) :
    A.rank n (A.run a i) + (j-i) ≤ A.rank n (A.run a j) := by
  induction j, hi using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have := ih (A.live_before a l (by omega))
    rw [run_next] at l ⊢
    have := rank_edge bound a j (a j) l
    omega

theorem rank_cap (A : Machine α Q) (q : Q) : A.rank n q ≤ n := Nat.findGreatest_le _

variable {b : ℕ → α} (peak : word b n ∈ A.lang)

include bound peak in
theorem rank_peak (i : ℕ) (hi : i ≤ n) : A.rank n (A.run b i) = i := by
  have l := A.final_live (q := A.run b n) peak
  have := rank_segment bound b l i hi
  have := (level_run bound b (A.live_before b l hi)).1
  have := A.rank_cap (n := n) (A.run b n)
  omega

def path (A : Machine α Q) (b : ℕ → α) (n : ℕ) := (range (n+1)).image (A.run b)

include bound peak in
theorem path_size : (A.path b n).card = n+1 := by
  unfold path
  rw [card_image_of_injOn,card_range]
  intro i hi j hj he
  rw [← rank_peak bound peak i (Nat.le_of_lt_succ (mem_range.mp hi)),
    ← rank_peak bound peak j (Nat.le_of_lt_succ (mem_range.mp hj)), he]

include peak in
theorem path_live {q : Q} (h : q ∈ A.path b n) : A.Live q := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact A.live_before b (j := n) (A.final_live peak) (Nat.le_of_lt_succ (mem_range.mp hi))

include bound in
theorem dead (a : ℕ → α) : ¬ A.Live (A.run a (n+1)) := by
  intro l
  have := (level_run bound a l).1
  have := A.rank_cap (n := n) (A.run a (n+1))
  omega

def code (A : Machine α Q) (n : ℕ) (q : Q) := if A.Live q then A.rank n q else n+1

include bound peak in
theorem collapse [Nonempty α] (covers : ∀ q, A.Live q → q ∈ A.path b n) :
    ∃ D : Chain α n, D.lang = A.lang := by
  let δ := fun (i : ℕ) (c : α) =>
    if i ≤ n then A.code n (A.step (A.run b i) c) else n+1
  let D : Chain α n :=
    { start := 0
      step := δ
      final := fun i => i ≤ n ∧ A.final (A.run b i)
      init := rfl
      rise := by
        intro i c
        simp only [δ,code]
        split_ifs with h l
        · exact le_trans (min_le_left _ _) (by
            have := rank_edge bound b i c l
            rwa [rank_peak bound peak i h] at this)
        all_goals exact min_le_right _ _
      cap := by
        intro i c
        have := A.rank_cap (n := n) (A.step (A.run b i) c)
        simp only [δ,code]
        split_ifs <;> omega
      live := fun _ h => h.1
      last := ⟨le_rfl,peak⟩ }
  have repr (q : Q) (l : A.Live q) : A.run b (A.rank n q) = q := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (covers q l)
    rw [rank_peak bound peak i (Nat.le_of_lt_succ (mem_range.mp hi))]
  refine ⟨D,?_⟩
  ext w
  obtain ⟨a,ha⟩ := present w
  have eq (i) : D.run a i = A.code n (A.run a i) := by
    induction i with
    | zero =>
      have l : A.Live A.start := A.live_before b (i := 0) (j := n) (A.final_live peak) (by omega)
      exact (show A.code n A.start = 0 by
        simp only [code,ite_eq_left l]; exact rank_peak bound peak 0 (by omega)).symm
    | succ i ih =>
      rw [run_next,run_next,ih]
      change δ _ _ = _
      by_cases h : A.Live (A.run a i)
      · simp only [δ,code,ite_eq_left h,ite_eq_left (A.rank_cap (n := n) _),repr _ h]
      · have no : ¬ A.Live (A.step (A.run a i) (a i)) := fun l => h (A.prev_live l)
        simp [δ,code,h,no]
  rw [← ha]
  change D.run a w.length ≤ n ∧ A.final (A.run b (D.run a w.length)) ↔ A.final (A.run a w.length)
  rw [eq]
  by_cases h : A.Live (A.run a w.length)
  · simp [code,h,A.rank_cap (n := n),repr _ h]
  · simp [code,h, show ¬ A.final (A.run a w.length) from fun l => h (A.final_live l)]

/-! In the nonlinear case one extra length test suffices to allow
deletion of two states at a time, with an accepting trap. -/

variable (A)

def avoid (u v : Q) : Machine α (Option Q) where
  start := if A.start = u ∨ A.start = v then none else some A.start
  step p c := match p with
    | none => none
    | some q => if A.step q c = u ∨ A.step q c = v then none else some (A.step q c)
  final p := match p with
    | none => True
    | some q => A.final q

theorem avoid_run (u v : Q) (a : ℕ → α) (t : ℕ) :
    (A.avoid u v).run a t = none ∨ (A.avoid u v).run a t = some (A.run a t) := by
  induction t with
  | zero => simp only [run_zero,avoid]; split <;> simp
  | succ t ih =>
    rw [run_next,run_next]
    rcases ih with e | e <;> rw [e] <;> simp only [avoid]
    · exact Or.inl True.intro
    · split <;> simp

theorem avoid_exact (u v : Q) (a : ℕ → α) (t : ℕ)
    (miss : ∀ i ≤ t, A.run a i ≠ u ∧ A.run a i ≠ v) :
    (A.avoid u v).run a t = some (A.run a t) := by
  induction t with
  | zero =>
    have := miss 0 le_rfl
    simp only [run_zero] at this
    simp [avoid,this]
  | succ t ih =>
    have := miss (t+1) le_rfl
    rw [run_next] at this
    rw [run_next,run_next,ih (fun i hi => miss i (by omega))]
    simp [avoid,this]

variable [Fintype Q]

theorem avoid_safe [Nonempty α] {u v : Q} (hne : v ≠ u) :
    Safe A.lang (Fintype.card Q) (A.avoid u v) := by
  constructor
  · let T := ((univ : Finset Q).erase u).erase v
    let S := insert (none : Option Q) (T.image some)
    have mem (q : Q) : some q ∈ S ↔ q ≠ v ∧ q ≠ u := by simp [S,T]
    have hn : none ∈ S := mem_insert_self _ _
    apply restrict_states _ S
    · have h1 : v ∈ (univ : Finset Q).erase u := by simp [hne]
      have h2 := card_erase_lt_of_mem (s := (univ : Finset Q)) (mem_univ u)
      rw [card_univ] at h2
      have h3 : T.card < (univ.erase u).card := card_erase_lt_of_mem h1
      have := card_insert_le (none : Option Q) (T.image some)
      have := card_image_le (s := T) (f := some)
      unfold S
      omega
    · simp only [avoid]
      split
      · exact hn
      · exact (mem _).mpr (by tauto)
    · rintro (_|q) _ c
      · exact hn
      · simp only [avoid]
        split
        · exact hn
        · exact (mem _).mpr (by tauto)
  · intro a t ha
    rcases A.avoid_run u v a t with e | e <;> rw [e]
    · exact True.intro
    · exact ha

variable {A}

include bound in
theorem count [Nonempty α] (size : n+2 < Fintype.card Q) :
    Batch A.lang (Fintype.card Q) 1 (fun _ m => m ≤ n) := by
  let D : Machine α ℕ := ⟨0,fun q _ => min (q+1) (n+1),fun q => q ≤ n⟩
  have eq (a : ℕ → α) (m) : D.run a m = min m (n+1) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [run_next,ih]
      simp only [D]
      omega
  have hs : Safe A.lang (Fintype.card Q) D := by
    constructor
    · apply restrict_states _ (range (n+2)) (by simpa using size) (by simp [D])
      intros
      simp only [D,mem_range]
      omega
    · intro a t ha
      change D.run a t ≤ n
      have := bound _ ha
      rw [word_len] at this
      rw [eq]
      omega
  apply hs.one.weaken le_rfl
  intro a t ht
  change D.run a t ≤ n at ht
  rw [eq] at ht
  omega

include bound peak in
theorem extra [Nonempty α] [Fintype α] {x : Q} (hx : A.Live x) (out : x ∉ A.path b n) :
    WidthLE A.lang (Fintype.card Q) ((Fintype.card α+3)*Fintype.card Q) := by
  have size : n+2 < Fintype.card Q := by
    have h : A.run b (n+1) ∉ insert x (A.path b n) := by
      intro hh
      apply dead bound b
      rcases mem_insert.mp hh with e | e
      · rwa [e]
      · exact path_live peak e
    simpa [card_insert_of_notMem out,path_size bound peak] using card_lt_univ_of_notMem h
  let z := A.run b (A.rank n x)
  have hz : z ∈ A.path b n :=
    mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le (A.rank_cap x)))
  have lz := path_live peak hz
  have xz : x ≠ z := fun e => out (by rw [e]; exact hz)
  have rz : A.rank n z = A.rank n x := rank_peak bound peak _ (A.rank_cap _)
  let pair : Finset Q := {x,z}
  let pairs := (pair ×ˢ (univ : Finset Q)).filter (fun p => p.2 ≠ p.1)
  have cost : pairs.card ≤ 2*Fintype.card Q := by
    apply le_trans (card_filter_le _ _)
    simp [pair,xz]
  have miss (a : ℕ → α) (m : ℕ) :
      ∃ u ∈ pair, ∀ i ≤ m, A.run a i ≠ u := by
    by_contra h
    push Not at h
    obtain ⟨i,_,hi⟩ := h x (by simp [pair])
    obtain ⟨j,_,hj⟩ := h z (by simp [pair])
    have li : A.Live (A.run a i) := by rwa [hi]
    have lj : A.Live (A.run a j) := by rwa [hj]
    rcases lt_trichotomy i j with hij | hij | hij
    · have hh := rank_segment bound a lj i hij.le
      rw [hi,hj] at hh
      omega
    · exact xz (hi.symm.trans (hij ▸ hj))
    · have hh := rank_segment bound a li j hij.le
      rw [hi,hj] at hh
      omega
  have tests : Batch A.lang (Fintype.card Q) (2*Fintype.card Q)
      (fun a m => m ≤ n → word a m ∈ A.lang) := by
    refine Batch.many pairs (fun p => A.avoid p.1 p.2) cost
      (fun _ hp => A.avoid_safe (mem_filter.mp hp).2) ?_
    intro a m hall hm
    obtain ⟨u,hu,avoidU⟩ := miss a m
    let V := (range (m+1)).image (A.run a)
    have hV : V.card ≤ m+1 := le_trans card_image_le (by simp)
    have he : (insert u V).card < (univ : Finset Q).card := by
      have := card_insert_le u V
      rw [card_univ]
      omega
    obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card he
    simp only [mem_insert,not_or] at hv
    have hh := hall (u,v) (by simp [pairs,hu,hv.1])
    have eq := A.avoid_exact u v a m (by
      intro i hi
      refine ⟨avoidU i hi,?_⟩
      intro heq
      exact hv.2 (mem_image.mpr ⟨i,mem_range.mpr (by omega),heq⟩))
    change (A.avoid u v).final ((A.avoid u v).run a m) at hh
    rw [eq] at hh
    exact hh
  apply Batch.finish _ b (n+1) (fun h => dead bound b (A.final_live h))
  apply ((count bound size).merge tests).weaken
  · rw [Nat.add_mul]
    omega
  · exact fun _ _ h => h.2 h.1

end Machine

theorem single (h : Smaller L N) (hb : 1 ≤ B) : WidthLE L N B := by
  refine ⟨{L}, singleton_nonempty _, by simpa using hb, by simpa using h, by simp⟩

/-- For **every** complete DFA with finite language, if an intersection
representation by strictly smaller DFAs exists, there is one with at most
(|alphabet| + 3) times its number of states many factors. In particular
this applies to a minimum-state DFA, giving the fixed-alphabet linear bound. -/
theorem finite_width [Fintype Q] [Fintype α] [Nonempty α]
    (A : Machine α Q) (finite : A.lang.Finite)
    (composite : ∃ B, WidthLE A.lang (Fintype.card Q) B) :
    WidthLE A.lang (Fintype.card Q) ((Fintype.card α+3)*Fintype.card Q) := by
  obtain ⟨B,hB⟩ := composite
  have two : 1 < Fintype.card Q := by
    obtain ⟨S,⟨X,hx⟩,_,hs,_⟩ := hB
    obtain ⟨R,f,D,sz,_⟩ := hs _ hx
    let : Nonempty R := ⟨D.start⟩
    exact lt_of_le_of_lt (Fintype.card_pos (α := R)) sz
  have one : 1 ≤ (Fintype.card α+3)*Fintype.card Q := by rw [Nat.add_mul]; omega
  by_cases hem : A.lang.Nonempty
  · let T := (finite.image List.length).toFinset
    have ht : T.Nonempty := by
      obtain ⟨w,hw⟩ := hem
      exact ⟨w.length,(finite.image List.length).mem_toFinset.mpr ⟨w,hw,rfl⟩⟩
    let n := T.max' ht
    have bound (w) (h : w ∈ A.lang) : w.length ≤ n :=
      T.le_max' _ ((finite.image List.length).mem_toFinset.mpr ⟨w,h,rfl⟩)
    obtain ⟨w,hw,hn⟩ := (finite.image List.length).mem_toFinset.mp (T.max'_mem ht)
    obtain ⟨b,hb⟩ := present w
    have peak : word b n ∈ A.lang := by
      change w.length = n at hn
      rwa [← hn,hb]
    by_cases cover : ∀ q, A.Live q → q ∈ A.path b n
    · obtain ⟨D,eq⟩ := Machine.collapse bound peak cover
      have size : n+1 < Fintype.card Q := by
        rw [← Machine.path_size bound peak]
        exact card_lt_univ_of_notMem (fun h => Machine.dead bound b (Machine.path_live peak h))
      rw [← eq] at hB ⊢
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt size) with e | e
      · rw [← e] at hB ⊢
        exact D.linear hB
      · apply single _ one
        apply restrict_states D.toMachine (range (n+2)) (by simpa using e)
          (by simp [D.init])
        intro q _ c
        exact mem_range.mpr (by have := D.cap q c; omega)
    · push Not at cover
      obtain ⟨x,hx,hout⟩ := cover
      exact Machine.extra bound peak hx hout
  · apply single _ one
    let D : Machine α Unit := ⟨(), fun _ _ => (),fun _ => False⟩
    refine ⟨Unit,inferInstance,D,by simpa using two,?_⟩
    ext w
    exact ⟨fun h => (hem ⟨w,h⟩).elim,fun h => False.elim h⟩

end
end AdfaLinearWidth
