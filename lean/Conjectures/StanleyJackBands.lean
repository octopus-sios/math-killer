import Conjectures.StanleyJackOutside
import Conjectures.StanleyJackKernel

/-! Column groups as intervals. Columns are zero-based, rows bottom first. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

def cutoff (p : Rows N) (c : ℕ) := (univ.filter fun i => p i ≤ c).card

theorem below_cut {p : Rows N} (hp : Monotone p) (j : Fin N) (c : ℕ) :
    p j ≤ c ↔ j.val < cutoff p c := by
  rw [← below_card j]
  constructor
  · intro h
    apply card_lt_card
    constructor
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(hp (mem_filter.mp hi).2.le).trans h⟩
    · intro he
      exact lt_irrefl j (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ _,h⟩))).2
  · intro h
    by_contra hn
    apply h.not_ge
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun hh =>
      hn ((hp hh).trans (mem_filter.mp hi).2)⟩

theorem leg_cut {p : Rows N} (hp : Monotone p) {j : Fin N} {c : ℕ} (hj : c < p j) :
    cutoff p c + leg p j c = j.val := by
  have he : miss p j c = univ.filter fun i => p i ≤ c := by
    ext i
    simp only [miss,below,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    intro h
    exact lt_of_not_ge fun hh => hj.not_ge ((hp hh).trans h)
  have := miss_leg p j c
  rw [he] at this
  exact this

structure Band (p : Rows N) (s : Finset (Fin N)) : Prop where
  old : Monotone p
  new : Monotone (addBoxes p s)

def start (p : Rows N) (s : Finset (Fin N)) := cutoff (addBoxes p s)
def height (p : Rows N) (s : Finset (Fin N)) (c : ℕ) := cutoff p c - start p s c
def anchor (p : Rows N) (s : Finset (Fin N)) (c : ℕ) := lin c (start p s c)
def spanQ (h : ℕ → ℕ) (c : ℕ) := α-1+h c
def Separated (C : Finset ℕ) (h : ℕ → ℕ) (x : ℕ → Q) :=
  (∀ c ∈ C, 0 < h c) ∧ ∀ c ∈ C, ∀ d ∈ C, d < c →
    ∃ i j : ℕ, x c - x d = 1+lin i j + spanQ h d

variable {p : Rows N} {s : Finset (Fin N)} (B : Band p s)
include B

theorem Band.bounds (i : Fin N) (c : ℕ) :
    (i ∈ s ∧ p i = c) ↔ start p s c ≤ i.val ∧ i.val < cutoff p c := by
  unfold start
  rw [← not_lt, ← below_cut B.new, ← below_cut B.old]
  by_cases hi : i ∈ s <;> simp [addBoxes,hi]; omega

theorem Band.nonempty {c : ℕ} (hc : c ∈ s.image p) : start p s c < cutoff p c := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨hl,hr⟩ := (B.bounds i _).mp ⟨hi,rfl⟩
  omega

theorem Band.index {c : ℕ} (_hc : c ∈ s.image p) (k : ℕ)
    (hk : k < height p s c) :
    ∃ i ∈ s, p i = c ∧ i.val = start p s c + k := by
  have he : cutoff p c ≤ N := by simpa [cutoff] using
    (card_le_univ (univ.filter fun i => p i ≤ c))
  unfold height at hk
  let i : Fin N := ⟨start p s c + k,by omega⟩
  have hh : i ∈ s ∧ p i = c := (B.bounds i c).mpr (by dsimp [i]; omega)
  exact ⟨i,hh.1,hh.2,rfl⟩

theorem Band.count (c : ℕ) (hc : c ∈ s.image p) :
    (s.filter fun i => p i = c).card = height p s c := by
  rw [← card_range (height p s c)]
  refine card_bij (fun i _ => i.val - start p s c) ?_ ?_ ?_
  · intro i hi
    have := (B.bounds i c).mp (mem_filter.mp hi)
    rw [mem_range,height]
    omega
  · intro i hi j hj he
    have := (B.bounds i c).mp (mem_filter.mp hi)
    have := (B.bounds j c).mp (mem_filter.mp hj)
    omega
  · intro k hk
    obtain ⟨i,hi,he,ht⟩ := B.index hc k (mem_range.mp hk)
    exact ⟨i,mem_filter.mpr ⟨hi,he⟩,by omega⟩

theorem Band.mass :
    ∑ c ∈ s.image p, height p s c = s.card := by
  calc
    _ = ∑ c ∈ s.image p, ∑ _i ∈ s.filter (fun i => p i = c), 1 :=
      sum_congr rfl fun c hc => by simp [B.count c hc]
    _ = _ := by
      rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem p hi)]
      simp

theorem Band.separated : Separated (s.image p) (height p s) (anchor p s) := by
  refine ⟨fun _ h => Nat.sub_pos_of_lt (B.nonempty h),?_⟩
  intro c hc d hd h
  have he : cutoff p d ≤ start p s c := by
    unfold start cutoff
    apply card_le_card
    intro i hi
    have ht := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by unfold addBoxes; split <;> omega⟩
  refine ⟨c-d-1,start p s c-cutoff p d,?_⟩
  unfold anchor spanQ height lin
  rw [Nat.cast_sub (show 1 ≤ c-d by omega),Nat.cast_sub h.le,Nat.cast_sub he,
    Nat.cast_sub (B.nonempty hd).le,Nat.cast_one]
  ring

end
end StanleyJackNearPieri.Exchange
