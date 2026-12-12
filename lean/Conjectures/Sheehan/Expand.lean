import Conjectures.Sheehan.Swaps

/-! # Stabilizer blocks

The symmetric groups of equal colours are factored by peeling off
one point at a time. No uniqueness of a column or a sorting choice
is required. -/

namespace Sheehan.Sheet
open Cube Equiv Finset

abbrev Colouring := X → ℕ
def fixes (c : Colouring) (g : Rot) := ∀ i, c (g i) = c i

def freeze (n : ℕ) (g : Rot) := ∀ i : X, n ≤ i.val → g i = i

def options (c : Colouring) (i : X) :=
  (List.finRange 6).filter (fun j => decide (j ≤ i) && c j == c i)

def kick (i j : X) (p : Moves) : Moves :=
  if i == j then p else (i,j)::p

def choices (c : Colouring) : ℕ → List Moves
  | 0 => [[]]
  | n+1 =>
      let i : X := ⟨n % 6,by omega⟩
      (options c i).flatMap (fun j => (choices c n).map (kick i j))

lemma kick_rot (i j : X) (p : Moves) :
    rotation (kick i j p) = swap i j * rotation p := by
  by_cases eq : i = j
  · simp [eq,kick]; rfl
  simp [kick,eq,rotation]

lemma fix_swap {c : Colouring} {i j : X} (h : c j = c i) : fixes c (swap i j) := by
  intro k
  by_cases e : k = i
  · simp [e,h]
  by_cases u : k = j
  · simp [u,h]
  rw [swap_apply_of_ne_of_ne e u]

lemma choices_fix {c : Colouring} {n} {p : Moves} (hp : p ∈ choices c n) :
    fixes c (rotation p) := by
  induction n generalizing p with
  | zero =>
    simp [choices] at hp
    subst p; exact fun _ => rfl
  | succ n ih =>
    rw [choices] at hp
    obtain ⟨j,hj,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hp
    rw [kick_rot]
    simp [options] at hj
    have eq := hj.2
    exact fun x => (fix_swap eq _).trans (ih hm x)

theorem choices_complete {c : Colouring} {n} {g : Rot} (hn : n ≤ 6)
    (h : fixes c g) (f : freeze n g) : ∃ p ∈ choices c n, rotation p = g := by
  induction n generalizing g with
  | zero =>
    refine ⟨[],by simp [choices],?_⟩
    apply Equiv.ext; intro x; exact (f x (Nat.zero_le _)).symm
  | succ n ih =>
    let i : X := ⟨n % 6,by omega⟩
    have vi : i.val = n := Nat.mod_eq_of_lt (by omega)
    have le : g i ≤ i := by
      by_contra! hlt
      have e := g.injective (f (g i) (by rw [← vi]; exact hlt))
      exact hlt.ne e.symm
    let r : Rot := swap i (g i) * g
    have fr : freeze n r := by
      intro k hk
      by_cases e : k = i
      · simp [r,e]
      have h' : n + 1 ≤ k.val := by
        have ne : k.val ≠ i.val := mt Fin.ext e; omega
      simp [r,f k h',swap_apply_of_ne_of_ne e (show k ≠ g i by have : (g i).val ≤ i.val := le; exact fun eq => by rw [eq] at h'; omega)]
    have sr : fixes c r := fun k => (fix_swap (h i) _).trans (h k)
    obtain ⟨p,hp,eq⟩ := ih (by omega) sr fr
    refine ⟨kick i (g i) p,?_,?_⟩
    · rw [choices]
      refine List.mem_flatMap.mpr ⟨g i,?_,List.mem_map.mpr ⟨p,hp,rfl⟩⟩
      change g i ∈ options c i
      simp [options,le,h i]
    · rw [kick_rot,eq]
      simp [r,← mul_assoc]

def permutePanel (p : Panel) (m : Moves) : Panel := ⟨p.width,turn m p.rows⟩

lemma in_turn {p : Panel} {m : Moves} {a : Prof} :
    In (permutePanel p m) a ↔ ∃ b, In p b ∧ push (rotation m) b = a := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨p.atCol i,⟨i,hi,rfl⟩,(turn_eval ..).symm⟩
  · rintro ⟨b,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,turn_eval ..⟩

def spreadPanel (p : Panel) (c : Colouring) := stack p (choices c 6)

lemma in_spread {p : Panel} {a : Prof} {c : Colouring} :
    In (spreadPanel p c) a ↔ ∃ g, fixes c g ∧ ∃ q, In p q ∧ push g q = a := by
  rw [spreadPanel,in_stack]
  constructor
  · rintro ⟨m,hm,hq⟩
    exact ⟨_,choices_fix hm,hq⟩
  · rintro ⟨g,hg,hq⟩
    obtain ⟨m,hm,rfl⟩ := choices_complete (le_refl 6) hg (by intro i hi; exact (Nat.not_le_of_lt i.isLt hi).elim)
    exact ⟨m,hm,hq⟩

end Sheehan.Sheet
