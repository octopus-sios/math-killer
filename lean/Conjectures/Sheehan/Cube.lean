import Conjectures.Sheehan.Six

/-!
# Six-label colourings in parallel

A word has a bit per colouring of the six labels. Projecting one
colour variable is a broadcast along one direction of the Boolean cube.
-/

namespace Sheehan.Cube

abbrev X := Fin 6
abbrev Colour := X → Bool

def index (c : Colour) : ℕ :=
  (c 0).toNat + 2 * (c 1).toNat + 4 * (c 2).toNat +
  8 * (c 3).toNat + 16 * (c 4).toNat + 32 * (c 5).toNat

def stride (k : X) := 2 ^ k.val

def low (k : X) := (2^64-1) / (2^(stride k)+1)

def flip (k : X) (c : Colour) : Colour := fun j => if j = k then !c k else c j

def spread (k : X) (a : ℕ) :=
  a ||| ((a >>> stride k) &&& low k) ||| ((a &&& low k) <<< stride k)

def bit (a : ℕ) (c : Colour) := a.testBit (index c) = true

set_option maxHeartbeats 1500000 in
lemma code (c : Colour) (k : X) :
    (low k).testBit (index c) = (! c k) ∧
    (c k = true → index c = stride k + index (flip k c)) ∧
    (c k = false → index (flip k c) = stride k + index c) := by
  let vec (a b d e f g : Bool) : Colour := fun i => match i.val with
    | 0 => a | 1 => b | 2 => d | 3 => e | 4 => f | _ => g
  have aux : ∀ (k : X) (a b d e f g : Bool), let c := vec a b d e f g;
    (low k).testBit (index c) = (! c k) ∧
    (c k = true → index c = stride k + index (flip k c)) ∧
    (c k = false → index (flip k c) = stride k + index c) := by
    unfold vec
    decide +kernel
  have eq : c = vec (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
    funext j
    fin_cases j <;> rfl
  rw [eq]
  exact aux _ _ _ _ _ _ _

theorem spread_bit (k : X) (a : ℕ) (c : Colour) :
    bit (spread k a) c ↔ bit a c ∨ bit a (flip k c) := by
  obtain ⟨m,ht,hf⟩ := code c k
  unfold bit spread
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  cases hc : c k with
  | true =>
    have h := ht hc
    have e : index c - stride k = index (flip k c) := by omega
    have h' := (code (flip k c) k).1
    rw [m,e]
    have on : (low k).testBit (index (flip k c)) = true := by rw [h']; simp [flip,hc]
    simp [hc,on,show index c ≥ stride k by omega]
  | false =>
    have h := hf hc
    have off : (decide (index c ≥ stride k) &&
        (a.testBit (index c - stride k) && (low k).testBit (index c - stride k))) = false := by
      by_cases le : stride k ≤ index c
      · have dead : (low k).testBit (index c - stride k) = false := by
          have aux : ∀ (k : X) (j : Fin 64), stride k ≤ j.val →
              (low k).testBit j.val = true → (low k).testBit (j.val-stride k) = false := by
            decide +kernel
          have hi : index c < 64 := by
            unfold index
            generalize c 0 = a; generalize c 1 = b; generalize c 2 = d
            generalize c 3 = e; generalize c 4 = f; generalize c 5 = g
            revert a b d e f g
            decide +kernel
          exact aux k ⟨index c,hi⟩ le (by simp [m,hc])
        simp [dead]
      · simp [show ¬ index c ≥ stride k from le]
    rw [off,m,← h]
    simp [hc]

def projectBits : List X → ℕ → ℕ
  | [],a => a
  | k :: ks,a => spread k (projectBits ks a)

lemma projection (l : List X) (a : ℕ) (c : Colour) :
    bit (projectBits l a) c ↔ ∃ g, bit a g ∧ ∀ x ∉ l, c x = g x := by
  induction l generalizing c with
  | nil =>
    simp only [projectBits,List.not_mem_nil,not_false_eq_true,forall_true_left]
    exact ⟨fun h => ⟨c,h,fun _ => rfl⟩,by rintro ⟨g,h,u⟩; rwa [funext u]⟩
  | cons k ks ih =>
    rw [projectBits,spread_bit,ih,ih]
    constructor
    · rintro (⟨g,b,h⟩|⟨g,b,h⟩)
      · exact ⟨g,b,fun x hx => h x (by simp at hx; exact hx.2)⟩
      · refine ⟨g,b,fun x hx => ?_⟩
        simp at hx
        simpa [flip,hx.1] using h x hx.2
    · rintro ⟨g,b,h⟩
      by_cases eq : c k = g k
      · left; refine ⟨g,b,fun x hx => ?_⟩
        by_cases e : x = k
        · rwa [e]
        exact h x (by simp [hx,e])
      right; refine ⟨g,b,fun x hx => ?_⟩
      by_cases e : x = k
      · subst x; simp [flip]; cases hc : c k <;> cases hg : g k <;> simp_all
      simpa [flip,e] using h x (by simp [hx,e])

lemma index_lt (c : Colour) : index c < 64 := by
  unfold index
  generalize c 0 = a; generalize c 1 = b; generalize c 2 = d
  generalize c 3 = e; generalize c 4 = f; generalize c 5 = g
  revert a b d e f g
  decide +kernel

end Sheehan.Cube
