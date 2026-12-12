import Conjectures.FiveRegular.Cylinder
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
Look at one sheet of the core and its four dangling edges. For one
colour, the two edges meeting vertex 0 contribute at most one. The
eight matching equations imply the two inner dangling edges contribute
at least as much. Equality forces even parity on edges 4,8,9. Summing
over colours forces equality for every colour, yet these three single
edges cannot have even total size.
-/

namespace FiveRegular.Cyclic
open List

def hit (k c : ℕ) := if c = k then 1 else 0

theorem once {a b c d e k : ℕ} (p : [a,b,c,d,e].Perm palette) (hk : k < 5) :
    hit k a + hit k b + hit k c + hit k d + hit k e = 1 := by
  have H := (p.map (hit k)).sum_eq
  have hv : (palette.map (hit k)).sum = 1 := by
    have hh : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [hv] at H
  simpa only [map_cons,map_nil,sum_cons,sum_nil,Nat.add_zero,add_assoc] using H

private theorem combine (x y z w t r : ℕ)
    (ht : x + y ≤ 1) (hs : x + y + z + w = 2 * (t + r))
    (a : x + z ≤ 1 + t) (b : y + w ≤ 1 + t)
    (c : x + w ≤ 1 + r) (d : y + z ≤ 1 + r) :
    x + y ≤ z + w ∧ (x + y = z + w → (y + w + r) % 2 = 0) := by
  constructor
  · omega
  · intro h
    have htr : t + r = x + y := by omega
    by_cases h1 : t = 0 <;> by_cases h2 : r = 0 <;> by_cases h3 : x = 0 <;> by_cases h4 : z = 0 <;> omega

theorem matching (f : Edge → ℕ)
    (h0 : f 0 + f 4 ≤ 1)
    (h1 : f 0 + f 1 + f 11 + f 16 + f 21 = 1)
    (h2 : f 1 + f 2 + f 12 + f 17 + f 21 = 1)
    (h3 : f 2 + f 3 + f 13 + f 18 + f 22 = 1)
    (h4 : f 3 + f 4 + f 14 + f 19 + f 22 = 1)
    (h6 : f 6 + f 9 + f 11 + f 16 + f 23 = 1)
    (h7 : f 5 + f 7 + f 12 + f 17 + f 24 = 1)
    (h8 : f 6 + f 8 + f 13 + f 18 + f 23 = 1)
    (h9 : f 7 + f 9 + f 14 + f 19 + f 24 = 1) :
    f 0 + f 4 ≤ f 5 + f 8 ∧
    (f 0 + f 4 = f 5 + f 8 → (f 4 + f 8 + f 9) % 2 = 0) := by
  refine combine _ _ _ _ (f 2) _ h0 ?_ ?_ ?_ ?_ ?_
  · have u := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h4) (congrArg₂ (· + ·) h7 h8)
    have v := congrArg₂ (· + ·) (congrArg₂ (· + ·) h2 h3) (congrArg₂ (· + ·) h6 h9)
    clear h0 h1 h2 h3 h4 h6 h7 h8 h9
    omega
  · clear h0 h3 h4 h6 h8 h9; omega
  · clear h0 h1 h2 h6 h7 h9; omega
  · clear h0 h2 h3 h4 h7 h9; omega
  · clear h0 h1 h2 h3 h6 h8; omega

variable {n : ℕ} (c : Edge × Fin n → ℕ) (j : Fin n)

def atSheet (e : Edge) : ℕ := c (e, if e = 5 then (finRotate n).symm j else j)

theorem port (hc : (graph n).Proper Finset.univ c) (v : Vert) :
    ((slots v).map fun e => c (atPort n v j e)).Perm palette := by
  have h := ((star n v j).map c).trans (hc _ (Finset.mem_univ _))
  rwa [map_map] at h

theorem parity (hc : (graph n).Proper Finset.univ c) (k : ℕ) (hk : k < 5) :
    let f := fun e => hit k (atSheet c j e)
    f 0 + f 4 ≤ f 5 + f 8 ∧
    (f 0 + f 4 = f 5 + f 8 → (f 4 + f 8 + f 9) % 2 = 0) := by
  apply matching (fun e => hit k (atSheet c j e))
  · have p := port c j hc 0
    change [c (0,j),c (4,j),c (10,j),c (15,j),c (20,j)].Perm palette at p
    exact le_trans (Nat.le_add_right _ _ |>.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) (once p hk).le
  · have p := port c j hc 1
    change [c (0,j),c (1,j),c (11,j),c (16,j),c (21,j)].Perm palette at p
    exact once p hk
  · have p := port c j hc 2
    change [c (1,j),c (2,j),c (12,j),c (17,j),c (21,j)].Perm palette at p
    exact once p hk
  · have p := port c j hc 3
    change [c (2,j),c (3,j),c (13,j),c (18,j),c (22,j)].Perm palette at p
    exact once p hk
  · have p := port c j hc 4
    change [c (3,j),c (4,j),c (14,j),c (19,j),c (22,j)].Perm palette at p
    exact once p hk
  · have p := port c j hc 6
    change [c (6,j),c (9,j),c (11,j),c (16,j),c (23,j)].Perm palette at p
    exact once p hk
  · have p := port c j hc 7
    change [c (5,(finRotate n).symm j),c (7,j),c (12,j),c (17,j),c (24,j)].Perm palette at p
    exact once p hk
  · have p := port c j hc 8
    change [c (6,j),c (8,j),c (13,j),c (18,j),c (23,j)].Perm palette at p
    exact once p hk
  · have p := port c j hc 9
    change [c (7,j),c (9,j),c (14,j),c (19,j),c (24,j)].Perm palette at p
    exact once p hk

theorem tally (hc : (graph n).Proper Finset.univ c) (e : Edge) :
    let a := atSheet c j e
    hit 0 a + hit 1 a + hit 2 a + hit 3 a + hit 4 a = 1 := by
  have a : atSheet c j e ∈ palette := by
    let x := (e, if e = 5 then (finRotate n).symm j else j)
    apply (hc ((graph n).src x) (Finset.mem_univ _)).mem_iff.mp
    exact mem_map.mpr ⟨x, by simp, rfl⟩
  have lt := mem_range.mp a
  generalize atSheet c j e = u at lt ⊢
  have hh : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem not_colorable (n : ℕ) [NeZero n] : ¬ (graph n).Colorable := by
  rintro ⟨c,hc⟩
  have H := parity c 0 hc
  have T := tally c 0 hc
  have p0 := H 0 (by decide)
  have p1 := H 1 (by decide)
  have p2 := H 2 (by decide)
  have p3 := H 3 (by decide)
  have p4 := H 4 (by decide)
  have t0 := T 0
  have t4 := T 4
  have t5 := T 5
  have t8 := T 8
  have t9 := T 9
  dsimp only at p0 p1 p2 p3 p4 t0 t4 t5 t8 t9
  have h0 := p0.1
  have h1 := p1.1
  have h2 := p2.1
  have h3 := p3.1
  have h4 := p4.1
  have ev := And.intro p0.2 (And.intro p1.2 (And.intro p2.2 (And.intro p3.2 p4.2)))
  clear p0 p1 p2 p3 p4 H T
  have he : ∀ a b c d e : ℕ, a%2=0 → b%2=0 → c%2=0 → d%2=0 → e%2=0 →
      (a+b+c+d+e)%2 = 0 := by
    intro a b c d e ha hb hc hd he
    omega
  obtain ⟨e0,e1,e2,e3,e4⟩ := ev
  have sum := he _ _ _ _ _ (e0 (by clear e0 e1 e2 e3 e4; omega))
    (e1 (by clear e0 e1 e2 e3 e4; omega)) (e2 (by clear e0 e1 e2 e3 e4; omega))
    (e3 (by clear e0 e1 e2 e3 e4; omega)) (e4 (by clear e0 e1 e2 e3 e4; omega))
  clear e0 e1 e2 e3 e4 h0 h1 h2 h3 h4 t0 t5
  omega

end FiveRegular.Cyclic
