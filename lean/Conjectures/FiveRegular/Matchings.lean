import Conjectures.FiveRegular.Action

/-!
Perfect matchings of P are predicates on its first fifteen edge
indices. The last ten indices have no role until copies are added.
The certificate produces a common signed labeling for *any ordered
pair*, including repeated matchings.
-/

namespace FiveRegular.Voltage

open Cyclic (Vert Edge)

def Perfect (m : Edge → Bool) := ∀ v, ((P v).filter m).length = 1

private def book (m : Edge → Bool) : List Bool :=
  [m 0,m 1,m 2,m 3,m 4,m 5,m 6,m 7,m 8,m 9,m 10,m 11,m 12,m 13,m 14]

private def pm (i : Fin 6) (e : Edge) : Bool :=
  (([[0, 2, 5, 6, 14], [0, 3, 8, 9, 12], [1, 3, 6, 7, 10], [1, 4, 5, 9, 13], [2, 4, 7, 8, 11], [10, 11, 12, 13, 14]] : List (List Edge)).getD i.val []).contains e

private def one (x y z : Bool) := [x,y,z].filter id |>.length

private theorem outer : ∀ a b t, one a b t = 1 → t = !(a || b) := by decide

set_option synthInstance.maxSize 200000 in
set_option maxHeartbeats 3000000 in
private theorem enumerate : ∀ a b c d e f g h i j : Bool,
    let k := !(a || e)
    let l := !(a || b)
    let m := !(b || c)
    let n := !(c || d)
    let o := !(d || e)
    one a e k = 1 → one a b l = 1 → one b c m = 1 → one c d n = 1 → one d e o = 1 →
    one f i k = 1 → one g j l = 1 → one f h m = 1 → one g i n = 1 → one h j o = 1 →
    ∃ r, [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o] = book (pm r) := by decide +kernel

theorem list_matching (m : Edge → Bool) (hm : Perfect m) :
    ∃ i, ∀ e : Edge, e.val < 15 → m e = pm i e := by
  have count (v : Vert) (a b c : Edge) (h : P v = [a,b,c]) :
      one (m a) (m b) (m c) = 1 := by
    have H := hm v
    rw [h] at H
    cases ha : m a <;> cases hb : m b <;> cases hc : m c <;> simp [one,List.filter_cons,ha,hb,hc] at H ⊢
  have h0 := count 0 0 4 10 rfl
  have h1 := count 1 0 1 11 rfl
  have h2 := count 2 1 2 12 rfl
  have h3 := count 3 2 3 13 rfl
  have h4 := count 4 3 4 14 rfl
  have h5 := count 5 5 8 10 rfl
  have h6 := count 6 6 9 11 rfl
  have h7 := count 7 5 7 12 rfl
  have h8 := count 8 6 8 13 rfl
  have h9 := count 9 7 9 14 rfl
  have hs : ∃ r, book m = book (pm r) := by
    unfold book
    rw [outer _ _ _ h0,outer _ _ _ h1,outer _ _ _ h2,outer _ _ _ h3,outer _ _ _ h4]
    apply enumerate
    all_goals first | rw [← outer _ _ _ h0] | rw [← outer _ _ _ h1] | rw [← outer _ _ _ h2] | rw [← outer _ _ _ h3] | rw [← outer _ _ _ h4]
    all_goals assumption
  obtain ⟨i,hi⟩ := hs
  refine ⟨i,fun e he => ?_⟩
  have H := (show ∀ x : Edge, x.val < 15 →
    x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 by decide) e he
  simp only [book,List.cons.injEq] at hi
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> tauto

def spokes (e : Edge) := 10 ≤ e.val && e.val < 15
def second (r : Bool) (e : Edge) := if r then spokes e else ([10,1,3,6,7] : List Edge).contains e

/-- The vertex and primary edge permutations give incidence and
orientation via Move.Valid, and map the specified added layers to m,n. -/
def Presents (m n : Edge → Bool) (r : Bool) (g : Move) :=
  g.Valid ∧
  (∀ v w, g.vertex v = g.vertex w → v = w) ∧
  (∀ e f : Edge, e.val < 15 → f.val < 15 → g.edge e = g.edge f → e = f) ∧
  (∀ e : Edge, e.val < 15 → (g.edge e).val < 15 ∧ m (g.edge e) = spokes e ∧ n (g.edge e) = second r e)

private def renamePair (i j : Fin 6) : Move :=
  ([⟨fun x => [0, 4, 3, 8, 5, 1, 9, 2, 6, 7].getD x.val 0,
    fun x => [4, 3, 13, 8, 10, 1, 9, 12, 11, 7, 0, 14, 2, 6, 5].getD x.val 0,
    fun x => [true, true, false, false, true, false, false, false, true, false, false, false, true, true, false].getD x.val false⟩,
   ⟨fun x => [0, 4, 3, 8, 5, 1, 9, 2, 6, 7].getD x.val 0,
    fun x => [4, 3, 13, 8, 10, 1, 9, 12, 11, 7, 0, 14, 2, 6, 5].getD x.val 0,
    fun x => [true, true, false, false, true, false, false, false, true, false, false, false, true, true, false].getD x.val false⟩,
   ⟨fun x => [6, 1, 2, 7, 9, 8, 0, 3, 5, 4].getD x.val 0,
    fun x => [11, 1, 12, 7, 9, 13, 10, 3, 8, 4, 6, 0, 2, 5, 14].getD x.val 0,
    fun x => [true, false, false, false, false, true, false, false, true, false, false, true, false, true, true].getD x.val false⟩,
   ⟨fun x => [5, 0, 4, 3, 8, 7, 1, 9, 2, 6].getD x.val 0,
    fun x => [10, 4, 3, 13, 8, 7, 1, 9, 12, 11, 5, 0, 14, 2, 6].getD x.val 0,
    fun x => [true, true, true, false, false, false, false, false, false, true, false, false, false, true, true].getD x.val false⟩,
   ⟨fun x => [2, 1, 6, 9, 7, 3, 0, 8, 4, 5].getD x.val 0,
    fun x => [1, 11, 9, 7, 12, 13, 4, 8, 3, 10, 2, 0, 6, 14, 5].getD x.val 0,
    fun x => [true, false, true, true, true, false, true, false, true, true, false, true, false, true, true].getD x.val false⟩,
   ⟨fun x => [4, 0, 5, 8, 3, 9, 1, 7, 6, 2].getD x.val 0,
    fun x => [4, 10, 8, 13, 3, 7, 11, 12, 9, 1, 14, 0, 5, 6, 2].getD x.val 0,
    fun x => [false, false, true, true, false, true, false, true, true, true, false, false, false, true, true].getD x.val false⟩,
   ⟨fun x => [0, 4, 9, 7, 5, 1, 3, 6, 2, 8].getD x.val 0,
    fun x => [4, 14, 7, 5, 10, 11, 2, 6, 1, 13, 0, 3, 9, 12, 8].getD x.val 0,
    fun x => [true, false, true, true, true, false, true, false, true, true, false, true, false, true, true].getD x.val false⟩,
   ⟨fun x => [0, 4, 9, 7, 5, 1, 3, 6, 2, 8].getD x.val 0,
    fun x => [4, 14, 7, 5, 10, 11, 2, 6, 1, 13, 0, 3, 9, 12, 8].getD x.val 0,
    fun x => [true, false, true, true, true, false, true, false, true, true, false, true, false, true, true].getD x.val false⟩,
   ⟨fun x => [3, 2, 1, 6, 8, 4, 7, 0, 9, 5].getD x.val 0,
    fun x => [2, 1, 11, 6, 13, 4, 7, 10, 14, 5, 3, 12, 0, 9, 8].getD x.val 0,
    fun x => [true, true, false, false, true, false, false, false, true, false, false, false, true, true, false].getD x.val false⟩,
   ⟨fun x => [6, 1, 2, 3, 8, 9, 0, 7, 4, 5].getD x.val 0,
    fun x => [11, 1, 2, 13, 6, 7, 4, 5, 14, 10, 9, 0, 12, 3, 8].getD x.val 0,
    fun x => [true, false, false, false, true, true, true, true, false, true, true, true, false, false, false].getD x.val false⟩,
   ⟨fun x => [5, 0, 4, 9, 7, 8, 1, 3, 6, 2].getD x.val 0,
    fun x => [10, 4, 14, 7, 5, 13, 11, 2, 6, 1, 8, 0, 3, 9, 12].getD x.val 0,
    fun x => [true, true, false, true, true, true, false, true, false, true, true, false, true, false, true].getD x.val false⟩,
   ⟨fun x => [2, 1, 6, 8, 3, 7, 0, 9, 5, 4].getD x.val 0,
    fun x => [1, 11, 6, 13, 2, 7, 10, 14, 5, 4, 12, 0, 9, 8, 3].getD x.val 0,
    fun x => [true, false, false, true, true, false, false, true, false, false, false, true, true, false, false].getD x.val false⟩,
   ⟨fun x => [6, 1, 0, 4, 9, 8, 2, 5, 3, 7].getD x.val 0,
    fun x => [11, 0, 4, 14, 9, 8, 2, 5, 13, 12, 6, 1, 10, 3, 7].getD x.val 0,
    fun x => [true, true, true, false, false, false, false, false, false, true, false, false, false, true, true].getD x.val false⟩,
   ⟨fun x => [3, 2, 7, 5, 8, 4, 1, 9, 0, 6].getD x.val 0,
    fun x => [2, 12, 5, 8, 13, 14, 0, 9, 4, 11, 3, 1, 7, 10, 6].getD x.val 0,
    fun x => [true, false, true, true, true, false, true, false, true, true, false, true, false, true, true].getD x.val false⟩,
   ⟨fun x => [0, 1, 6, 9, 4, 5, 2, 8, 7, 3].getD x.val 0,
    fun x => [0, 11, 9, 14, 4, 8, 12, 13, 5, 2, 10, 1, 6, 7, 3].getD x.val 0,
    fun x => [false, false, true, true, false, true, false, true, true, true, false, false, false, true, true].getD x.val false⟩,
   ⟨fun x => [1, 0, 4, 9, 6, 2, 5, 3, 7, 8].getD x.val 0,
    fun x => [0, 4, 14, 9, 11, 2, 5, 13, 12, 8, 1, 10, 3, 7, 6].getD x.val 0,
    fun x => [true, true, false, false, true, false, false, false, true, false, false, false, true, true, false].getD x.val false⟩,
   ⟨fun x => [7, 2, 3, 8, 5, 9, 1, 4, 6, 0].getD x.val 0,
    fun x => [12, 2, 13, 8, 5, 14, 11, 4, 9, 0, 7, 1, 3, 6, 10].getD x.val 0,
    fun x => [true, false, false, false, false, true, false, false, true, false, false, true, false, true, true].getD x.val false⟩,
   ⟨fun x => [0, 1, 6, 9, 4, 5, 2, 8, 7, 3].getD x.val 0,
    fun x => [0, 11, 9, 14, 4, 8, 12, 13, 5, 2, 10, 1, 6, 7, 3].getD x.val 0,
    fun x => [false, false, true, true, false, true, false, true, true, true, false, false, false, true, true].getD x.val false⟩,
   ⟨fun x => [5, 0, 1, 6, 8, 7, 4, 2, 9, 3].getD x.val 0,
    fun x => [10, 0, 11, 6, 8, 12, 14, 2, 7, 3, 5, 4, 1, 9, 13].getD x.val 0,
    fun x => [true, false, false, false, false, true, false, false, true, false, false, true, false, true, true].getD x.val false⟩,
   ⟨fun x => [6, 1, 0, 5, 8, 9, 2, 4, 7, 3].getD x.val 0,
    fun x => [11, 0, 10, 8, 6, 14, 12, 3, 7, 2, 9, 1, 4, 5, 13].getD x.val 0,
    fun x => [true, true, false, true, true, true, false, true, false, true, true, false, true, false, true].getD x.val false⟩,
   ⟨fun x => [1, 0, 5, 8, 6, 2, 4, 7, 3, 9].getD x.val 0,
    fun x => [0, 10, 8, 6, 11, 12, 3, 7, 2, 14, 1, 4, 5, 13, 9].getD x.val 0,
    fun x => [true, false, true, true, true, false, true, false, true, true, false, true, false, true, true].getD x.val false⟩,
   ⟨fun x => [0, 1, 6, 8, 5, 4, 2, 9, 3, 7].getD x.val 0,
    fun x => [0, 11, 6, 8, 10, 14, 2, 7, 3, 12, 4, 1, 9, 13, 5].getD x.val 0,
    fun x => [false, false, false, false, true, false, false, true, false, true, true, false, true, true, false].getD x.val false⟩,
   ⟨fun x => [0, 1, 6, 8, 5, 4, 2, 9, 3, 7].getD x.val 0,
    fun x => [0, 11, 6, 8, 10, 14, 2, 7, 3, 12, 4, 1, 9, 13, 5].getD x.val 0,
    fun x => [false, false, false, false, true, false, false, true, false, true, true, false, true, true, false].getD x.val false⟩,
   ⟨fun x => [3, 2, 7, 9, 4, 8, 1, 5, 6, 0].getD x.val 0,
    fun x => [2, 12, 7, 14, 3, 8, 11, 10, 6, 0, 13, 1, 5, 9, 4].getD x.val 0,
    fun x => [true, false, false, true, true, false, false, true, false, false, false, true, true, false, false].getD x.val false⟩,
   ⟨fun x => [2, 1, 0, 5, 7, 3, 6, 4, 8, 9].getD x.val 0,
    fun x => [1, 0, 10, 5, 12, 3, 6, 14, 13, 9, 2, 11, 4, 8, 7].getD x.val 0,
    fun x => [true, true, false, false, true, false, false, false, true, false, false, false, true, true, false].getD x.val false⟩,
   ⟨fun x => [5, 0, 1, 2, 7, 8, 4, 6, 3, 9].getD x.val 0,
    fun x => [10, 0, 1, 12, 5, 6, 3, 9, 13, 14, 8, 4, 11, 2, 7].getD x.val 0,
    fun x => [true, false, false, false, true, true, true, true, false, true, true, true, false, false, false].getD x.val false⟩,
   ⟨fun x => [7, 2, 1, 0, 5, 9, 3, 6, 4, 8].getD x.val 0,
    fun x => [12, 1, 0, 10, 5, 9, 3, 6, 14, 13, 7, 2, 11, 4, 8].getD x.val 0,
    fun x => [true, true, true, false, false, false, false, false, false, true, false, false, false, true, true].getD x.val false⟩,
   ⟨fun x => [0, 1, 2, 7, 5, 4, 6, 3, 9, 8].getD x.val 0,
    fun x => [0, 1, 12, 5, 10, 3, 9, 13, 14, 6, 4, 11, 2, 7, 8].getD x.val 0,
    fun x => [false, false, false, true, true, true, true, false, true, true, true, false, false, false, true].getD x.val false⟩,
   ⟨fun x => [0, 1, 2, 7, 5, 4, 6, 3, 9, 8].getD x.val 0,
    fun x => [0, 1, 12, 5, 10, 3, 9, 13, 14, 6, 4, 11, 2, 7, 8].getD x.val 0,
    fun x => [false, false, false, true, true, true, true, false, true, true, true, false, false, false, true].getD x.val false⟩,
   ⟨fun x => [1, 0, 5, 7, 2, 6, 4, 8, 9, 3].getD x.val 0,
    fun x => [0, 10, 5, 12, 1, 6, 14, 13, 9, 3, 11, 4, 8, 7, 2].getD x.val 0,
    fun x => [true, false, false, true, true, false, false, true, false, false, false, true, true, false, false].getD x.val false⟩,
   ⟨fun x => [4, 0, 1, 2, 3, 9, 5, 6, 7, 8].getD x.val 0,
    fun x => [4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13].getD x.val 0,
    fun x => [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false].getD x.val false⟩,
   ⟨fun x => [2, 1, 0, 4, 3, 7, 6, 5, 9, 8].getD x.val 0,
    fun x => [1, 0, 4, 3, 2, 5, 9, 8, 7, 6, 12, 11, 10, 14, 13].getD x.val 0,
    fun x => [true, true, true, true, true, true, true, true, true, true, false, false, false, false, false].getD x.val false⟩,
   ⟨fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].getD x.val 0,
    fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].getD x.val 0,
    fun x => [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false].getD x.val false⟩,
   ⟨fun x => [3, 2, 1, 0, 4, 8, 7, 6, 5, 9].getD x.val 0,
    fun x => [2, 1, 0, 4, 3, 6, 5, 9, 8, 7, 13, 12, 11, 10, 14].getD x.val 0,
    fun x => [true, true, true, true, true, true, true, true, true, true, false, false, false, false, false].getD x.val false⟩,
   ⟨fun x => [1, 0, 4, 3, 2, 6, 5, 9, 8, 7].getD x.val 0,
    fun x => [0, 4, 3, 2, 1, 9, 8, 7, 6, 5, 11, 10, 14, 13, 12].getD x.val 0,
    fun x => [true, true, true, true, true, true, true, true, true, true, false, false, false, false, false].getD x.val false⟩,
   ⟨fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].getD x.val 0,
    fun x => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].getD x.val 0,
    fun x => [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false].getD x.val false⟩] : List Move).getD (6*i.val+j.val) ⟨id,id,fun _ => false⟩

instance (m n : Edge → Bool) (r : Bool) (g : Move) : Decidable (Presents m n r g) := by
  unfold Presents; infer_instance

set_option maxHeartbeats 6000000 in
private theorem labels : ∀ i j, Presents (pm i) (pm j) (decide (i = j)) (renamePair i j) :=
  by decide +kernel

theorem standard (m n : Edge → Bool) (hm : Perfect m) (hn : Perfect n) :
    ∃ r g, Presents m n r g := by
  obtain ⟨i,hi⟩ := list_matching m hm
  obtain ⟨j,hj⟩ := list_matching n hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := labels i j
  refine ⟨decide (i = j),renamePair i j,h₁,h₂,h₃,fun e he => ?_⟩
  obtain ⟨h₅,h₆,h₇⟩ := h₄ e he
  exact ⟨h₅,(hi _ h₅).trans h₆,(hj _ h₅).trans h₇⟩

end FiveRegular.Voltage
