import Conjectures.FiveRegular.Chords
import Mathlib.Algebra.Field.Basic

/-!
Symmetries of the cubic coloring test: switching, multiplication
by a scalar, and signed permutations of Petersen edges.
-/
namespace FiveRegular.Voltage

open Cyclic (Vert Edge)

def Good {K : Type} [AddCommGroup K] (x : Six K) := Cubic (expand x)

theorem forward {K : Type} [AddCommGroup K] (s : Edge → K) (h : Cubic s) :
    Good (signature s) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun e i => c e (i + potential s (Cyclic.src e)),fun v i => ?_⟩
  apply List.Perm.trans _ (hc v (i + potential s v))
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro e he
  have hv := (show ∀ v e, e ∈ P v → Cyclic.src e = v ∨ Cyclic.dst e = v by decide +kernel) v e he
  have lt := (show ∀ v e, e ∈ P v → e.val < 15 by decide +kernel) v e he
  simp only [read,show (base false).src e = Cyclic.src e from rfl,← tree s e lt]
  split
  · subst v; rfl
  · have hh : Cyclic.dst e = v := by grind
    rw [switched,hh]
    exact congrArg (c e) (by abel)

structure Move where
  vertex : Vert → Vert
  edge : Edge → Edge
  rev : Edge → Bool

def Move.Valid (m : Move) := ∀ v,
    ((P v).map m.edge).Perm (P (m.vertex v)) ∧ ∀ e ∈ P v,
    (Cyclic.src (m.edge e) = m.vertex v ↔
      if m.rev e then Cyclic.src e ≠ v else Cyclic.src e = v)

instance (m : Move) : Decidable m.Valid := by unfold Move.Valid; infer_instance

variable {K : Type} [AddCommGroup K]

def move (m : Move) (s : Edge → K) (e : Edge) :=
  if m.rev e then -s (m.edge e) else s (m.edge e)

theorem relabel (m : Move) (hm : m.Valid) (s : Edge → K) (h : Cubic s) :
    Cubic (move m s) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun e i => c (m.edge e) (if m.rev e then i - s (m.edge e) else i),fun v i => ?_⟩
  have H := (((hm v).1).map (read false s c (m.vertex v) i)).trans (hc _ _)
  rw [List.map_map] at H
  apply List.Perm.trans _ H
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro e he
  have hs := (hm v).2 e he
  have eq (e) : (base false).src e = Cyclic.src e := rfl
  by_cases r : m.rev e = true <;>
    by_cases a : Cyclic.src e = v <;> simp [read,eq,move,r,hs,a]

section
variable {F : Type} [Field F]

def scale (a : F) (x : Six F) := Six.mk (a*x.a) (a*x.b) (a*x.c) (a*x.d) (a*x.e) (a*x.f)

theorem unscale (a : F) (x : Six F) (h : Good (scale a x)) : Good x := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun e i => c e (a*i),fun v i => ?_⟩
  apply List.Perm.trans _ (hc v (a*i))
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro e he
  have hh : expand (scale a x) e = a * expand x e := by
    have H := (show ∀ v e, e ∈ P v →
      e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 ∨ e=9 ∨ e=10 ∨
      e=11 ∨ e=12 ∨ e=13 ∨ e=14 by decide +kernel) v e he
    rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | exact (mul_zero a).symm
  simp only [read,hh]
  split <;> simp [mul_sub]

theorem good_scale (a : F) (ha : a ≠ 0) (x : Six F) (h : Good x) : Good (scale a x) := by
  apply unscale a⁻¹
  have hs : scale a⁻¹ (scale a x) = x := by
    cases x
    simp [scale,← mul_assoc,ha]
  rwa [hs]

end

end FiveRegular.Voltage
