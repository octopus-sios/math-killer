import Mathlib.Tactic.Abel
import Conjectures.FiveRegular.Base

namespace FiveRegular.Voltage

open Cyclic (Vert Edge)

/-- First fifteen edges of the base. Only incident slots are used,
so the values of a section on indices ≥ 15 are immaterial. -/
def P (v : Vert) : List Edge :=
  [[0,4,10],[0,1,11],[1,2,12],[2,3,13],[3,4,14],
   [5,8,10],[6,9,11],[5,7,12],[6,8,13],[7,9,14]].getD v.val []

def double (r : Bool) (v : Vert) : Edge :=
  if r then ⟨20 + v.val % 5,by omega⟩
  else [20,21,21,22,22,20,23,24,23,24].getD v.val 0

def first (v : Vert) : Edge := ⟨15 + v.val % 5, by omega⟩

def row (r : Bool) (v : Vert) := P v ++ [first v, double r v]

private theorem slots : ∀ r v, (row r v).Nodup ∧
    ∀ e, (e ∈ row r v ↔ (base r).src e = v ∨ (base r).dst e = v) := by
  decide +kernel

theorem order (r : Bool) (v : Vert) :
    (row r v).Perm ((base r).star v).toList := by
  apply (List.perm_ext_iff_of_nodup (slots r v).1 (Finset.nodup_toList _)).mpr
  intro e
  rw [Finset.mem_toList,Graph.mem_star]
  exact (slots r v).2 e

variable {K : Type} [AddCommGroup K]

def read (r : Bool) (s : Edge → K) (c : Edge → K → ℕ) (v : Vert) (i : K) (e : Edge) : ℕ :=
  c e (if (base r).src e = v then i else i - s e)

def Full (r : Bool) (s : Edge → K) :=
  ∃ c, ∀ v i, ((row r v).map (read r s c v i)).Perm palette

theorem color [Fintype K] [DecidableEq K] (r : Bool) (s : Edge → K)
    (h : Full r s) : (lift (base r) s).Colorable := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun z => c z.1 z.2,?_⟩
  rintro ⟨v,i⟩ _
  have hp := ((order r v).map (port (base r) s v i)).trans (star (base r) s v i)
  apply (hp.symm.map _).trans
  rw [List.map_map]
  exact hc v i

theorem reindex (r : Bool) (s : Edge → K) (π : Edge → Edge)
    (hsrc : ∀ e, (base r).src (π e) = (base r).src e)
    (hπ : ∀ v, ((row r v).map π).Perm (row r v)) (h : Full r s) :
    Full r (s ∘ π) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c ∘ π,fun v i => ?_⟩
  have hp := ((hπ v).map (read r s c v i)).trans (hc v i)
  rw [List.map_map] at hp
  apply List.Perm.trans _ hp
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro e _
  simp [read,hsrc]

theorem switch (r : Bool) (s : Edge → K) (w : Vert → K)
    (t : Edge → K)
    (he : ∀ e, w ((base r).src e) + s e - w ((base r).dst e) = t e)
    (h : Full r t) : Full r s := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun e i => c e (i - w ((base r).src e)),fun v i => ?_⟩
  apply List.Perm.trans _ (hc v (i - w v))
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro e he'
  have hv := ((slots r v).2 e).mp he'
  unfold read
  split
  · subst v; rfl
  · have hh : (base r).dst e = v := by grind
    rw [← he e,hh]
    exact congrArg (c e) (by abel)

def Cubic (s : Edge → K) :=
  ∃ c, ∀ v i, ((P v).map (read false s c v i)).Perm [0,1,2]

private theorem early : ∀ v e, e ∈ P v → e.val < 15 := by decide +kernel

theorem enough (r : Bool) (s : Edge → K) (h : Cubic s) : Full r s := by
  obtain ⟨c,hc⟩ := h
  let f (e : Edge) (i : K) := if e.val < 15 then c e i else if e.val < 20 then 3 else 4
  refine ⟨f,fun v i => ?_⟩
  rw [row,List.map_append]
  have hm : (P v).map (read r s f v i) = (P v).map (read false s c v i) := by
    apply List.map_congr_left
    intro e he
    have hl := early v e he
    simp [read,f,base,copy,hl,show ¬20 ≤ e.val by omega]
  rw [hm]
  have ha : 15 ≤ (first v).val ∧ (first v).val < 20 :=
    (show ∀ u, 15 ≤ (first u).val ∧ (first u).val < 20 by decide) v
  have hb : 20 ≤ (double r v).val := (show ∀ b u, 20 ≤ (double b u).val by decide) r v
  have hf : [first v, double r v].map (read r s f v i) = [3,4] := by
    simp [read,f,show ¬(first v).val < 15 by omega,ha.2,
      show ¬(double r v).val < 15 by omega,show ¬(double r v).val < 20 by omega]
  rw [hf]
  exact (hc v i).append (List.Perm.refl [3,4])

end FiveRegular.Voltage
