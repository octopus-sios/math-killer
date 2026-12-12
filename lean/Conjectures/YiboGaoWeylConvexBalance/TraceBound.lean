import Conjectures.YiboGaoWeylConvexBalance.Width
import Conjectures.YiboGaoWeylConvexBalance.Components

/-! # At most six ideals on a sparse classical run

The gap transfers without assuming a boundary cut. This is important
when applying the result to one component of an interval. Check all
traces still possible after the column and cap bounds, retaining just
an upper bound on the number of ideals. We need not interpret the
restricted word as an element of a second Coxeter group.
-/

namespace YiboGaoWeylConvexBalance.Peaks

open Ideals Path Strip Walls

private def passes (S : Walls) (q : ℕ) (b : Cap) : Bool :=
  (counts S q b).all fun k => decide (Outside (S.front q b.weight) k)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
private theorem count_check :
    (List.range 4).all (fun q => (traces q).all fun s =>
      caps.all fun b =>
        let S := wallsOf s
        !(decide (b.ideals < 6 ∧ b.Fits S q)) || !passes S q b ||
          decide (S.front q b.weight ≤ 6)) := by
  decide +kernel

theorem small_trace {S : Walls} {q : ℕ} {b : Cap} (v : S.Valid q)
    (hf : b.Fits S q) (short : q ≤ 3) (sm : b.ideals < 6)
    (g : S.Gap q b.weight) (h : b.Gap S q) : S.front q b.weight ≤ 6 := by
  have E (t : ℕ) (ht : t ≤ q) := read_trace v ht
  have fit : b.Fits (wallsOf (S.trace q)) q := by
    simpa only [Cap.Fits,(E q le_rfl).1,(E q le_rfl).2] using hf
  have ok : passes (wallsOf (S.trace q)) q b := by
    apply List.all_eq_true.mpr
    intro k hk
    apply decide_eq_true
    rcases List.mem_append.mp hk with reg|tail
    · obtain ⟨t,ht,ht'⟩ := List.mem_flatMap.mp reg
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht'
      have le : t ≤ q := Nat.le_of_lt_succ (List.mem_range.mp ht)
      simpa only [cut,front_ext E le_rfl,front_ext E le,suffix_ext E le] using g t le i
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp tail
      simpa only [front_ext E le_rfl] using h i (of_decide_eq_true (List.mem_filter.mp hi).2)
  have check := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp count_check q
    (List.mem_range.mpr (by omega))) _ (trace_mem v le_rfl)) _ (cap_mem v hf (by omega) (by omega))
  simpa [sm,fit,ok,front_ext E le_rfl] using check

variable {X : Type} [LinearOrder X] [Fintype X] {L : X → ℕ} {E : Edges X}
  {d : Bool} {n q : ℕ} {x y : X}

theorem Seam.small (s : Seam E L n d q x y) (hs : Sparse E) : total E ≤ 6 := by
  classical
  let I : Ideal (preE E L q) := ⟨fun z => decide (z.val < x),by
    intro u v e
    simp only [decide_eq_true_eq]
    exact fun h => lt_trans (s.laws.edge u.val v.val e).1 h⟩
  have free : ∃ p : Walk (walls (reg L q)) q, p.atTime q =
      (terminal d n q (offset L q x)).free := by
    refine ⟨s.strip.traceIdeal I,?_⟩
    rw [s.strip.time I le_rfl]
    cases d <;> simp [state,I,offset,terminal,Cap.free]
  obtain ⟨g,h⟩ := s.fibre.gaps hs
  rw [s.fibre.total_eq]
  exact small_trace s.strip.valid s.fit (s.short hs)
    (short_cap s.strip.valid (s.short hs) free h) g h

theorem Laws.small (h : Laws E L n d) (full : Full L n) (hs : Sparse E) :
    total E ≤ 6 := by
  rcases h.decompose full with ⟨G,iso,strip⟩|⟨q,a,b,seam⟩
  · have sg := sparse_of_same iso hs
    obtain ⟨e,he⟩ := iso
    have eq : total E = total G := Nat.card_congr (isoIdeals e he)
    rw [eq,strip.total_count]
    exact small_trace strip.valid (.inl rfl) (strip.short sg) (by decide)
      (strip.gaps sg) (fun _ nope => False.elim nope)
  · exact seam.small hs

end YiboGaoWeylConvexBalance.Peaks
