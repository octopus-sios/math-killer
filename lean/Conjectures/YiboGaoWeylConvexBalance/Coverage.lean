import Conjectures.YiboGaoWeylConvexBalance.Exceptional
import Conjectures.YiboGaoWeylConvexBalance.Invariance

/-! # Finite lists covering actual FC tops and their heaps

The automaton count certificates imply that the fuel never binds and
that every FC heap occurs up to isomorphism. The multiplicities cannot
be read as exact numbers of distinct group elements without a converse.
-/

namespace YiboGaoWeylConvexBalance.Automaton

open Cuts CoxeterSystem

variable {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W)

namespace Masks

variable (d : Masks n)

/-- Candidates, written in *word* order (the machine reads backwards). -/
def words : ℕ → ℕ → ℕ → List (List (Fin n))
  | 0,_,_ => []
  | k+1,z,o => [] :: (List.finRange n).flatMap (fun i =>
      if d.allow z o i then
        (words k (d.nextZ z i) (d.nextO z o i)).map (fun b => b ++ [i])
      else [])

private lemma sub_count {k z o : ℕ} (lt : d.count (k+1) z o < 1000000)
    {i : Fin n} (yes : d.allow z o i) :
    d.count k (d.nextZ z i) (d.nextO z o i) < 1000000 := by
  rw [count] at lt
  refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (Nat.le_add_left ..) lt)
  apply List.single_le_sum (by simp)
  exact List.mem_map.mpr ⟨i,List.mem_finRange i,by simp only [yes,ite_true]⟩

lemma size {k z o : ℕ} (lt : d.count k z o < 1000000) :
    (d.words k z o).length = d.count k z o := by
  induction k generalizing z o with
  | zero => simp [count] at lt
  | succ k ih =>
    rw [words,List.length_cons,List.length_flatMap,count,Nat.add_comm]
    congr 2
    apply List.map_congr_left
    intro i _
    by_cases h : d.allow z o i
    · simp [h,ih (d.sub_count lt h)]
    · simp [h]

lemma enter {k z o : ℕ} {a : List (Fin n)} (h : d.pass z o a)
    (lt : d.count k z o < 1000000) : a.reverse ∈ d.words k z o := by
  induction k generalizing a z o with
  | zero => simp [count] at lt
  | succ k ih =>
    cases a with
    | nil => simp [words]
    | cons i a =>
      obtain ⟨yes,tail⟩ := h
      rw [words,List.reverse_cons]
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨i,List.mem_finRange i,?_⟩
      rw [ite_eq_left yes]
      exact List.mem_map.mpr ⟨a.reverse,ih tail (d.sub_count lt yes),rfl⟩

variable {d} (ok : d.Correct M) {k : ℕ} (lt : d.count k 0 0 < 1000000)
include ok lt

theorem representative {w : W} (fc : FullyCommutative cs w) :
    ∃ a ∈ d.words k 0 0, cs.IsReduced a ∧ cs.wordProd a = w := by
  obtain ⟨a,h,e,p⟩ := cover cs ok fc
  exact ⟨a,by simpa using d.enter p lt,h,e⟩

theorem heap_coverage {a : List (Fin n)} (ra : cs.IsReduced a)
    (fc : FullyCommutative cs (cs.wordProd a)) :
    ∃ b ∈ d.words k 0 0, SameHeap (heap M b) (heap M a) := by
  obtain ⟨b,hb,rb,eb⟩ := representative cs ok lt fc
  exact ⟨b,hb,same_heap cs rb eb ra rfl fc⟩

theorem card_bound :
    Finite {w // FullyCommutative cs w} ∧
      Nat.card {w // FullyCommutative cs w} ≤ d.count k 0 0 := by
  classical
  let L := (d.words k 0 0).map cs.wordProd
  have mem (w : {w // FullyCommutative cs w}) : w.val ∈ L.toFinset := by
    obtain ⟨a,ha,_,eq⟩ := representative cs ok lt w.property
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,eq⟩)
  let f (w : {w // FullyCommutative cs w}) : ↥L.toFinset := ⟨w.val,mem w⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : ↥L.toFinset => z.val) h)
  refine ⟨Finite.of_injective _ inj,(Nat.card_le_card_of_injective _ inj).trans ?_⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact L.toFinset_card_le.trans (by simp [L,d.size lt])

end Masks

theorem e6_upper (sys : CoxeterSystem CoxeterMatrix.E₆ W) :
    Nat.card {w // FullyCommutative sys w} ≤ 662 := by
  rw [← e6_count]
  exact (Masks.card_bound sys e6_correct (by rw [e6_count]; decide)).2

theorem e7_upper (sys : CoxeterSystem CoxeterMatrix.E₇ W) :
    Nat.card {w // FullyCommutative sys w} ≤ 2670 := by
  rw [← e7_count]
  exact (Masks.card_bound sys e7_correct (by rw [e7_count]; decide)).2

theorem e8_upper (sys : CoxeterSystem CoxeterMatrix.E₈ W) :
    Nat.card {w // FullyCommutative sys w} ≤ 10846 := by
  rw [← e8_count]
  exact (Masks.card_bound sys e8_correct (by rw [e8_count]; decide)).2


end YiboGaoWeylConvexBalance.Automaton
