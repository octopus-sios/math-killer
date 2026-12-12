import Conjectures.YiboGaoWeylConvexBalance.HeapWords
import Conjectures.YiboGaoWeylConvexBalance.Shapes

/-!
# Fully commutative intervals, heaps and balance

Positions are indexed in word order (starting at zero), so generating
relations point from later positions to earlier ones. This is the left
weak order convention. The bijection below matches *each* inversion cut
to the corresponding ideal-membership cut.
-/

namespace YiboGaoWeylConvexBalance.Cuts

open CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

open Ideals
noncomputable section
open Classical

/-- Edges generating the heap order. Reflexive loops are unnecessary. -/
def heap (M : CoxeterMatrix B) (a : List B) : Edges (Fin a.length) :=
  fun j i => decide (i < j ∧ M (a.get i) (a.get j) ≠ 2)

def wall (a : List B) (i : Fin a.length) :=
  (cs.rightInvSeq a)[i.val]'(by simp [i.isLt])

theorem mem_wall (a : List B) (i : Fin a.length) :
    wall cs a i ∈ cs.rightInvSeq a := List.getElem_mem (by simp [i.isLt])

theorem exists_wall {a : List B} {t : W} (h : t ∈ cs.rightInvSeq a) :
    ∃ i, wall cs a i = t := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i,by simpa using hi⟩,e⟩

theorem wall_injective {a : List B} (ra : cs.IsReduced a) :
    Function.Injective (wall cs a) := by
  intro i j h
  exact Fin.ext ((IsReduced.nodup_rightInvSeq cs ra).getElem_inj_iff.mp h)

theorem selected_iff_closed (a : List B) (P : W → Prop) :
    Selected cs P a ↔ Closed (heap M a) (fun i => decide (P (wall cs a i))) := by
  simp only [Selected,tagged,List.pairwise_iff_getElem, List.getElem_zip,
    Closed,heap,decide_eq_true_eq]
  constructor
  · intro h j i he hp
    exact h i j (by simp [i.isLt]) (by simp [j.isLt]) he.1 hp he.2
  · intro h i j hi hj lt hp dep
    exact h ⟨j,by simpa using hj⟩ ⟨i,by simpa using hi⟩ ⟨lt,dep⟩ hp

abbrev Interval (w : W) := {v // Below cs w v}

variable {a : List B}

def toIdeal (ra : cs.IsReduced a) (fc : FullyCommutative cs (cs.wordProd a)) (v : Interval cs (cs.wordProd a)) : Ideal (heap M a) :=
  ⟨fun i => decide (cs.IsRightInversion v.val (wall cs a i)),
    (selected_iff_closed cs a (cs.IsRightInversion v.val)).mp (selected_below cs ra fc v.property)⟩

variable (ra : cs.IsReduced a) (fc : FullyCommutative cs (cs.wordProd a))

theorem toIdeal_bijective : Function.Bijective (toIdeal cs ra fc) := by
  constructor
  · intro v u h
    apply Subtype.ext
    apply rightInversions_separate cs
    intro t
    by_cases ht : cs.IsRightInversion (cs.wordProd a) t
    · obtain ⟨i,rfl⟩ := exists_wall cs ((rightInvSeq_iff cs ra t).mpr ht)
      have eq := congrArg (fun I : Ideal (heap M a) => I.val i) h
      simpa only [toIdeal,decide_eq_true_eq] using (Bool.eq_iff_iff.mp eq)
    · exact iff_of_false (fun hv => ht (below_inversions cs v.property hv))
        (fun hu => ht (below_inversions cs u.property hu))
  · intro I
    let P (t : W) := ∃ i, wall cs a i = t ∧ I.val i = true
    have pe (i) : P (wall cs a i) ↔ I.val i = true := by
      constructor
      · rintro ⟨j,h,e⟩; rwa [← wall_injective cs ra h]
      · exact fun h => ⟨i,rfl,h⟩
    have sel : Selected cs P a := by
      rw [selected_iff_closed]
      simp only [Closed,pe,decide_eq_true_eq]
      exact I.property
    obtain ⟨v,hv,mem⟩ := realize_selected cs ra sel
    refine ⟨⟨v,hv⟩,Subtype.ext (funext fun i => ?_)⟩
    apply Bool.eq_iff_iff.mpr
    simp [toIdeal,mem,mem_wall,pe]

def intervalIdeals : Interval cs (cs.wordProd a) ≃ Ideal (heap M a) :=
  Equiv.ofBijective (toIdeal cs ra fc) (toIdeal_bijective cs ra fc)

theorem intervalIdeals_apply (v : Interval cs (cs.wordProd a)) (i : Fin a.length) :
    (intervalIdeals cs ra fc v).val i = true ↔ cs.IsRightInversion v.val (wall cs a i) :=
  by simp [intervalIdeals,toIdeal]

/-- Counts of true and false sides of a reflection cut. -/
def cutCount (C : W → Prop) (t : W) (b : Bool) :=
  Nat.card {v : Subtype C // decide (cs.IsRightInversion v.val t) = b}

def minority (C : W → Prop) (t : W) := min (cutCount cs C t true) (cutCount cs C t false)

/-- The maximum minority fraction over reflections equals 1/3. -/
def BalanceThird (C : W → Prop) : Prop :=
  0 < Nat.card (Subtype C) ∧
  (∀ t, cs.IsReflection t → 3 * minority cs C t ≤ Nat.card (Subtype C)) ∧
    ∃ t, cs.IsReflection t ∧ 3 * minority cs C t = Nat.card (Subtype C)

include ra fc in
theorem wallCount (i : Fin a.length) (b : Bool) :
    cutCount cs (Below cs (cs.wordProd a)) (wall cs a i) b = side (heap M a) i b :=
  Nat.card_congr (Equiv.subtypeEquiv (intervalIdeals cs ra fc) fun _ => Iff.rfl)

include ra in
theorem otherCount {t : W} (ht : t ∉ cs.rightInvSeq a) :
    minority cs (Below cs (cs.wordProd a)) t = 0 := by
  have z : cutCount cs (Below cs (cs.wordProd a)) t true = 0 := by
    refine Nat.card_eq_zero.mpr (.inl ⟨fun v => ?_⟩)
    exact ht ((rightInvSeq_iff cs ra t).mpr
      (below_inversions cs v.val.property (of_decide_eq_true v.property)))
  rw [minority,z,Nat.zero_min]

include ra fc in
/-- Equality of the actual reflection balance with 1/3 iff equality
of the order-ideal balance with 1/3. No finite-type hypothesis. -/
theorem interval_oneThird_iff :
    BalanceThird cs (Below cs (cs.wordProd a)) ↔ OneThird (heap M a) := by
  have n : Nat.card (Interval cs (cs.wordProd a)) = total (heap M a) :=
    Nat.card_congr (intervalIdeals cs ra fc)
  have sc (i : Fin a.length) :
      3 * minority cs (Below cs (cs.wordProd a)) (wall cs a i) = score (heap M a) i := by
    simp only [minority,wallCount cs ra fc,score]
  have refl (i : Fin a.length) := cs.isReflection_of_mem_rightInvSeq a (mem_wall cs a i)
  unfold Interval at n
  unfold BalanceThird OneThird
  rw [n]
  constructor
  · rintro ⟨pos,gap,t,_,eq⟩
    refine ⟨pos,fun i => (sc i) ▸ gap _ (refl i),?_⟩
    by_cases h : t ∈ cs.rightInvSeq a
    · obtain ⟨i,rfl⟩ := exists_wall cs h
      exact ⟨i,(sc i).symm.trans eq⟩
    rw [otherCount cs ra h] at eq
    omega
  · rintro ⟨pos,gap,i,eq⟩
    refine ⟨pos,?_,_,refl i,(sc i).trans eq⟩
    intro t _
    by_cases h : t ∈ cs.rightInvSeq a
    · obtain ⟨j,rfl⟩ := exists_wall cs h
      rw [sc]; exact gap j
    rw [otherCount cs ra h]; omega

include ra fc in
/-- All componentwise dualized template unions suffice in the group. -/
theorem template_interval (h : TemplateUnion (heap M a)) :
    BalanceThird cs (Below cs (cs.wordProd a)) :=
  (interval_oneThird_iff cs ra fc).mpr (templateUnion_oneThird h)

end

end YiboGaoWeylConvexBalance.Cuts
