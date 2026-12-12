import Conjectures.Sheehan.Book

/-! # The empty-interior case at binary joins -/

namespace Sheehan.Sheet
open Cube Finset

def unchanged (a : Block) : Bool :=
  a.main.rows.all fun r =>
    compatible a.d r.key && !(dead a.bag r.key) && same (combine r.key blank) r.key

set_option maxHeartbeats 6000000 in
lemma regularRows : classes.all unchanged := by decide +kernel

lemma right_blank {a : Block} {p} (ha : entries catalogue a) (hp : In a.main p) :
    screen a.boundary (merge a.d p (table ∅ a.boundary)) = p := by
  obtain ⟨i,hi,rfl⟩ := hp
  have rows := List.all_eq_true.mp regularRows a ((listed a).mp ha)
  funext f
  rw [← empty_rows]
  unfold screen merge Panel.atCol eval
  apply congrArg List.sum
  apply (List.map_inj_left.mpr ?_)
  intro r hr
  have h := List.all_eq_true.mp rows _ hr
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
  have leg := (compatible_iff _ _).mp h.1.1
  have nd := mt (dead_correct a.bag r.key).mpr (Bool.eq_false_iff.mp h.1.2)
  have eq := congrArg Entry.sig (same_eq h.2)
  rw [combine_correct] at eq
  have z : blank.sig.d = 0 := rfl
  change ¬ Dead a.boundary r.key.sig at nd
  simp [meaning,z,leg,eq,nd]

lemma inactive {a : Block} (ha : entries catalogue a) :
    a ∈ classes.drop 6 ∨ ∃ n : Fin 6, a = vacant n.val := by
  have h := (listed _).mp ha
  have e := List.take_append_drop 6 classes
  rw [← e,List.mem_append] at h
  rcases h with h|h
  · change a ∈ [vacant 0,vacant 1,vacant 2,vacant 3,vacant 4,vacant 5] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    right
    rcases h with h|h|h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
  exact .inl h

lemma blank_unique {n : ℕ} {p} (h : In (vacant n).main p) :
    p = table ∅ (vacant n).boundary := by
  obtain ⟨i,hi,rfl⟩ := h
  obtain ⟨j,hj,h⟩ := vac_member n
  have : i = j := by
    change i < 1 at hi
    change j < 1 at hj
    omega
  rwa [this]

lemma self_cover {a : Block} {p} (ha : entries catalogue a) (hp : In a.main p) :
    Covered (chosen catalogue a.boundary a.d) p := by
  have mem := in_book ha hp 1
  rw [move_id,push_id] at mem
  simp at mem
  obtain ⟨i,hi,rfl⟩ := hp
  intro f h
  exact ⟨_,mem,stable _ _,atomic _ _,h.1,fun _ => min_le_right ..⟩

end Sheehan.Sheet
