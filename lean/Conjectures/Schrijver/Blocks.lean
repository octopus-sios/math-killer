import Conjectures.Schrijver.Reflection
namespace SchrijverEulerianOrientations.Mix
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem lengths : ∀ a : Fin 8, ∀ h : Bool,
    (short (a.val+1) h).length ≤ 600*count (a.val+1) h := by
  intro i h
  fin_cases i <;> cases h <;> decide +kernel

theorem in_part {a : Fin 8} {h : Bool} {s : Rec} (hs : s ∈ short (a.val+1) h) :
    ∃ i : Fin (count (a.val+1) h), s ∈ part (a.val+1) h i.val := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hs
  have := lengths a h
  refine ⟨⟨j/600,by omega⟩,?_⟩
  apply List.mem_iff_getElem.mpr
  unfold part
  refine ⟨j%600, by simp only [List.length_take,List.length_drop]; omega,?_⟩
  rw [List.getElem_take,List.getElem_drop]
  simpa only [Nat.div_add_mod] using he

theorem slot_lengths : ∀ a : Fin 8, ∀ h : Bool,
    ((short (a.val+1) h).filter keep).length ≤ 600*slots (a.val+1) h := by
  intro i h
  fin_cases i <;> cases h <;> decide +kernel

theorem in_slot {a : Fin 8} {h : Bool} {s : Rec} (hs : s ∈ (short (a.val+1) h).filter keep) :
    ∃ i : Fin (slots (a.val+1) h), s ∈ slot (a.val+1) h i.val := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hs
  have := slot_lengths a h
  refine ⟨⟨j/600,by omega⟩,?_⟩
  apply List.mem_iff_getElem.mpr
  unfold slot
  refine ⟨j%600, by simp only [List.length_take,List.length_drop]; omega,?_⟩
  rw [List.getElem_take,List.getElem_drop]
  simpa only [Nat.div_add_mod] using he

theorem part_valid : ∀ a : Fin 8, ∀ h : Bool, ∀ s ∈ short (a.val+1) h,
    valid (a.val+1) s := by
  unfold valid
  intro i h
  fin_cases i <;> cases h <;> decide +kernel

theorem keep_other {s : Rec} (h : ¬keep (norm s)) : keep (norm (mirror s)) := by
  have he : norm (mirror s) = mirror (norm s) := by
    obtain ⟨z,q,p⟩ := s
    cases z <;> rfl
  rw [he,keep,twice,Nat.ble_eq]
  rw [keep,Nat.ble_eq] at h
  omega

theorem safe_full (hh : Full) (i : Fin 8) {s} (hs : valid (i.val+1) s) :
    Safe (i.val+1) s := by
  have aux {t} (ht : valid (i.val+1) t) (hk : keep (norm t)) : Safe (i.val+1) t := by
    obtain ⟨j,hj⟩ := in_slot (a := i) (List.mem_filter.mpr ⟨norm_mem ht,hk⟩)
    exact safe_norm ((hh i t.high j).1 _ hj)
  by_cases hk : keep (norm s)
  · exact aux hs hk
  exact safe_mirror (aux (valid_mirror hs) (keep_other hk))

theorem row_full (hh : Full) (i j : Fin 8) (hl : j.val+1 ≤ i.val+1) {s t}
    (hs : valid (i.val+1) s) (ht : valid (j.val+1) t)
    (he : ¬(exactLow s ∧ exactLow t)) (hk : keep (norm t)) :
    Row (i.val+1) (j.val+1) s t := by
  obtain ⟨u,hu⟩ := in_part (a := i) (norm_mem hs)
  obtain ⟨v,hv⟩ := in_slot (a := j) (List.mem_filter.mpr ⟨norm_mem ht,hk⟩)
  have hu' : ∀ r ∈ part (i.val+1) s.high u.val, Safe (i.val+1) r := by
    intro r hr
    exact safe_full hh i (part_valid i s.high _ (List.mem_of_mem_drop (List.mem_of_mem_take hr)))
  have hv' := (hh j t.high v).1
  obtain ⟨x,y⟩ := (hh j t.high v).2 i hl s.high u
  apply row_norm
  by_cases hj : exactLow t
  · have hi : ¬exactLow s := fun h => he ⟨h,hj⟩
    exact rows_of_test (fun _ hl => hu' _ (List.mem_filter.mp hl).1)
      (fun _ hl => hv' _ (List.mem_filter.mp hl).1) y
      (List.mem_filter.mpr ⟨hu,by simp [pure_norm,hi]⟩)
      (List.mem_filter.mpr ⟨hv,by rw [pure_norm]; exact hj⟩) (high_norm s)
  exact rows_of_test hu' (fun _ hl => hv' _ (List.mem_filter.mp hl).1) x hu
    (List.mem_filter.mpr ⟨hv,by simp [pure_norm,hj]⟩) (high_norm s)

theorem close (hh : Full) : Checks := by
  constructor
  · rintro (_|a) hp s h
    · omega
    exact safe_full hh ⟨a,by have := (cover h).2; omega⟩ h
  rintro (_|a) (_|b) hp hl s t hs ht he <;> try omega
  let i : Fin 8 := ⟨a,by have := (cover hs).2; omega⟩
  let j : Fin 8 := ⟨b,by have := (cover ht).2; omega⟩
  by_cases hk : keep (norm t)
  · exact row_full hh i j hl hs ht he hk
  exact row_mirror (row_full hh i j hl (valid_mirror hs) (valid_mirror ht)
    (by simpa only [pure_mirror] using he) (keep_other hk))

end SchrijverEulerianOrientations.Mix
