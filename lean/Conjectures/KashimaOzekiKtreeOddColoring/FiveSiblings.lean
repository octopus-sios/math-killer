import Conjectures.KashimaOzekiKtreeOddColoring.FiveSeeds

namespace KashimaOzekiKtreeOddColoring.Check.Five

set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-! Merges with an unshielded or exceptional label, then the one-child tests. -/

/-- For the leaf, try the corresponding label in the opposite block
(4 and 7, or 9 and 18). The index calculation only selects a witness. -/
def mate (t : Words) : ℕ :=
  let i := A.idxOf t + 1
  if i ≤ 6 then 1 else if i ≤ 11 then i+5 else if i ≤ 16 then i-5
  else if i ≤ 76 then i+20 else i-20

theorem leafCases : Every (fun t => topTest 5 D r1 [mate t] t) (expand 5 G) := by
  iterate 11
    apply Every.take 8
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem m1 : Every (topTest 5 D r1 (List.range 97)) (expand 5 G) := by
  intro t ht
  have hh := leafCases t ht
  simp only [topTest,hit,Bool.or_eq_true,List.any_eq_true] at hh ⊢
  rcases hh with h|⟨j,hj,h⟩
  · exact Or.inl h
  rw [List.mem_singleton.mp hj] at h
  -- The weak and exceptional blocks are the first 96 entries.
  have bd : A.idxOf t < 96 := by
    have e : A = expand 5 G ++ expand 5 R := by simp [A,Z,H,G,expand_append]
    rw [e,List.idxOf_append_of_mem ht]
    have size : (expand 5 G).length = 96 := by decide +kernel
    rw [← size]
    exact List.idxOf_lt_length_iff.mpr ht
  exact Or.inr ⟨_,List.mem_range.mpr (show mate t < 97 by simp only [mate]; split_ifs <;> omega),h⟩

theorem m2 : Every (topTest 5 D r2 [1]) (expand 5 [r2, r4, r7, r5, r6, r9, r18]) := by
  iterate 6
    apply Every.take 15
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem m4 : Every (topTest 5 D r4 [1]) (expand 5 [r4, r7, r5, r6, r9, r18]) := by
  iterate 5
    apply Every.take 15
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem m7 : Every (topTest 5 D r7 []) (expand 5 [r7, r5, r6, r9, r18]) := by
  iterate 5
    apply Every.take 15
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem m5 : Every (topTest 5 D r5 []) (expand 5 [r5, r6, r9, r18]) := by
  iterate 5
    apply Every.take 15
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem m6 : Every (topTest 5 D r6 []) (expand 5 [r6, r9, r18]) := by
  iterate 3
    apply Every.take 15
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem m9 : Every (topTest 5 D r9 []) (expand 5 [r9, r18]) := by
  iterate 2
    apply Every.take 15
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem m18 : Every (topTest 5 D r18 []) (expand 5 [r18]) := by
  iterate 1
    apply Every.take 15
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem merge : Merges 5 D (expand 5 G) (expand 5 G) := by
  change Merges 5 D (expand 5 [r1, r2, r4, r7, r5, r6, r9, r18]) (expand 5 [r1, r2, r4, r7, r5, r6, r9, r18])
  apply merge_cons (by decide) hd ds (by decide +kernel) m1
  apply merge_cons (by decide) hd ds (by decide +kernel) m2
  apply merge_cons (by decide) hd ds (by decide +kernel) m4
  apply merge_cons (by decide) hd ds (by decide +kernel) m7
  apply merge_cons (by decide) hd ds (by decide +kernel) m5
  apply merge_cons (by decide) hd ds (by decide +kernel) m6
  apply merge_cons (by decide) hd ds (by decide +kernel) m9
  apply merge_cons (by decide) hd ds (by decide +kernel) m18
  exact merge_empty

theorem s1 : soloTest 5 D r1 [2, 3, 4, 5, 6] := by decide +kernel
theorem s2 : soloTest 5 D r2 [11, 17, 22, 27, 32] := by decide +kernel
theorem s4 : soloTest 5 D r4 [117, 122, 127, 132] := by decide +kernel
theorem s7 : soloTest 5 D r7 [1, 137, 142, 147, 152] := by decide +kernel
theorem s5 : soloTest 5 D r5 [76, 112, 177, 193, 209] := by decide +kernel
theorem s6 : soloTest 5 D r6 [72, 76, 237, 253, 269] := by decide +kernel
theorem s9 : soloTest 5 D r9 [] := by decide +kernel
theorem s18 : soloTest 5 D r18 [] := by decide +kernel
theorem s11 : soloTest 5 D r11 [] := by decide +kernel
theorem s12 : soloTest 5 D r12 [] := by decide +kernel
theorem s21 : soloTest 5 D r21 [] := by decide +kernel
theorem s25 : soloTest 5 D r25 [] := by decide +kernel
theorem s13 : soloTest 5 D r13 [] := by decide +kernel
theorem s14 : soloTest 5 D r14 [] := by decide +kernel
theorem s17 : soloTest 5 D r17 [] := by decide +kernel
theorem s26 : soloTest 5 D r26 [] := by decide +kernel
theorem s29 : soloTest 5 D r29 [] := by decide +kernel
theorem s28 : soloTest 5 D r28 [] := by decide +kernel
theorem s30 : soloTest 5 D r30 [] := by decide +kernel

theorem single : Satisfies 5 D A := by
  change Satisfies 5 D (expand 5 [r1, r2, r4, r7, r5, r6, r9, r18, r11, r12, r21, r25, r13, r14, r17, r26, r29, r28, r30])
  apply solo_cons (by decide) hd ds s1
  apply solo_cons (by decide) hd ds s2
  apply solo_cons (by decide) hd ds s4
  apply solo_cons (by decide) hd ds s7
  apply solo_cons (by decide) hd ds s5
  apply solo_cons (by decide) hd ds s6
  apply solo_cons (by decide) hd ds s9
  apply solo_cons (by decide) hd ds s18
  apply solo_cons (by decide) hd ds s11
  apply solo_cons (by decide) hd ds s12
  apply solo_cons (by decide) hd ds s21
  apply solo_cons (by decide) hd ds s25
  apply solo_cons (by decide) hd ds s13
  apply solo_cons (by decide) hd ds s14
  apply solo_cons (by decide) hd ds s17
  apply solo_cons (by decide) hd ds s26
  apply solo_cons (by decide) hd ds s29
  apply solo_cons (by decide) hd ds s28
  apply solo_cons (by decide) hd ds s30
  exact solo_empty

end KashimaOzekiKtreeOddColoring.Check.Five
