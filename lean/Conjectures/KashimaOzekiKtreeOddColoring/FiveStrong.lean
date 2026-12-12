import Conjectures.KashimaOzekiKtreeOddColoring.FiveSeeds

namespace KashimaOzekiKtreeOddColoring.Check.Five

set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-! Triangular tests: for each row deal with itself and later rows.
Split long lists into blocks to bound kernel memory. -/

theorem row9 : Against 5 D r9 (expand 5 ([r9, r18, r11, r12, r21, r25, r13, r14, r17, r26, r29, r28, r30] ++ W)) := by
  apply directed (ids := []) (sh := p9.2) (by decide) hd (by decide +kernel)
  iterate 7
    apply Every.take 90
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row18 : Against 5 D r18 (expand 5 ([r18, r11, r12, r21, r25, r13, r14, r17, r26, r29, r28, r30] ++ W)) := by
  apply directed (ids := []) (sh := p18.2) (by decide) hd (by decide +kernel)
  iterate 7
    apply Every.take 90
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row11 : Against 5 D r11 (expand 5 ([r11, r12, r21, r25, r13, r14, r17, r26, r29, r28, r30] ++ W)) := by
  apply directed (ids := []) (sh := p11.2) (by decide) hd (by decide +kernel)
  iterate 7
    apply Every.take 90
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row12 : Against 5 D r12 (expand 5 ([r12, r21, r25, r13, r14, r17, r26, r29, r28, r30] ++ W)) := by
  apply directed (ids := []) (sh := p12.2) (by decide) hd (by decide +kernel)
  iterate 7
    apply Every.take 90
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row21 : Against 5 D r21 (expand 5 ([r21, r25, r13, r14, r17, r26, r29, r28, r30] ++ W)) := by
  apply directed (ids := []) (sh := p21.2) (by decide) hd (by decide +kernel)
  iterate 7
    apply Every.take 90
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row25 : Against 5 D r25 (expand 5 ([r25, r13, r14, r17, r26, r29, r28, r30] ++ W)) := by
  apply directed (ids := []) (sh := p25.2) (by decide) hd (by decide +kernel)
  iterate 6
    apply Every.take 90
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row13 : Against 5 D r13 (expand 5 ([r13, r14, r17, r26, r29, r28, r30] ++ W)) := by
  apply directed (ids := [484]) (sh := p13.2) (by decide) hd (by decide +kernel)
  iterate 14
    apply Every.take 40
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row14 : Against 5 D r14 (expand 5 ([r14, r17, r26, r29, r28, r30] ++ W)) := by
  apply directed (ids := [420]) (sh := p14.2) (by decide) hd (by decide +kernel)
  iterate 13
    apply Every.take 40
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row17 : Against 5 D r17 (expand 5 ([r17, r26, r29, r28, r30] ++ W)) := by
  apply directed (ids := [604]) (sh := p17.2) (by decide) hd (by decide +kernel)
  iterate 11
    apply Every.take 40
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row26 : Against 5 D r26 (expand 5 ([r26, r29, r28, r30] ++ W)) := by
  apply directed (ids := []) (sh := p26.2) (by decide) hd (by decide +kernel)
  iterate 10
    apply Every.take 40
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row29 : Against 5 D r29 (expand 5 ([r29, r28, r30] ++ W)) := by
  apply directed (ids := []) (sh := p29.2) (by decide) hd (by decide +kernel)
  iterate 8
    apply Every.take 40
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row28 : Against 5 D r28 (expand 5 ([r28, r30] ++ W)) := by
  apply directed (ids := []) (sh := p28.2) (by decide) hd (by decide +kernel)
  iterate 7
    apply Every.take 40
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row30 : Against 5 D r30 (expand 5 ([r30] ++ W)) := by
  apply directed (ids := []) (sh := p30.2) (by decide) hd (by decide +kernel)
  iterate 4
    apply Every.take 40
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

end KashimaOzekiKtreeOddColoring.Check.Five
