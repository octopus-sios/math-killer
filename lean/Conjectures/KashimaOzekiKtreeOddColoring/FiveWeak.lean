import Conjectures.KashimaOzekiKtreeOddColoring.FiveSeeds

namespace KashimaOzekiKtreeOddColoring.Check.Five

set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-! Triangular tests: for each row deal with itself and later rows.
Split long lists into blocks to bound kernel memory. -/

theorem row1 : Against 5 D r1 (expand 5 [r1, r2, r4, r7, r5, r6]) := by
  apply directed (ids := [2, 3, 38, 309, 310, 311]) (sh := []) (by decide) hd (by decide +kernel)
  iterate 4
    apply Every.take 12
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row2 : Against 5 D r2 (expand 5 [r2, r4, r7, r5, r6]) := by
  apply directed (ids := [173, 360, 405, 406, 407]) (sh := []) (by decide) hd (by decide +kernel)
  iterate 9
    apply Every.take 6
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row4 : Against 5 D r4 (expand 5 [r4, r7, r5, r6]) := by
  apply directed (ids := []) (sh := []) (by decide) hd (by decide +kernel)
  iterate 8
    apply Every.take 6
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row7 : Against 5 D r7 (expand 5 [r7, r5, r6]) := by
  apply directed (ids := []) (sh := []) (by decide) hd (by decide +kernel)
  iterate 7
    apply Every.take 6
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row5 : Against 5 D r5 (expand 5 [r5, r6]) := by
  apply directed (ids := []) (sh := []) (by decide) hd (by decide +kernel)
  iterate 13
    apply Every.take 3
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem row6 : Against 5 D r6 (expand 5 [r6]) := by
  apply directed (ids := []) (sh := []) (by decide) hd (by decide +kernel)
  iterate 6
    apply Every.take 3
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

end KashimaOzekiKtreeOddColoring.Check.Five
