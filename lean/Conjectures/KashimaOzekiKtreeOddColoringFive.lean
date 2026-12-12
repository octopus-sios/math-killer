import Conjectures.KashimaOzekiKtreeOddColoringFiveStrong
import Conjectures.KashimaOzekiKtreeOddColoringFiveWeak
import Conjectures.KashimaOzekiKtreeOddColoringFiveFans
import Conjectures.KashimaOzekiKtreeOddColoringFiveSiblings

/-! The 5-tree theorem, combining the kernel-reduced closure tests. -/

namespace KashimaOzekiKtreeOddColoring.Check.Five

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem weak_pairs : Cross 5 D [] W := by
  change Cross 5 D [] [r1, r2, r4, r7, r5, r6]
  apply cross_cons (by decide) ds (by decide +kernel) row1
  apply cross_cons (by decide) ds (by decide +kernel) row2
  apply cross_cons (by decide) ds (by decide +kernel) row4
  apply cross_cons (by decide) ds (by decide +kernel) row7
  apply cross_cons (by decide) ds (by decide +kernel) row5
  apply cross_cons (by decide) ds (by decide +kernel) row6
  exact cross_nil

theorem shield_pairs : Cross 5 D W H := by
  change Cross 5 D W [r9, r18, r11, r12, r21, r25, r13, r14, r17, r26, r29, r28, r30]
  apply cross_cons (by decide) ds (by decide +kernel) row9
  apply cross_cons (by decide) ds (by decide +kernel) row18
  apply cross_cons (by decide) ds (by decide +kernel) row11
  apply cross_cons (by decide) ds (by decide +kernel) row12
  apply cross_cons (by decide) ds (by decide +kernel) row21
  apply cross_cons (by decide) ds (by decide +kernel) row25
  apply cross_cons (by decide) ds (by decide +kernel) row13
  apply cross_cons (by decide) ds (by decide +kernel) row14
  apply cross_cons (by decide) ds (by decide +kernel) row17
  apply cross_cons (by decide) ds (by decide +kernel) row26
  apply cross_cons (by decide) ds (by decide +kernel) row29
  apply cross_cons (by decide) ds (by decide +kernel) row28
  apply cross_cons (by decide) ds (by decide +kernel) row30
  exact cross_nil

theorem bare : Fits 5 D (branch 5 [0]) :=
  hit_ok (ids := [1]) hd (by decide +kernel)

def proof : Closure 5 := by
  refine build (by decide) D hd term ?_ ?_
  · have m := kill_test kills_rest merge
    intro s hs t ht
    rcases List.mem_cons.mp hs with rfl|hs
    · rw [prod_zero]; exact Fits.refl ht
    rcases List.mem_cons.mp ht with rfl|ht
    · apply Fits.swap; rw [prod_zero]; exact Fits.refl (List.mem_cons_of_mem _ hs)
    exact m s hs t ht
  · intro F hF
    exact complete (join_pair weak_pairs shield_pairs) single (fan_test fan_rest test5 test6)
      light_triples four_or_more F hF bare

end KashimaOzekiKtreeOddColoring.Check.Five

namespace KashimaOzekiKtreeOddColoring

/-- Kashima–Ozeki, width five, with no bound on the number of vertices. -/
theorem odd_seven {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : KTree G 5) : OddColorable G 7 :=
  Check.Five.proof.color h

end KashimaOzekiKtreeOddColoring
