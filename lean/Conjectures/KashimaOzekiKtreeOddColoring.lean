import Conjectures.KashimaOzekiKtreeOddColoring.Four
import Conjectures.KashimaOzekiKtreeOddColoring.Five
import Conjectures.KashimaOzekiKtreeOddColoring.Sharp

/-!
# Sharp odd colorings of 4-trees and 5-trees

Kashima and Ozeki, *Odd coloring of k-trees*, Conjecture `conj:ktree`
(arXiv:2504.20573v1), widths four and five. The graph and coloring
definitions are in `Graph`; the two closure certificates are independent
of the Python verifier. The lower bounds are the examples in the source.
-/

namespace KashimaOzekiKtreeOddColoring

/-- Kashima–Ozeki, width four, with no bound on the number of vertices. -/
theorem odd_six {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : KTree G 4) : OddColorable G 6 :=
  Check.Four.proof.color h

/-- Kashima–Ozeki, width five, with no bound on the number of vertices. -/
theorem odd_seven {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : KTree G 5) : OddColorable G 7 :=
  Check.Five.proof.color h

namespace Sharp

theorem sharp_four : KTree (exampleGraph 4) 4 ∧ ¬ OddColorable (exampleGraph 4) 5 :=
  ⟨example_tree _, not_colorable (by decide)⟩

theorem sharp_five : KTree (exampleGraph 5) 5 ∧ ¬ OddColorable (exampleGraph 5) 6 :=
  ⟨example_tree _, not_colorable (by decide)⟩

end Sharp

end KashimaOzekiKtreeOddColoring
