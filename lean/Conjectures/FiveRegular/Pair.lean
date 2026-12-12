import Conjectures.FiveRegular.Chords
import Conjectures.FiveRegular.Rank

namespace FiveRegular.Voltage

open Cyclic (Vert Edge)

theorem pair_cover {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (card : Fintype.card K ≠ 5) (test : PairTest K)
    (d : ℕ) (r : Bool) (s : Edge → Fin d → K)
    (h : (lift (base r) s).Connected 5) : (lift (base r) s).Colorable := by
  refine FiveRegular.Voltage.reduce (I := Fin d) (K := K) r ?_ s h
  intro t ht
  rw [scalar,if_neg card] at ht
  exact color r t (from_pair test r t ht.1 ht.2)

end FiveRegular.Voltage
