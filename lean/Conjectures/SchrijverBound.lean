import Conjectures.Schrijver.Six
import Conjectures.Schrijver.Saving
import Conjectures.Schrijver.Regular
import Conjectures.Schrijver.Triangle
import Conjectures.Schrijver.Matching
import Conjectures.Schrijver.MixedReduction
import Conjectures.Schrijver.Mixed

/-! Schrijver’s Eulerian orientation bound. See
`SchrijverEulerianOrientations.degree_six` (mixed even degrees through six,
including the exact equality criterion),
`SchrijverEulerianOrientations.degree_eight` (mixed even degrees through eight),
`SchrijverEulerianOrientations.regular` (degrees eight and ten),
`SchrijverEulerianOrientations.triangle_free_strict` (through ten),
`SchrijverEulerianOrientations.matching_cut` (matching cut between degree ten
and all smaller even degrees), and
`SchrijverEulerianOrientations.Hex.tournament` (clique constants through
degree ten). -/

namespace SchrijverEulerianOrientations

/-- The clique benchmark in the bound is the actual orientation count. -/
theorem clique_benchmark {V : Type*} [Fintype V] [LinearOrder V] {G : Graph V}
    {s : Finset V} {d : ℕ} (h : Hex.Complete G s) (hc : s.card = d+1) (hd : EvenTo 10 d) :
    c d ^ (d+1) = G.count s := by
  rw [c_pow, Hex.tournament h hc hd]

end SchrijverEulerianOrientations
