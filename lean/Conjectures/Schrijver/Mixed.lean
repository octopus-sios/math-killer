import Conjectures.Schrijver.Blocks
import Conjectures.Schrijver.Batch100
import Conjectures.Schrijver.Batch101
import Conjectures.Schrijver.Batch110
import Conjectures.Schrijver.Batch111
import Conjectures.Schrijver.Batch112
import Conjectures.Schrijver.Batch200
import Conjectures.Schrijver.Batch210
import Conjectures.Schrijver.Batch211
import Conjectures.Schrijver.BatchThree
import Conjectures.Schrijver.BatchUpper

namespace SchrijverEulerianOrientations
open Mix

set_option maxHeartbeats 1500000 in
theorem mixed_check : Mix.Full := by
  intro j h
  fin_cases j <;> cases h <;> intro k <;> fin_cases k
  · exact batch100
  · exact batch101
  · exact batch110
  · exact batch111
  · exact batch112
  · exact batch200
  · exact batch210
  · exact batch211
  · exact batch300
  · exact batch310
  · exact batch400
  · exact batch410
  · exact batch500
  · exact batch510
  · exact batch600
  · exact batch610
  · exact batch700
  · exact batch710
  · exact batch800
  · exact batch810

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I] {G : Graph V}
  {l u : Finset V} {f g : I → V}

/-- Schrijver (22), mixed even degrees through eight, including equality. -/
theorem degree_eight (h : ∀ i ∈ l, EvenTo 8 (G.deg l i)) : G.Sharp l :=
  Mix.mixed (Mix.close mixed_check) h

/-- The matching-cut theorem; the lower side can mix all smaller even degrees. -/
theorem matching_cut (h : Cut.Bridge G u l f g) (hi : ∀ i ∈ u, G.deg (u ∪ l) i = 10)
    (ht : ∀ i ∈ l, EvenTo 8 (G.deg (u ∪ l) i)) : G.Sharp (u ∪ l) :=
  Mix.matching (Mix.close mixed_check) h hi ht

end SchrijverEulerianOrientations
