import Conjectures.Schrijver.Mix
namespace SchrijverEulerianOrientations.Mix
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem batch100 : Batch 1 (slot 1 false 0) :=
  assemble₁ (by decide +kernel)
    (first_level (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

end SchrijverEulerianOrientations.Mix
