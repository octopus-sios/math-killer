import Conjectures.Schrijver.Mix
namespace SchrijverEulerianOrientations.Mix
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem batch111 : Batch 1 (slot 1 true 1) :=
  assemble₁ (by decide +kernel)
    (first_level (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

end SchrijverEulerianOrientations.Mix
