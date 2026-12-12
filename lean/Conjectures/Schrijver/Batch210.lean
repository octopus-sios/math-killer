import Conjectures.Schrijver.Mix
namespace SchrijverEulerianOrientations.Mix
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem batch210 : Batch 2 (slot 2 true 0) :=
  assemble₂ (by decide +kernel) (by decide +kernel) (by decide +kernel)

end SchrijverEulerianOrientations.Mix
