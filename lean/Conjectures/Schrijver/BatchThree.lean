import Conjectures.Schrijver.Mix
namespace SchrijverEulerianOrientations.Mix
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem batch300 : Batch 3 (slot 3 false 0) :=
  assemble₃ (by decide +kernel) (by decide +kernel)

theorem batch310 : Batch 3 (slot 3 true 0) :=
  assemble₃ (by decide +kernel) (by decide +kernel)

end SchrijverEulerianOrientations.Mix
