import Conjectures.Schrijver.Mix
namespace SchrijverEulerianOrientations.Mix
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem batch400 : Batch 4 (slot 4 false 0) :=
  by decide +kernel

theorem batch410 : Batch 4 (slot 4 true 0) :=
  by decide +kernel

theorem batch500 : Batch 5 (slot 5 false 0) :=
  by decide +kernel

theorem batch510 : Batch 5 (slot 5 true 0) :=
  by decide +kernel

theorem batch600 : Batch 6 (slot 6 false 0) :=
  by decide +kernel

theorem batch610 : Batch 6 (slot 6 true 0) :=
  by decide +kernel

theorem batch700 : Batch 7 (slot 7 false 0) :=
  by decide +kernel

theorem batch710 : Batch 7 (slot 7 true 0) :=
  by decide +kernel

theorem batch800 : Batch 8 (slot 8 false 0) :=
  by decide +kernel

theorem batch810 : Batch 8 (slot 8 true 0) :=
  by decide +kernel

end SchrijverEulerianOrientations.Mix
