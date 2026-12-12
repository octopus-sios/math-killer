import Conjectures.ManickamMiklosSinghi.BoxCount
import Conjectures.ManickamMiklosSinghi.BlockLift

/-!
Seven negative rows suffice for (15,4). If the displayed row were
nonnegative, its ideal together with any of the other indicated ideals
would reach 364. Thus all those other rows must be negative. In each
case they form a fractional cover up to antitone rearrangement.
No lower-dimensional quotas or external data are required.
-/
namespace ManickamMiklosSinghi
namespace Ideals
open Finset

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {x : ℕ → ℝ} (h : Bad 15 4 364 x)
include h

private theorem zero_sum : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 + x 13 + x 14 = 0 := by
  simpa only [sum_range_succ,sum_range_zero,zero_add] using h.total

private theorem sfc71 : value x [15,12,7,1] < 0 := by
  by_contra! hp
  have sfed1 := pair h [15,12,7,1] [15,14,13,1] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sc952 := pair h [15,12,7,1] [12,9,5,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sba62 := pair h [15,12,7,1] [11,10,6,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sb972 := pair h [15,12,7,1] [11,9,7,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sc843 := pair h [15,12,7,1] [12,8,4,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sc753 := pair h [15,12,7,1] [12,7,5,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sb853 := pair h [15,12,7,1] [11,8,5,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sa863 := pair h [15,12,7,1] [10,8,6,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  norm_num [value] at sfed1 sc952 sba62 sb972 sc843 sc753 sb853 sa863
  -- Multiplicities in row order: 4, 1, 1, 2, 1, 2, 1, 3.
  linarith only [zero_sum h, sfed1, sc952, sba62, sb972, sc843, sc753, sb853, sa863,
    h.sorted 2 3 (by decide) (by decide),
    h.sorted 7 8 (by decide) (by decide)]

private theorem sfa71 : value x [15,10,7,1] < 0 := by
  by_contra! hp
  have sfed1 := pair h [15,10,7,1] [15,14,13,1] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sed42 := pair h [15,10,7,1] [14,13,4,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sea52 := pair h [15,10,7,1] [14,10,5,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have se962 := pair h [15,10,7,1] [14,9,6,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sd982 := pair h [15,10,7,1] [13,9,8,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sea43 := pair h [15,10,7,1] [14,10,4,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sc953 := pair h [15,10,7,1] [12,9,5,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sba63 := pair h [15,10,7,1] [11,10,6,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sb973 := pair h [15,10,7,1] [11,9,7,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sb864 := pair h [15,10,7,1] [11,8,6,4] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have dsfc71 := sfc71 h
  norm_num [value] at sfed1 sed42 sea52 se962 sd982 sea43 sc953 sba63 sb973 sb864 dsfc71
  -- Multiplicities in row order: 1, 2, 7, 1, 5, 1, 5, 4, 1, 7, 11.
  linarith only [zero_sum h, sfed1, sed42, sea52, se962, sd982, sea43, sc953, sba63, sb973, sb864, dsfc71,
    h.sorted 1 2 (by decide) (by decide),
    h.sorted 2 3 (by decide) (by decide),
    h.sorted 11 12 (by decide) (by decide)]

private theorem sfb51 : value x [15,11,5,1] < 0 := by
  by_contra! hp
  have sdb62 := pair h [15,11,5,1] [13,11,6,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have scb82 := pair h [15,11,5,1] [12,11,8,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sec43 := pair h [15,11,5,1] [14,12,4,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have se953 := pair h [15,11,5,1] [14,9,5,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sd863 := pair h [15,11,5,1] [13,8,6,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sc963 := pair h [15,11,5,1] [12,9,6,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have se854 := pair h [15,11,5,1] [14,8,5,4] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sd954 := pair h [15,11,5,1] [13,9,5,4] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have dsfa71 := sfa71 h
  norm_num [value] at sdb62 scb82 sec43 se953 sd863 sc963 se854 sd954 dsfa71
  -- Multiplicities in row order: 2, 2, 1, 2, 1, 1, 1, 1, 4.
  linarith only [zero_sum h, sdb62, scb82, sec43, se953, sd863, sc963, se854, sd954, dsfa71,
    h.sorted 2 3 (by decide) (by decide)]

private theorem se962 : value x [14,9,6,2] < 0 := by
  by_contra! hp
  have sfd41 := pair h [14,9,6,2] [15,13,4,1] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sfb61 := pair h [14,9,6,2] [15,11,6,1] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have seb81 := pair h [14,9,6,2] [14,11,8,1] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have seb62 := pair h [14,9,6,2] [14,11,6,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sf972 := pair h [14,9,6,2] [15,9,7,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sda82 := pair h [14,9,6,2] [13,10,8,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sca53 := pair h [14,9,6,2] [12,10,5,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have se863 := pair h [14,9,6,2] [14,8,6,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sd963 := pair h [14,9,6,2] [13,9,6,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sc973 := pair h [14,9,6,2] [12,9,7,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sd854 := pair h [14,9,6,2] [13,8,5,4] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have dsfa71 := sfa71 h
  norm_num [value] at sfd41 sfb61 dsfa71 seb81 seb62 sf972 sda82 sca53 se863 sd963 sc973 sd854
  -- Multiplicities in row order: 2, 1, 2, 3, 4, 3, 1, 5, 1, 2, 3, 3.
  linarith only [zero_sum h, sfd41, sfb61, dsfa71, seb81, seb62, sf972, sda82, sca53, se863, sd963, sc973, sd854,
    h.sorted 2 3 (by decide) (by decide)]

private theorem sed43 : value x [14,13,4,3] < 0 := by
  by_contra! hp
  have sf861 := pair h [14,13,4,3] [15,8,6,1] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have seb61 := pair h [14,13,4,3] [14,11,6,1] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sda71 := pair h [14,13,4,3] [13,10,7,1] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have scb91 := pair h [14,13,4,3] [12,11,9,1] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sfe42 := pair h [14,13,4,3] [15,14,4,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sf752 := pair h [14,13,4,3] [15,7,5,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sea52 := pair h [14,13,4,3] [14,10,5,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sd862 := pair h [14,13,4,3] [13,8,6,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sc962 := pair h [14,13,4,3] [12,9,6,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  norm_num [value] at sf861 seb61 sda71 scb91 sfe42 sf752 sea52 sd862 sc962
  -- Multiplicities in row order: 3, 1, 3, 7, 2, 3, 5, 5, 1.
  linarith only [zero_sum h, sf861, seb61, sda71, scb91, sfe42, sf752, sea52, sd862, sc962,
    h.sorted 0 1 (by decide) (by decide),
    h.sorted 1 2 (by decide) (by decide),
    h.sorted 2 3 (by decide) (by decide),
    h.sorted 5 6 (by decide) (by decide)]

private theorem sec42 : value x [14,12,4,2] < 0 := by
  by_contra! hp
  have sfb71 := pair h [14,12,4,2] [15,11,7,1] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sfa81 := pair h [14,12,4,2] [15,10,8,1] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have scb82 := pair h [14,12,4,2] [12,11,8,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sda53 := pair h [14,12,4,2] [13,10,5,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sc873 := pair h [14,12,4,2] [12,8,7,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sd954 := pair h [14,12,4,2] [13,9,5,4] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sca54 := pair h [14,12,4,2] [12,10,5,4] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sc864 := pair h [14,12,4,2] [12,8,6,4] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have dsed43 := sed43 h
  have dse962 := se962 h
  norm_num [value] at sfb71 sfa81 scb82 sda53 sc873 sd954 sca54 sc864 dsed43 dse962
  -- Multiplicities in row order: 3, 1, 1, 2, 1, 1, 1, 1, 1, 3.
  linarith only [zero_sum h, sfb71, sfa81, scb82, sda53, sc873, sd954, sca54, sc864, dsed43, dse962]

private theorem sc874 : value x [12,8,7,4] < 0 := by
  by_contra! hp
  have sf961 := pair h [12,8,7,4] [15,9,6,1] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have seb61 := pair h [12,8,7,4] [14,11,6,1] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sea71 := pair h [12,8,7,4] [14,10,7,1] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sdc81 := pair h [12,8,7,4] [13,12,8,1] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sf942 := pair h [12,8,7,4] [15,9,4,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sf852 := pair h [12,8,7,4] [15,8,5,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have se952 := pair h [12,8,7,4] [14,9,5,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have sda62 := pair h [12,8,7,4] [13,10,6,2] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  have scb73 := pair h [12,8,7,4] [12,11,7,3] (by simp <;> decide) (by simp <;> decide)
    (by decide +kernel) hp
  norm_num [value] at sf961 seb61 sea71 sdc81 sf942 sf852 se952 sda62 scb73
  -- Multiplicities in row order: 1, 1, 1, 1, 1, 2, 2, 3, 3.
  linarith only [zero_sum h, sf961, seb61, sea71, sdc81, sf942, sf852, se952, sda62, scb73,
    h.sorted 1 2 (by decide) (by decide),
    h.sorted 2 3 (by decide) (by decide),
    h.sorted 5 6 (by decide) (by decide),
    h.sorted 6 7 (by decide) (by decide)]

private theorem contradiction15 : False := by
  have sea72 := single h [14,10,7,2] (by simp <;> decide)
    (by decide +kernel)
  have sda63 := single h [13,10,6,3] (by simp <;> decide)
    (by decide +kernel)
  have sd983 := single h [13,9,8,3] (by simp <;> decide)
    (by decide +kernel)
  have sca74 := single h [12,10,7,4] (by simp <;> decide)
    (by decide +kernel)
  have dse962 := se962 h
  have dsec42 := sec42 h
  have dsfb51 := sfb51 h
  have dsc874 := sc874 h
  norm_num [value] at sea72 sda63 sd983 sca74 dse962 dsec42 dsfb51 dsc874
  -- Multiplicities in row order: 1, 2, 2, 1, 2, 1, 4, 2.
  linarith only [zero_sum h, sea72, sda63, sd983, sca74, dse962, dsec42, dsfb51, dsc874]

end Ideals

theorem mms_15_4 : MMSHolds 15 4 :=
  Ideals.mms (t:=364) (by decide) (by decide) fun _ h => Ideals.contradiction15 h

theorem mms_30_8 : MMSHolds 30 8 :=
  mms_block_lift 2 (by decide) (by decide) (by decide) mms_15_4

theorem g_30_8 : ExactMinimum 30 8 1560780 := by
  have he : (30-1).choose (8-1) = 1560780 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial]
  rw [← he]
  exact exact_of_mms (by decide) (by decide) mms_30_8

end ManickamMiklosSinghi
