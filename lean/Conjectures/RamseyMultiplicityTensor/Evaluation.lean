import Conjectures.RamseyMultiplicityTensor.Graphs
import Conjectures.RamseyMultiplicityTensor.CertA
import Conjectures.RamseyMultiplicityTensor.CertD
import Conjectures.RamseyMultiplicityTensor.CertO
import Conjectures.RamseyMultiplicityTensor.CertW
import Conjectures.RamseyMultiplicityTensor.Pack
import Conjectures.RamseyMultiplicityTensor.Floor

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false


theorem exactV4 : rooted V4 = 679433162988741019 / 22543424343244800000 := by
  unfold V4
  rw [count _ _ (vCover false), show (2:ℕ)^4 = 16 by rfl]
  have hr : ∀ i t, fraction 1 (row false i t) (row false i t) (blue false i t) := by
    intro i t; simp [fraction, blue]
  have vp := fractions.p' hr 16
  rw [Ap] at vp
  have vj := fractions.j' hr 16
  rw [Aj] at vj
  have vh := fractions.h' hr 16
  rw [Ah] at vh
  have vl := fractions.l' hr 16
  rw [Al] at vl
  have vr := fractions.r' hr 16
  rw [Ar] at vr
  have ve := fractions.e' hr 16
  rw [Ae] at ve
  have vc := fractions.c' hr 16
  rw [Acert] at vc
  have vf := fractions.f' hr 16 (nz (row false))
  rw [Af] at vf
  unfold fraction at vp vj vh vl vr ve vc vf
  rw [vp, vj, vh, vl, vr, ve, vc, vf]
  norm_num [result, value]

theorem exactV5 : rooted V5 = 7863804753128183 / 260919263232000000 := by
  unfold V5
  rw [count _ _ (vCover true), show (2:ℕ)^5 = 32 by rfl]
  have hr : ∀ i t, fraction 1 (row true i t) (row true i t) (blue true i t) := by
    intro i t; simp [fraction, blue]
  have vp := fractions.p' hr 32
  rw [Dp] at vp
  have vj := fractions.j' hr 32
  rw [Dj] at vj
  have vh := fractions.h' hr 32
  rw [Dh] at vh
  have vl := fractions.l' hr 32
  rw [Dl] at vl
  have vr := fractions.r' hr 32
  rw [Dr] at vr
  have ve := fractions.e' hr 32
  rw [De] at ve
  have vc := fractions.c' hr 32
  rw [Dc] at vc
  have vf := fractions.f' hr 32 (nz (row true))
  rw [Df] at vf
  unfold fraction at vp vj vh vl vr ve vc vf
  rw [vp, vj, vh, vl, vr, ve, vc, vf]
  norm_num [result, value]

private theorem getp (g d : ℝ) :
    pSum 16 (wrow g d) =
      7 * g^0 * d^0 + 96 * g^1 * d^0 + 9 * g^0 * d^1 := by
  have t := (grading g d).p' (wpack g d) 16 (by decide)
  rw [Wp, Op] at t
  have m0 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 1) 0 (by decide)).scale 7
  have m1 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 1) 1 (by decide)).scale 96
  have m7 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 1) 7 (by decide)).scale 9
  have v := ((m0.add m1).add m7)
  have eq := Terms.unique t v (by decide) (by decide)
  rw [eq]
  norm_num [mon]

private theorem getj (g d : ℝ) :
    jSum 16 (wrow g d) =
      49 * g^0 * d^0 + 768 * g^2 * d^0 + 126 * g^0 * d^1 + 81 * g^0 * d^2 := by
  have t := (grading g d).j' (wpack g d) 16 (by decide)
  rw [Wj, Oj] at t
  have m0 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 2) 0 (by decide)).scale 49
  have m2 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 2) 2 (by decide)).scale 768
  have m7 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 2) 7 (by decide)).scale 126
  have m14 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 2) 14 (by decide)).scale 81
  have v := (((m0.add m2).add m7).add m14)
  have eq := Terms.unique t v (by decide) (by decide)
  rw [eq]
  norm_num [mon]

private theorem geth (g d : ℝ) :
    hSum 16 (wrow g d) =
      49 * g^0 * d^0 + 4608 * g^2 * d^0 + 126 * g^0 * d^1 + 81 * g^0 * d^2 := by
  have t := (grading g d).h' (wpack g d) 16 (by decide)
  rw [Wh, Oh] at t
  have m0 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 2) 0 (by decide)).scale 49
  have m2 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 2) 2 (by decide)).scale 4608
  have m7 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 2) 7 (by decide)).scale 126
  have m14 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 2) 14 (by decide)).scale 81
  have v := (((m0.add m2).add m7).add m14)
  have eq := Terms.unique t v (by decide) (by decide)
  rw [eq]
  norm_num [mon]

private theorem getl (g d : ℝ) :
    lSum 16 (wrow g d) =
      96768 * g^2 * d^0 + 491520 * g^3 * d^0 + 124416 * g^2 * d^1 := by
  have t := (grading g d).l' (wpack g d) 16 (by decide)
  rw [Wl, Ol] at t
  have m2 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 3) 2 (by decide)).scale 96768
  have m3 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 3) 3 (by decide)).scale 491520
  have m9 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 3) 9 (by decide)).scale 124416
  have v := ((m2.add m3).add m9)
  have eq := Terms.unique t v (by decide) (by decide)
  rw [eq]
  norm_num [mon]; ring

private theorem getr (g d : ℝ) :
    rSum 16 (wrow g d) =
      1440 * g^2 * d^0 + 864 * g^2 * d^1 := by
  have t := (grading g d).r' (wpack g d) 16 (by decide)
  rw [Wr, Or] at t
  have m2 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 3) 2 (by decide)).scale 1440
  have m9 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 3) 9 (by decide)).scale 864
  have v := (m2.add m9)
  have eq := Terms.unique t v (by decide) (by decide)
  rw [eq]
  norm_num [mon]; ring

private theorem gete (g d : ℝ) :
    eSum 16 (wrow g d) =
      3360 * g^2 * d^0 + 46080 * g^3 * d^0 + 6336 * g^2 * d^1 + 27648 * g^3 * d^1 + 2592 * g^2 * d^2 := by
  have t := (grading g d).e' (wpack g d) 16 (by decide)
  rw [We, Oe] at t
  have m2 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 4) 2 (by decide)).scale 3360
  have m3 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 4) 3 (by decide)).scale 46080
  have m9 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 4) 9 (by decide)).scale 6336
  have m10 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 4) 10 (by decide)).scale 27648
  have m16 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 4) 16 (by decide)).scale 2592
  have v := ((((m2.add m3).add m9).add m10).add m16)
  have eq := Terms.unique t v (by decide) (by decide)
  rw [eq]
  norm_num [mon]; ring

private theorem getc (g d : ℝ) :
    cSum 16 (wrow g d) =
      181 * g^0 * d^0 + 5568 * g^2 * d^0 + 104448 * g^4 * d^0 + 648 * g^0 * d^1 + 10368 * g^2 * d^1 + 1674 * g^0 * d^2 + 8640 * g^2 * d^2 + 1152 * g^0 * d^3 + 441 * g^0 * d^4 := by
  have t := (grading g d).c' (wpack g d) 16 (by decide)
  rw [Wc, Oc] at t
  have m0 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 4) 0 (by decide)).scale 181
  have m2 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 4) 2 (by decide)).scale 5568
  have m4 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 4) 4 (by decide)).scale 104448
  have m7 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 4) 7 (by decide)).scale 648
  have m9 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 4) 9 (by decide)).scale 10368
  have m14 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 4) 14 (by decide)).scale 1674
  have m16 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 4) 16 (by decide)).scale 8640
  have m21 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 4) 21 (by decide)).scale 1152
  have m28 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 4) 28 (by decide)).scale 441
  have v := ((((((((m0.add m2).add m4).add m7).add m9).add m14).add m16).add m21).add m28)
  have eq := Terms.unique t v (by decide) (by decide)
  rw [eq]
  norm_num [mon]; ring

private theorem getf (g d : ℝ) :
    fSum 16 (nz (wrow 1 1)) (wrow g d) =
      7200 * g^4 * d^0 + 8640 * g^4 * d^1 + 2592 * g^4 * d^2 := by
  have t := (grading g d).f' (wpack g d) 16 (nz (wrow 1 1)) (by decide)
  rw [Wf, Of] at t
  have m4 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 6) 4 (by decide)).scale 7200
  have m11 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 6) 11 (by decide)).scale 8640
  have m18 := (Terms.mono (a := mon g d) (P := fun i => i%7 ≤ 6) 18 (by decide)).scale 2592
  have v := ((m4.add m11).add m18)
  have eq := Terms.unique t v (by decide) (by decide)
  rw [eq]
  norm_num [mon]; ring

/-- The polynomial is proved from the weighted rule, not assumed. -/
theorem exactW (g d : ℝ) : rooted (W g d) = poly g d / 3072^3 := by
  unfold W
  rw [count _ _ (wCover (1-g) (1-d)), show (2:ℕ)^4 = 16 by rfl]
  rw [getp, getj, geth, getl, getr, gete, getc, getf]
  unfold result value poly
  norm_num
  ring

end RamseyTensor
