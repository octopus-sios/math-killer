import Conjectures.ManickamMiklosSinghi.SteinBridge

/-!
Comparison between the two crossings of a test function with a
central bridge. The single-variable polynomial certificate uses
nonnegative Bernstein terms on the whole interval at once.
-/
namespace ManickamMiklosSinghi.Stein
noncomputable section

def bridgeScale (a : ℝ) :=
  (2/3)*right (a+7/10)*(U a)^3 / (1+7/15*a)

def margin (a : ℝ) :=
  99/50 * D (14/5) (5/2) (2*a)*N (2*a-7/10)*(U a)^3*(a+5/2) -
  (2*a+16/5+7/15*(5/2-4/5*a))*D (9/5) (3/2) (a+7/10)*(1+7/15*a)

set_option maxHeartbeats 3000000 in
private theorem margin_pos {a : ℝ} (ha : 1/3 ≤ a) (ha' : a ≤ 11/6) :
    0 < margin a := by
  let t := (a-1/3)*(2/3)
  have ht : 0 ≤ t := by unfold t; linarith
  have ht' : 0 ≤ 1-t := by unfold t; linarith
  apply pos_of_mul_pos_right (a := (391820820480000000:ℝ))
  · have he : 391820820480000000*margin a =
      1 +
      163038045797501887*(1-t)^13 +
      3359559015022025011*t^1*(1-t)^12 +
      53780736427058009634*t^2*(1-t)^11 +
      485537534719343802754*t^3*(1-t)^10 +
      2570145415956129246313*t^4*(1-t)^9 +
      8688477551565850396749*t^5*(1-t)^8 +
      19826041356671372777733*t^6*(1-t)^7 +
      31341756622735501755756*t^7*(1-t)^6 +
      34319243942621025899418*t^8*(1-t)^5 +
      25330257754459238449903*t^9*(1-t)^4 +
      11857658636502221169157*t^10*(1-t)^3 +
      3149420776384705898982*t^11*(1-t)^2 +
      384683744615017237762*t^12*(1-t)^1 +
      10111019547797612749*t^13 := by
      unfold t margin D N U
      ring
    rw [he]
    positivity
  · norm_num

theorem bridgeScale_pos {a : ℝ} (ha : 1/3 ≤ a) (ha' : a ≤ 11/6) :
    0 < bridgeScale a := by
  have hr : 0 < right (a+7/10) := div_pos (by linarith) (D_right_pos _)
  have hu := U_pos ha' (by linarith)
  unfold bridgeScale
  exact div_pos (by positivity) (by linarith)

theorem low_margin {a : ℝ} (ha : 1/3 ≤ a) (ha' : a ≤ 11/6) :
    1/3*left (2*a)+7/45*(1-2*a*left (2*a)) <
      bridgeScale a*(99/100*N (2*a-7/10)) := by
  have hL := D_left_pos (2*a)
  have hR := D_right_pos (a+7/10)
  have h0 : 0 < 1+7/15*a := by linarith
  have hm := margin_pos ha ha'
  unfold margin at hm
  unfold bridgeScale left right
  generalize heL : D (14/5) (5/2) (2*a) = L at *
  generalize heR : D (9/5) (3/2) (a+7/10) = R at *
  generalize he0 : 1+7/15*a = v at *
  field_simp
  subst v L R
  unfold D N at *
  linarith only [hm]

end
end ManickamMiklosSinghi.Stein
