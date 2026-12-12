import Conjectures.ManickamMiklosSinghi.TripleScore
import Conjectures.ManickamMiklosSinghi.TripleOdds

/-! Move the eight thresholds outward on a full parameter box. -/
namespace ManickamMiklosSinghi.Triple
open Curve
noncomputable section

/-- Parameters satisfy 0<c≤b and b-c≤3d. Lower faces are included. -/
structure Inside (B : Box) (d b c r : ℝ) : Prop where
  dl : (B.l:ℝ) ≤ 192*d
  dh : 192*d ≤ B.h
  bl : (B.v:ℝ) ≤ 192*b
  bh : 192*b ≤ B.w
  cl : (B.e:ℝ) ≤ 192*c
  ch : 192*c ≤ B.f
  rl : (B.r:ℝ) ≤ 192*r
  rh : 192*r ≤ B.R
  cb : c ≤ b
  bd : b-c ≤ 3*d
  dl0 : 0 ≤ B.l

variable {B : Box} {d b c r p t : ℝ}

theorem Inside.trim (o : Inside B d b c r) : Inside B.trim d b c r := by
  let f := min B.w B.f
  let v := max B.v B.e
  have hf : 192*c ≤ (f:ℝ) := by
    unfold f
    rw [Int.cast_min]
    exact le_min (by linarith only [o.cb,o.bh]) o.ch
  have hv : (v:ℝ) ≤ 192*b := by
    unfold v
    rw [Int.cast_max]
    exact max_le o.bl (by linarith only [o.cb,o.cl])
  refine ⟨?_,o.dh,hv,?_,o.cl,hf,o.rl,o.rh,o.cb,o.bd,o.dl0.trans (le_max_left _ _)⟩
  · have hi : ((v-f)/3:ℤ)*3 ≤ v-f := by omega
    have hr : (((v-f)/3:ℤ):ℝ)*3 ≤ (v:ℝ)-f := by exact_mod_cast hi
    change ((max B.l ((v-f)/3):ℤ):ℝ) ≤ _
    rw [Int.cast_max]
    exact max_le o.dl (by linarith only [hr,hv,hf,o.bd])
  · change _ ≤ ((min B.w (3*B.h+f):ℤ):ℝ)
    rw [Int.cast_min,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    exact le_min o.bh (by linarith only [o.dh,hf,o.bd])

theorem Inside.thresholds (o : Inside B d b c r) (hc : 0 < c)
    (hR : B.R ≤ 96) (hu : r ≤ 1/2) (hr : 0 < r) (ht : t = r*(d+b+c)) :
    t ≤ pt B.top ∧ t-b ≤ pt B.mid ∧ t-c ≤ pt B.low ∧ t-b-c ≤ pt B.pair := by
  have hd : 0 ≤ d := by linarith only [o.cb,o.bd]
  have hb := hc.trans_le o.cb
  have h1 := mul_le_mul_of_nonneg_right o.rh (show 0 ≤ d+b+c by positivity)
  have hy : 0 ≤ (B.R:ℝ) := le_trans (by positivity) o.rh
  have h2 := mul_le_mul_of_nonneg_left o.dh hy
  have h3 := mul_le_mul_of_nonneg_left o.bh hy
  have h4 := mul_le_mul_of_nonneg_left o.ch hy
  have h5 := mul_le_mul_of_nonneg_right hu (show 0 ≤ d+b+c by positivity)
  have h6 := mul_le_mul_of_nonneg_right hu hb.le
  have h7 := mul_le_mul_of_nonneg_right o.rh hd
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [pt,Box.top,U]
    linarith only [h1,h2,h3,h4,ht]
  all_goals
    have h : (B.R:ℝ) ≤ 96 := by exact_mod_cast hR
    have h8 := mul_le_mul_of_nonneg_left o.bl (show 0 ≤ 192-(B.R:ℝ) by linarith)
    have h9 := mul_le_mul_of_nonneg_left o.cl (show 0 ≤ 192-(B.R:ℝ) by linarith)
    rw [pt,le_div_iff₀ posU]
    simp only [Box.mid,Box.low,Box.pair,U,Int.cast_min,Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_add]
    all_goals
      first | apply le_min | skip
      all_goals linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,ht,o.dh,o.cb,o.bd,hb,hc,
        mul_le_mul_of_nonneg_left o.cb hr.le]

set_option maxHeartbeats 800000 in
theorem Inside.odds {F : ℝ → ℝ} {a : Test} (o : Inside B d b c r) (hc : 0 < c)
    (hu : r ≤ 1/2) (hr : 0 < r) (ht : t = r*(d+b+c))
    (hp : (1-p)*r = p) (hu' : p < 1/3)
    (h : Credit p F) (hle : ∀ t, F t ≤ 1) (hcr : r*(1-F (-d)) ≤ F (t-b))
    (ha : B.test a) :
    B.score a F ≤ oddsScore F t d b c r := by
  simp only [Box.test,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,hs⟩,hs'⟩,hw⟩,_⟩ := ha
  obtain ⟨hT,hB,hC,hP⟩ := o.thresholds hc h1 hu hr ht
  have ha0 : (64:ℝ) ≤ B.r := by exact_mod_cast h0
  have ha1 : (B.R:ℝ) ≤ 96 := by exact_mod_cast h1
  have ha2 : 0 ≤ (a.s:ℝ) := by exact_mod_cast hs
  have ha3 : (a.s:ℝ) ≤ 1920 := by exact_mod_cast hs'
  have ha4 : 0 ≤ (a.u:ℝ) := by exact_mod_cast hw
  have hl : 0 ≤ (B.l:ℝ) := by exact_mod_cast o.dl0
  have hpr : 2*r/3 ≤ p := by
    linarith only [hp,mul_le_mul_of_nonneg_right hu'.le hr.le]
  dsimp only [Box.score]
  refine odds_lower (x := (B.r:ℝ)/192) (y := (B.R:ℝ)/192)
    (s := (a.s:ℝ)/1920) (u := (a.u:ℝ)/640) h hle (by linarith only [ha0]) (by linarith only [o.rl])
    (by linarith only [o.rh]) (by linarith only [ha1]) (by linarith only [o.rl,hpr]) hr
    (by linarith only [ha2]) (by linarith only [ha3]) (by linarith only [ha4]) hcr
    hT hB hC hP ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [pt,U]; linarith only [hl,o.dl,o.bl,o.cl]

end
end ManickamMiklosSinghi.Triple
