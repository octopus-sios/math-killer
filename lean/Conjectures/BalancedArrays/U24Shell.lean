import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination

/-! Fixed-denominator directed rounding for a radial Riemann sum. -/
namespace BalancedArrays.U24.Shell

def base : Nat := 200
def unit : Nat := 1000000000

def upperN (p q : Nat) : Nat :=
  unit * (1024*q)^1024 / (1024*q+p)^1024 + 1
def lowerN (p q : Nat) : Nat :=
  unit * (1024*q-p)^1024 / (1024*q)^1024

def bodyN (i : Nat) := upperN
  ((40*base^2-(i+1)^2)*79*i^2) (3200*base^4)
def sideN (i : Nat) := upperN
  ((2000*base^2-(244*(i+1)*base+15*(i+1)^2))*79*i^2) (160000*base^4)
def lightN (i : Nat) := lowerN (41*(i+1)^2) (40*base^2)

def gapN (i : Nat) := max (122*base^2-90*i^2) (105*(i+1)^2-122*base^2)
def chordN (i : Nat) := (8*(100*base^2)^2-gapN i^2)^2
def chordD := 32*(100*base^2)^4

def diffN (i : Nat) := 49*(i+1)^2*(500*base+51*(i+1))
def diffD := 500000*base^3

def errN (i : Nat) := 2*(i+1)^6
def errD := 125*base^6

def creditN (i : Nat) := if i < 380 then (chordN i-chordD)*lightN i / chordD else 0
def debitN (i : Nat) :=
  let e := bodyN i
  let a := sideN i
  let w := 70*e+9*a
  let f := diffN i
  if i < 380 then
    (chordD-chordN i)*e / chordD + 1 + (errN i * 9 * e / (35*errD) + 1) +
      (f*w / (70*diffD) + 1)
  else
    (diffD+f)*w / (70*diffD) + 1

def area (i : Nat) := (i+1)^3-i^3
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n * area n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem check : 19*unit*base^3 + 100*total debitN 920 < 100*total creditN 920 := by
  decide +kernel

end BalancedArrays.U24.Shell

/-! A rational lower sum, normalized so the angular mean of the product
factor is 9/35. Each cell has radial weight b³ - a³. -/
namespace BalancedArrays.U24.Shell
noncomputable section
open Real Finset
def left (i : ℕ) : ℝ := i/200
def right (i : ℕ) : ℝ := (i+1:ℝ)/200

def mass (a b : ℝ) := exp (-(79/80*(1-b^2/40)*a^2))
def wing (a b : ℝ) := exp (-(79/80*(1-122/1000*b-75/10000*b^2)*a^2))
def near (b : ℝ) := exp (-(41/40*b^2))
def width (a b : ℝ) := max (122/100-9/10*a^2) (105/100*b^2-122/100)
def chord (a b : ℝ) := 2*(1-width a b^2/8)^2
def fall (b : ℝ) := 49/1000*b^2*(1+102/1000*b)
def bend (b : ℝ) := 2/125*b^6

def lower (i : ℕ) (v : ℝ) :=
  let a := left i
  let b := right i
  let e := mass a b
  let w := e+v/2*wing a b
  if i < 380 then
    max (chord a b-1) 0 * near b - max (1-chord a b) 0 * e -
      v*bend b*e - fall b*w
  else -(1+fall b)*w

private theorem cast_sub (m n : ℕ) :
    (↑(m-n : ℕ) : ℝ) = max ((m:ℝ)-n) 0 := by
  rcases le_total m n with h|h
  · have hh : (m:ℝ) ≤ n := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (by linarith)]
  have hh : (n:ℝ) ≤ m := by exact_mod_cast h
  rw [Nat.cast_sub h,max_eq_left (by linarith)]

private theorem round_low (p q : ℕ) (hq : 0 < q) :
    (↑(p/q : ℕ) : ℝ) ≤ (p:ℝ)/q :=
  (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self p q)

private theorem round_high (p q : ℕ) (hq : 0 < q) :
    (p:ℝ)/q ≤ (↑(p/q+1 : ℕ) : ℝ) :=
  (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast (Nat.lt_mul_div_succ p hq).le.trans_eq (Nat.mul_comm _ _))

theorem upper_sound {p q : ℕ} (hq : 0 < q) :
    exp (-((p:ℝ)/q)) ≤ (upperN p q:ℝ)/unit := by
  have H := round_high (unit*(1024*q)^1024) ((1024*q+p)^1024) (by positivity)
  have he : 1 + (p:ℝ)/(1024*q) ≤ exp ((p:ℝ)/(1024*q)) := by
    linarith [add_one_le_exp ((p:ℝ)/(1024*q))]
  have hh := pow_le_pow_left₀ (by positivity) he 1024
  rw [← Real.exp_nat_mul,show (↑(1024:ℕ):ℝ)*((p:ℝ)/(1024*q))=p/q by push_cast; ring] at hh
  apply (le_div_iff₀ (by norm_num [unit] : (0:ℝ) < unit)).mpr
  apply le_trans _ H
  push_cast
  rw [Real.exp_neg,inv_mul_eq_div]
  have h : 0 < (1024:ℝ)*q := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h' := mul_le_mul_of_nonneg_left hh (show 0 ≤ (unit:ℝ)*(1024*q)^1024 by positivity)
  rw [mul_assoc (unit:ℝ), ← mul_pow, show 1024*(q:ℝ)*(1+p/(1024*q))=1024*q+p by field_simp] at h'
  exact h'

theorem lower_sound {p q : ℕ} (hq : 0 < q) :
    (lowerN p q:ℝ)/unit ≤ exp (-((p:ℝ)/q)) := by
  have H := round_low (unit*(1024*q-p)^1024) ((1024*q)^1024) (by positivity)
  have he : ((↑(1024*q-p:ℕ):ℝ)/(1024*q)) ≤ exp (-((p:ℝ)/(1024*q))) := by
    rw [cast_sub]
    push_cast
    apply (div_le_iff₀ (by positivity)).mpr
    apply max_le _ (by positivity)
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-((p:ℝ)/(1024*q)))) (show (0:ℝ) ≤ 1024*q by positivity)
    rwa [add_mul,one_mul,neg_mul,div_mul_cancel₀ _ (by positivity),neg_add_eq_sub] at h
  have hh := pow_le_pow_left₀ (by positivity) he 1024
  rw [div_pow,← Real.exp_nat_mul,show (↑(1024:ℕ):ℝ)*(-((p:ℝ)/(1024*q)))= -(p/q) by push_cast; ring] at hh
  apply (div_le_iff₀ (by norm_num [unit] : (0:ℝ) < unit)).mpr
  apply H.trans
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_mul, Nat.cast_ofNat,mul_div_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

variable {i : ℕ}

theorem radii (hi : i < 920) :
    0 ≤ left i ∧ left i ≤ right i ∧ right i ≤ 46/10 := by
  have hh : (i:ℝ) ≤ 919 := by exact_mod_cast (show i ≤ 919 by omega)
  unfold left right
  exact ⟨by positivity,by linarith,by linarith⟩

private theorem cast_body (hi : i < 920) :
    mass (left i) (right i) ≤ (bodyN i:ℝ)/unit := by
  have h : (i+1)^2 ≤ 40*base^2 :=
    (Nat.pow_le_pow_left (by omega : i+1 ≤ 920) _).trans (by decide)
  unfold mass bodyN
  apply le_trans _ (upper_sound (by decide))
  apply le_of_eq
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h]
  unfold left right base
  push_cast
  ring_nf

private theorem cast_side (hi : i < 920) :
    wing (left i) (right i) ≤ (sideN i:ℝ)/unit := by
  have hh : i+1 ≤ 920 := by omega
  have h : 244*(i+1)*base+15*(i+1)^2 ≤ 2000*base^2 := by
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 244 hh))
      (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_left hh 2))).trans (by decide)
  unfold wing sideN
  apply le_trans _ (upper_sound (by decide))
  apply le_of_eq
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h]
  unfold left right base
  push_cast
  ring_nf

private theorem cast_light (i : ℕ) :
    (lightN i:ℝ)/unit ≤ near (right i) := by
  unfold lightN near
  apply le_trans (lower_sound (by decide)) _
  apply le_of_eq
  unfold right base
  push_cast
  ring_nf

private theorem cast_chord (hi : i < 380) :
    (chordN i:ℝ)/chordD = chord (left i) (right i) := by
  have hh : i+1 ≤ 380 := by omega
  have h : gapN i ≤ 11000000 := by
    have := Nat.pow_le_pow_left hh 2
    unfold gapN base; omega
  have h' : gapN i^2 ≤ 8*(100*base^2)^2 :=
    (Nat.pow_le_pow_left h _).trans (by decide)
  have he : (gapN i:ℝ) = width (left i) (right i)*(100*base^2) := by
    unfold gapN left right width
    rw [Nat.cast_max,cast_sub,cast_sub,max_mul_of_nonneg _ _ (by positivity)]
    unfold base
    push_cast
    have ha : 0 ≤ max (122 * (200:ℝ)^2-90*(i:ℝ)^2) (105*((i:ℝ)+1)^2-122*200^2) :=
      by
        by_contra! hbad
        rw [max_lt_iff] at hbad
        nlinarith [Nat.cast_nonneg (α:=ℝ) i]
    rw [show 122 * (200:ℝ)^2 = 4880000 by norm_num] at ha
    rw [max_max_max_comm,max_self,max_eq_left ha]
    congr 1 <;> ring
  unfold chordN chordD chord
  rw [Nat.cast_pow,Nat.cast_sub h',Nat.cast_pow (gapN i),he]
  unfold base
  push_cast
  ring

private theorem cast_fall (i : ℕ) :
    (diffN i:ℝ)/diffD = fall (right i) := by
  unfold diffN diffD right base fall
  push_cast
  ring

private theorem cast_bend (i : ℕ) :
    (errN i:ℝ)/errD = bend (right i) := by
  unfold errN errD right base bend
  push_cast
  ring

private theorem pos_cast (m n : ℕ) (hn : 0 < n) :
    (↑(m-n:ℕ):ℝ)/n = max ((m:ℝ)/n-1) 0 := by
  rw [cast_sub,← max_div_div_right (by positivity),zero_div,sub_div,div_self (by positivity)]

private theorem neg_cast (m n : ℕ) (hn : 0 < n) :
    (↑(n-m:ℕ):ℝ)/n = max (1-(m:ℝ)/n) 0 := by
  rw [cast_sub,← max_div_div_right (by positivity),zero_div,sub_div,div_self (by positivity)]

private theorem cast_credit (hi : i < 380) :
    (creditN i:ℝ)/unit ≤ max (chord (left i) (right i)-1) 0 * near (right i) := by
  rw [creditN,ite_eq_left hi]
  apply le_trans (div_le_div_of_nonneg_right (round_low _ _ (by decide)) (by positivity))
  rw [Nat.cast_mul,← div_mul_eq_mul_div,
    mul_div_assoc,pos_cast _ _ (by decide),cast_chord hi]
  exact mul_le_mul_of_nonneg_left (cast_light i) (le_max_right _ _)

private theorem cast_negative (hi : i < 380) :
    max (1-chord (left i) (right i)) 0 * mass (left i) (right i) ≤
      (↑((chordD-chordN i)*bodyN i / chordD + 1:ℕ):ℝ)/unit := by
  apply le_trans _ (div_le_div_of_nonneg_right (round_high _ _ (by decide)) (by positivity))
  rw [Nat.cast_mul,← div_mul_eq_mul_div,mul_div_assoc,neg_cast _ _ (by decide),cast_chord hi]
  exact mul_le_mul_of_nonneg_left (cast_body (by omega)) (le_max_right _ _)

private theorem cast_loss (hi : i < 920) :
    9/35*bend (right i)*mass (left i) (right i) ≤
      (↑(errN i * 9 * bodyN i / (35*errD) + 1:ℕ):ℝ)/unit := by
  apply le_trans _ (div_le_div_of_nonneg_right (round_high _ _ (by decide)) (by positivity))
  rw [← cast_bend]
  apply le_trans (mul_le_mul_of_nonneg_left (cast_body hi) (by positivity))
  push_cast
  exact le_of_eq (by ring)

private theorem cast_step (hi : i < 920) (f : ℕ) :
    (f:ℝ)/diffD * (mass (left i) (right i) + 9/35/2*wing (left i) (right i)) ≤
      (↑(f*(70*bodyN i+9*sideN i)/(70*diffD)+1:ℕ):ℝ)/unit := by
  apply le_trans _ (div_le_div_of_nonneg_right (round_high _ _ (by decide)) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (cast_body hi)
    (mul_le_mul_of_nonneg_left (cast_side hi) (by norm_num : (0:ℝ) ≤ 9/35/2))) (by positivity))
  push_cast
  exact le_of_eq (by ring)

theorem pointwise (hi : i < 920) :
    ((creditN i:ℝ) - debitN i)/unit ≤ lower i (9/35) := by
  rw [sub_div]
  unfold lower debitN
  dsimp only
  split
  · rename_i h
    rw [Nat.cast_add,Nat.cast_add (m:=_+1) (n:=_+1),add_div,add_div]
    have H := cast_step hi (diffN i)
    rw [cast_fall] at H
    linarith only [cast_credit h,cast_negative h,cast_loss hi,H]
  rename_i h
  rw [creditN,ite_eq_right h,Nat.cast_zero,zero_div,zero_sub,neg_mul,neg_le_neg_iff]
  have H := cast_step hi (diffD+diffN i)
  rw [Nat.cast_add,add_div,div_self (by norm_num [diffD,base]),cast_fall] at H
  exact H

theorem weighted (n : ℕ) (hn : n ≤ 920) :
    ((total creditN n:ℝ)-total debitN n)/(unit*base^3) ≤
      ∑ i ∈ range n, lower i (9/35) * (right i^3-left i^3) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [sum_range_succ,total,total]
    push_cast
    have H : (area n:ℝ) = (base:ℝ)^3 * (right n^3-left n^3) := by
      unfold area right left base
      rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ n) _)]
      push_cast
      ring
    rw [H]
    have hh := mul_le_mul_of_nonneg_right (pointwise (show n < 920 by omega))
      (show 0 ≤ right n^3-left n^3 from sub_nonneg.mpr (pow_le_pow_left₀
        (radii (i:=n) (by omega)).1 (radii (i:=n) (by omega)).2.1 _))
    apply le_trans _ (add_le_add (ih (by omega)) hh)
    exact le_of_eq (by unfold base unit; push_cast; ring)

theorem gain :
    19/100 < ∑ i ∈ range 920, lower i (9/35) * (right i^3-left i^3) := by
  apply lt_of_lt_of_le _ (weighted _ le_rfl)
  rw [lt_div_iff₀ (by norm_num [unit,base])]
  have h : (19:ℝ)*unit*base^3 + 100*total debitN 920 < 100*total creditN 920 := by
    exact_mod_cast check
  linarith only [h]

end
end BalancedArrays.U24.Shell
