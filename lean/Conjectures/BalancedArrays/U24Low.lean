import Conjectures.BalancedArrays.U24Digits
import Conjectures.BalancedArrays.U24Join
import Conjectures.BalancedArrays.U24Strip
import Conjectures.BalancedArrays.U24Cells
import Conjectures.BalancedArrays.U24Upper

/-! Lower end of the U24 Turán test, without an upper bound on height. -/
namespace BalancedArrays.U24.Low
noncomputable section

def Passed (c : Cell) :=
  packed c .mid = true ∨ (packed c .left = true ∧ packed c .right = true)

theorem Passed.result {c : Cell} (hp : Passed c) (hg : Good c)
    {n : ℕ} (hn : 80 ≤ n) {t : ℝ} (ht : 0 < t)
    (hl : (c.l:ℝ) ≤ t*den c n) (hu : t*den c n < (c.u:ℝ))
    (hz : val (n+1) (t^4) = 0) : Turan (n+1) (t^4) := by
  have H (mode : Kind) (hc : cert c mode = true) :
      0 < (sgn c:ℝ)*dest mode n (t^4) := by
    apply hg.sign hc _ hn (by positivity)
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hl _
    rw [← mul_pow]
    exact pow_lt_pow_left₀ hu ((Nat.cast_nonneg _).trans hl) (by decide)
  rcases hp with h|⟨h₁,h₂⟩
  · have := H .mid (packed_ok h)
    simp [dest,hz] at this
  have hl' := H .left (packed_ok h₁)
  have hr' := H .right (packed_ok h₂)
  unfold Turan
  simp only [dest,hz,Nat.add_sub_cancel,zero_sub,sub_zero] at hl' hr' ⊢
  cases hh : c.pos <;> simp [sgn,hh] at hr' hl'
  · simpa using mul_neg_of_pos_of_neg hl' hr'
  simpa using mul_neg_of_neg_of_pos hl' hr'

def Covered (n : ℕ) (t : ℝ) (c : Cell) :=
  t*den c n < c.u → Turan (n+1) (t^4)

private theorem follow {n : ℕ} (hn : 80 ≤ n) {t : ℝ} (ht : 0 < t)
    (hz : val (n+1) (t^4) = 0) {b c : Cell}
    (prev : Covered n t b) (hp : Passed c) (hg : Good c)
    (hs : b.s ≤ c.s) (hl : c.l ≤ b.u)
    (he : c.l*(1296-b.s) ≤ b.u*(1296-c.s)) : Covered n t c := by
  intro H
  rcases lt_or_ge (t*den b n) b.u with h|h
  · exact prev h
  apply hp.result hg hn ht _ H hz
  have hd : c.s < 1296 := hg.shift
  have HH := Nat.cast_le (α:=ℝ) |>.mpr he
  push_cast [Nat.cast_sub hd.le,Nat.cast_sub (show b.s ≤ 1296 by omega)] at HH
  have hh : (c.l:ℝ)*den b n ≤ b.u*den c n := by
    have hu : (c.l:ℝ) ≤ b.u := by exact_mod_cast hl
    have h₀ : (80:ℝ) ≤ n := by exact_mod_cast hn
    unfold den
    linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h₀)]
  have hb : 0 < den c n := by
    unfold den
    linarith [show (c.s:ℝ) < 1296 by exact_mod_cast hd,
      show (80:ℝ) ≤ n by exact_mod_cast hn]
  have hb' : 0 < den b n := by
    unfold den at *
    linarith [show (b.s:ℝ) ≤ c.s by exact_mod_cast hs]
  apply le_of_mul_le_mul_right _ hb'
  linarith [mul_le_mul_of_nonneg_right h hb.le]

set_option maxHeartbeats 600000 in
theorem band (n : ℕ) (hn : 80 ≤ n) {t : ℝ} (ht : 0 < t)
    (h₁ : 1 < t*(n+1)) (h₂ : t*(16*(n+1)-127) < 165)
    (hz : val (n+1) (t^4) = 0) : Turan (n+1) (t^4) := by
  have p0 : Passed band0 := Or.inr ⟨band0_left,band0_right⟩
  have h0 : Covered n t band0 := by
    intro H
    apply p0.result (by constructor <;> decide) hn ht _ H hz
    norm_num [band0,den]
    linarith [mul_le_mul_of_nonneg_left (show (80:ℝ) ≤ n by exact_mod_cast hn) ht.le]
  have h1 : Covered n t band1 :=
    follow hn ht hz h0 (Or.inl band1_mid) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  have h2 : Covered n t band2 :=
    follow hn ht hz h1 (Or.inr ⟨band2_left,band2_right⟩) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  have h3 : Covered n t band3 :=
    follow hn ht hz h2 (Or.inl band3_mid) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  have h4 : Covered n t band4 :=
    follow hn ht hz h3 (Or.inr ⟨band4_left,band4_right⟩) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  have h5 : Covered n t band5 :=
    follow hn ht hz h4 (Or.inl band5_mid) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  have h6 : Covered n t band6 :=
    follow hn ht hz h5 (Or.inr ⟨band6_left,band6_right⟩) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  have h7 : Covered n t band7 :=
    follow hn ht hz h6 (Or.inl band7_mid) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  have h8 : Covered n t band8 :=
    follow hn ht hz h7 (Or.inr ⟨band8_left,band8_right⟩) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  have h9 : Covered n t band9 :=
    follow hn ht hz h8 (Or.inl band9_mid) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  have h10 : Covered n t band10 :=
    follow hn ht hz h9 (Or.inr ⟨band10_left,band10_right⟩) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  have h11 : Covered n t band11 :=
    follow hn ht hz h10 (Or.inl band11_mid) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  have h12 : Covered n t band12 :=
    follow hn ht hz h11 (Or.inr ⟨band12_left,band12_right⟩) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  have h13 : Covered n t band13 :=
    follow hn ht hz h12 (Or.inl band13_mid) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  have h14 : Covered n t band14 :=
    follow hn ht hz h13 (Or.inr ⟨band14_left,band14_right⟩) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  have h15 : Covered n t band15 :=
    follow hn ht hz h14 (Or.inl band15_mid) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  have h16 : Covered n t band16 :=
    follow hn ht hz h15 (Or.inr ⟨band16_left,band16_right⟩) (by constructor <;> decide)
      (by decide) (by decide) (by decide)
  apply h16
  norm_num [band16,den]
  exact h₂

theorem lower {n : ℕ} (hn : 81 ≤ n) {t : ℝ} (ht : 0 < t)
    (h₂ : t*(16*n-127) < 165)
    (hz : val n (t^4) = 0) : Turan n (t^4) := by
  have he := inner n (by omega) _ (pow_pos ht 4) hz
  have h₁ : 1 < t*n := by
    by_contra! h
    have H := pow_le_pow_left₀ (by positivity) h 4
    rw [mul_pow,one_pow] at H
    linarith
  cases n with
  | zero => omega
  | succ n =>
    push_cast at h₁ h₂
    exact band n (by omega) ht h₁ h₂ hz

/-- Sufficient remaining domain in the q = -t⁴ variable. -/
theorem reduce_middle (m : ℕ)
    (h : ∀ n : ℕ, 81 ≤ n → n ≤ m → ∀ t : ℝ, 0 < t →
      165 ≤ t*(16*n-127) → 4*t < 15*Real.sqrt 2 →
      val n (t^4) = 0 → Turan n (t^4)) : Alternates m 4 2 (D (m+1) 4 2) := by
  apply reduce_radial
  intro n hn hnm u hu hu' _ hz
  let t := Real.sqrt 2 * u
  have ht : 0 < t := by unfold t; positivity
  have hq : t^4 = 4*u^4 := by
    unfold t
    rw [mul_pow,show Real.sqrt 2 ^ 4 = 4 by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num)];norm_num]
  rw [← hq] at hz ⊢
  rcases lt_or_ge (t*(16*n-127)) 165 with h₂|h₂
  · exact lower hn ht h₂ hz
  exact h n hn hnm t ht h₂ (by unfold t; nlinarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)]) hz

end
end BalancedArrays.U24.Low
