import Conjectures.BalancedArrays.Few

namespace BalancedArrays
noncomputable section
open Finset Polynomial
variable {n d r m : ℕ} {p q : ℝ[X]} {x t : ℝ} {i : ℕ}

theorem Loss.truncate (h : Loss p q x) (hp : Regular p) (hq : Regular q)
    (ht : 0 < t) (hz : q.eval (-t) = 0)
    (hi : i < p.natDegree) (hi' : i ≤ 1) (hx : x ≤ 1/2)
    (k : ℕ) (hk : i < k) (hstep : ∀ j ≥ k, 3*((j:ℝ)+1)*(R q j*t) ≤ 1) :
    0 ≤ (-1:ℝ)^k * (-p.eval (-t) - alt (fall p q t i) k) := by
  let N := max k (q.natDegree+1)
  have he : alt (fall p q t i) N = -p.eval (-t) := by
    rw [h.root_alt hz i, neg_neg]
    symm
    apply sum_subset (range_mono (le_max_right _ _))
    intro j _ hj
    rw [mem_range] at hj
    simp [fall,w,coeff_eq_zero_of_natDegree_lt (p:=q) (n:=j) (by omega)]
  rw [← he]
  exact later_tail _ _ _ (le_max_left _ _)
    (fun j hj => h.fall_nn hp hq ht (by omega))
    (fun j hj => h.fall_anti hp hq ht hi hi' hx (by omega) (hstep j hj))

theorem Initial.take {s : ℕ} {u : ℕ → ℝ} (h : Initial p s u) (hs : s ≤ p.natDegree)
    (m : ℕ) : Initial p (min m s) u := by
  refine ⟨fun i hi => h.pos _ (by omega), fun i j hij hj => h.inc i j hij (by omega),
    fun i hi => h.root _ (by omega), fun i hi => h.simple _ (by omega), ?_⟩
  intro z hz
  rcases h.other z hz with ⟨j,hj,rfl⟩|⟨hs',hh⟩
  · by_cases hm : j < min m s
    · exact Or.inl ⟨j,hm,rfl⟩
    right
    refine ⟨by omega, fun i hi => ?_⟩
    rw [norm_neg, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (h.pos _ hj)]
    exact h.inc _ _ (by omega) hj
  exact Or.inr ⟨by omega,fun i hi => hh _ (by omega)⟩

namespace Params
variable (h : Params d r)
include h

theorem weighted (n : ℕ) :
    Antitone (fun j : ℕ => ((j:ℝ)+1) * R (P n d r) j) := by
  apply antitone_nat_of_succ_le
  intro i
  have hf : 1+1/((i:ℝ)+1) ≤ factor d ((i:ℝ)+1) := by
    unfold factor
    simpa using pow_le_pow_right₀ (by simp; positivity : (1:ℝ) ≤ 1+1/((i:ℝ)+1))
      (show 1 ≤ d from h.dim)
  have H := (mul_le_mul_of_nonneg_right hf (h.rnn n (i+1))).trans (h.gap n i)
  push_cast
  field_simp at H
  linarith

theorem plus_gap (n i : ℕ) :
    (1+(d:ℝ)/(n+1))*factor d (i+1)*R (P (n+1) d r) (i+1) ≤ R (P (n+1) d r) i := by
  rw [mul_assoc]
  by_cases hi : i < D n d r
  · exact (mul_le_mul_of_nonneg_left (h.hit n i) (by positivity)).trans (h.miss_linear n hi)
  have := h.d_succ n
  rw [h.roff _ (show D (n+1) d r ≤ i+1 by omega)]
  simpa using h.rnn (n+1) i

theorem first_sign (hd : 4 ≤ d) (hx : d/(n+1:ℝ) ≤ 1/2)
    (hi : 0 < D n d r) (ht : 0 < t) (hz : (P (n+1) d r).eval (-t) = 0)
    (hb : t*R (P (n+1) d r) 0 < 11/8) : 0 < (P n d r).eval (-t) := by
  let p := P n d r
  let q := P (n+1) d r
  let x := d/(n+1:ℝ)
  have hdim : (0:ℝ) < d := by exact_mod_cast h.dim
  have hx' : 0 < x := by unfold x; positivity
  have hp : Regular p := h.regular n
  have hq : Regular q := h.regular (n+1)
  have he : Loss p q x := h.loss n
  have hi' : 0 < p.natDegree := by unfold p; rwa [h.deg]
  have hw := hq.w_pos ht (i:=1) (hi'.trans_le he.deg)
  have H : 16*R q 1 ≤ R q 0 := by
    have hh : (16:ℝ) ≤ factor d ((0:ℕ)+1) := by
      unfold factor
      norm_num
      exact le_trans (by norm_num : (16:ℝ) ≤ 2^4) (pow_le_pow_right₀ (by norm_num) hd)
    exact (mul_le_mul_of_nonneg_right hh (hq.rnn _)).trans (h.gap _ _)
  have hw' : 6*(R q 1*t) < 1 := by
    change t * R q 0 < _ at hb
    linarith [mul_le_mul_of_nonneg_right H ht.le]
  have ha (j : ℕ) (hj : 1 ≤ j) : 3*((j:ℝ)+1)*(R q j*t) ≤ 1 := by
    have hw := h.weighted (n+1) hj
    change ((j:ℝ)+1)*R q j ≤ ((1:ℕ)+1:ℝ)*R q 1 at hw
    push_cast at hw
    linarith [mul_le_mul_of_nonneg_right hw ht.le]
  have hh := he.truncate hp hq ht hz hi' (by decide) hx 3 (by decide) (fun j hj => ha j (by omega))
  have hs : fall p q t 0 2 < fall p q t 0 1 := by
    have hm := (he.main hi' (by decide) hx).2
    have hu : share p q 0 - share p q 2 ≤ 2*x := by
      have hh := he.low 2; norm_num at hh
      linarith [he.high 0]
    unfold fall
    rw [hq.w_step t 1,← mul_assoc]
    apply mul_lt_mul_of_pos_right _ hw
    linarith [mul_le_mul_of_nonneg_right hu (mul_nonneg (hq.rnn 1) ht.le),
      mul_lt_mul_of_pos_right hw' hx']
  change 0 < p.eval (-t)
  have h0 : fall p q t 0 0 = 0 := by simp [fall]
  norm_num [alt,sum_range_succ,h0] at hh
  linarith

theorem low_gaps (hd : 4 ≤ d) (n : ℕ) :
    (1+(d:ℝ)/(n+1))*16*R (P (n+1) d r) 1 ≤ R (P (n+1) d r) 0 ∧
    (1+(d:ℝ)/(n+1))*(81/16)*R (P (n+1) d r) 2 ≤ R (P (n+1) d r) 1 ∧
    625*R (P (n+1) d r) 4 ≤ 16*R (P (n+1) d r) 1 := by
  let q := P (n+1) d r
  have H (i : ℕ) : (1+1/((i:ℝ)+1))^4 ≤ factor d ((i:ℝ)+1) :=
    pow_le_pow_right₀ (by simp; positivity) hd
  have hh (i : ℕ) : (1+1/((i:ℝ)+1))^4 * R q (i+1) ≤ R q i :=
    (mul_le_mul_of_nonneg_right (H i) (h.rnn _ _)).trans (h.gap _ _)
  have he (i : ℕ) : (1+(d:ℝ)/(n+1))*(1+1/((i:ℝ)+1))^4 * R q (i+1) ≤ R q i :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (H i) (by positivity))
      (h.rnn _ _)).trans (h.plus_gap _ _)
  refine ⟨by have H := he 0; norm_num [q] at H; exact H, by have H := he 1; norm_num [q] at H; exact H,?_⟩
  have H₁ := hh 1
  have H₂ := hh 2
  have H₃ := hh 3
  norm_num [q] at H₁ H₂ H₃
  linarith

theorem second_sign (hd : 4 ≤ d) (hx : d/(n+1:ℝ) ≤ 1/2)
    (hi : 1 < D n d r) (ht : 0 < t) (hz : (P (n+1) d r).eval (-t) = 0)
    (ha : 1 < 11/8*(t*R (P (n+1) d r) 1))
    (hb : t*R (P (n+1) d r) 1 < 11/8) : (P n d r).eval (-t) < 0 := by
  let p := P n d r
  let q := P (n+1) d r
  let x := d/(n+1:ℝ)
  have hdim : (0:ℝ) < d := by exact_mod_cast h.dim
  have hx' : 0 < x := by unfold x; positivity
  have hp : Regular p := h.regular n
  have hq : Regular q := h.regular (n+1)
  have he : Loss p q x := h.loss n
  have hi' : 1 < p.natDegree := by unfold p; rwa [h.deg]
  have hw := hq.w_pos ht (i:=2) (hi'.trans_le he.deg)
  have h₀ : share p q 0 = 1 := by simp [share,p,q,h.coeff,a_zero]
  have h₃ : 0 ≤ share p q 3 := by
    unfold share
    split
    · norm_num
    exact div_nonneg (hp.nn _) (hq.nn _)
  obtain ⟨h0,h1,h4⟩ := h.low_gaps hd n
  change (1+x)*16*R q 1 ≤ R q 0 at h0
  change (1+x)*(81/16)*R q 2 ≤ R q 1 at h1
  change 625 * R q 4 ≤ 16 * R q 1 at h4
  change 1 < 11/8*(t*R q 1) at ha
  change t*R q 1 < 11/8 at hb
  have hw₀ : 16*(1+x)*w q t 0 ≤ (11/8)^2*w q t 2 := by
    rw [hq.w_step t 1, hq.w_step t 0]
    have hn : 0 < R q 1 * t := by linarith
    have H := mul_le_mul_of_nonneg_right h0 ht.le
    have J : 16*(1+x) ≤ (11/8)^2*(R q 1*t)^2*(1+x)*16 := by
      have hh : 1 ≤ (11/8)^2*(R q 1*t)^2 := by
        nlinarith [sq_nonneg ((11/8)*(t*R q 1) - 1)]
      linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+x by positivity)]
    have H' := mul_le_mul_of_nonneg_right H hn.le
    linarith [mul_le_mul_of_nonneg_right J (hq.w_nn ht 0),
      mul_le_mul_of_nonneg_right H' (hq.w_nn ht 0)]
  have hw₃ : (81/16)*(1+x)*w q t 3 ≤ (11/8)*w q t 2 := by
    rw [hq.w_step t 2, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hw.le
    linarith [mul_le_mul_of_nonneg_right h1 ht.le]
  have hs : -fall p q t 1 0 + fall p q t 1 3 < fall p q t 1 2 := by
    unfold fall
    rw [h₀,← neg_mul, neg_sub]
    apply budget hx' hx _ _ (he.drop 1 hi') h₃ _ (hq.w_nn ht _) hw₀ hw (hq.w_nn ht _) hw₃
    · simpa using he.low 1
    · simpa [h₀] using he.drop 0 (by omega)
    · simpa using he.low 3
  have ha' (j : ℕ) (hj : 4 ≤ j) : 3*((j:ℝ)+1)*(R q j*t) ≤ 1 := by
    have h' := h.weighted (n+1) hj
    change ((j:ℝ)+1)*R q j ≤ ((4:ℕ)+1:ℝ)*R q 4 at h'
    push_cast at h'
    linarith [mul_le_mul_of_nonneg_right h' ht.le,mul_le_mul_of_nonneg_right h4 ht.le]
  have hh := he.truncate hp hq ht hz hi' le_rfl hx 4 (by decide) ha'
  have he' : fall p q t 1 1 = 0 := by simp [fall]
  norm_num [alt,sum_range_succ,he'] at hh
  change p.eval (-t) < 0
  linarith

theorem take (ha : Alternates n d r (D (n+1) d r)) (m : ℕ) :
    Alternates n d r m := by
  unfold Alternates at ha
  dsimp only at ha
  rw [min_eq_right (h.d_succ n).1, min_self] at ha
  obtain ⟨u,v,hu,hv,he,hf⟩ := ha
  exact ⟨u,v,hu.take (h.deg n).ge m,hv.take (h.deg (n+1)).ge m,
    fun i hi => he i (by omega), fun i hi => hf i (by omega)⟩

theorem by_sign {T L : ℝ} (ht : Test T L)
    (hg : ∀ i < m, T ≤ factor d (i+1))
    (hs : ∀ i < min m (D n d r), ∀ t : ℝ, 0 < t → (P (n+1) d r).eval (-t) = 0 →
      1 < L*(t*R (P (n+1) d r) i) → t*R (P (n+1) d r) i < L →
      0 < (-1:ℝ)^i * (P n d r).eval (-t)) :
    Alternates n d r m := by
  have H (j) : Spaced (P j d r) (min m (D j d r)) T := fun i hi =>
    (mul_le_mul_of_nonneg_right (hg _ (by omega)) (h.rnn j _)).trans (h.gap j i)
  have he (j) : min m (D j d r) ≤ (P j d r).natDegree := by rw [h.deg]; exact min_le_right _ _
  have := h.d_succ n
  obtain ⟨v,hv,hw⟩ := ht.locate (h.regular _) (he (n+1)) (H _)
  have h₁ : min m (D n d r) ≤ min m (D (n+1) d r) := by omega
  have hr (i) (hi : i < min m (D n d r)) : R (P n d r) i ≤ R (P (n+1) d r) i :=
    (le_mul_of_one_le_left (h.rnn n i) (show (1:ℝ) ≤ 1+d/(n+1:ℝ) by simp; positivity)).trans
      (h.miss_linear n (by omega))
  obtain ⟨u,hu,hw',hf⟩ := ht.later (h.regular _) (he n) h₁ (H n) hv hw hr
    (fun i hi => hs i hi _ (hv.pos _ (by omega)) (hv.root _ (by omega))
      (hw.lo _ (by omega)) (hw.hi _ (by omega)))
  refine ⟨u,v,hu,hv,hf,?_⟩
  intro i hi
  apply hw'.lt hw (h.regular _) (h.regular _) ht.low (by omega) hi
  have hl : L^2 ≤ T := by nlinarith [ht.high,ht.low,ht.gap]
  exact (mul_le_mul_of_nonneg_right (hl.trans (hg i (by omega))) (h.rnn _ _)).trans (h.hit _ _)

/-- First two roots, including absent entries, in every dimension ≥ 4. -/
theorem first_two (hd : 4 ≤ d) (n : ℕ) : Alternates n d r 2 := by
  by_cases hn : n+2 ≤ 2*d
  · exact h.take (h.wide hn) 2
  have hx : d/(n+1:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show 2*(d:ℝ) ≤ n+1 by exact_mod_cast (show 2*d ≤ n+1 by omega)]
  apply h.by_sign (show Test (81/16) (11/8) from ⟨by norm_num,by norm_num,by norm_num,by norm_num⟩)
  · intro i hi
    have hu : (i:ℝ)+1 ≤ 2 := by exact_mod_cast (show i+1 ≤ 2 by omega)
    apply le_trans _ (factor_anti d (by positivity) hu)
    unfold factor
    exact (by norm_num : (81:ℝ)/16 ≤ (1+1/2)^4).trans (pow_le_pow_right₀ (by norm_num) hd)
  intro i hi t ht hz ha hb
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · simpa using h.first_sign hd hx (by omega) ht hz hb
  simpa using h.second_sign hd hx (by omega) ht hz ha hb

end Params
end
end BalancedArrays
