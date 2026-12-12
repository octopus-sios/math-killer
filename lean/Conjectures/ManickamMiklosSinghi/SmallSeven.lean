import Conjectures.ManickamMiklosSinghi.Fair
import Conjectures.ManickamMiklosSinghi.SmallRows
import Conjectures.ManickamMiklosSinghi.Projection

/-! Strict capped surplus in dimension ≤7 and transfer to the restricted
MMS assertion at all real C < 8. -/

namespace ManickamMiklosSinghi
open Finset Bernoulli Sampling
noncomputable section

namespace Small

private theorem close {x : ℕ → ℝ} {p : ℝ} (h : Test x p (p/(1-p))) (hp : p < 1/3)
    (ht : 3*p < ∑ i ∈ range 7,x i) (hs : 9/10 ≤ ∑ i ∈ range 7,x i ∨ 9/35 ≤ p) (hc : x 0 ≤ p) : False := by
  norm_num [sum_range_succ] at ht hs
  have h23 : x 3+x 2 ≤ p := le_of_not_gt fun hw => hw.not_ge (cut23_23 h hw)
  have h13 : x 3+x 1 ≤ p := by
    by_contra! hw
    linarith only [ht,hp,cut13_04 h hw,h23,cut13_156 h hw]
  have h06 : x 6+x 0 ≤ p := by
    by_contra! hw
    linarith only [ht,hp,cut06_145 h hw,cut06_235 h hw,hc,h.ord.mono 5 6 (by decide) (by decide)]
  have h05 : x 5+x 0 ≤ p := by
    by_contra! hw
    linarith only [ht,hp,h06,cut05_245 h hw,h13]
  have h12 : x 2+x 1 ≤ p := by
    by_contra! hw
    linarith only [ht,hp,h05,h13,cut12_246 h hw]
  have h03 : x 3+x 0 ≤ p := by
    by_contra! hw
    linarith only [ht,hp,h05,h13,cut03_246 h hw]
  have h01 : x 1+x 0 ≤ p := by
    by_contra! hw
    linarith only [ht,hp,h03,h12,cut01_356 h hw,h.ord.mono 3 4 (by decide) (by decide)]
  have h01' := h.ord.mono 0 1 (by decide) (by decide)
  have h12' := h.ord.mono 1 2 (by decide) (by decide)
  have h23' := h.ord.mono 2 3 (by decide) (by decide)
  have h34' := h.ord.mono 3 4 (by decide) (by decide)
  have h45' := h.ord.mono 4 5 (by decide) (by decide)
  have h56' := h.ord.mono 5 6 (by decide) (by decide)
  have hr : 9/26 ≤ p/(1-p) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-p)]
    rcases hs with hs|hs <;> linarith only [hs,h01,h01',h12',h23',h34',h45',h56']
  have hw : p < x 6 + x 5 + x 4 := by
    linarith only [ht,h01,h23,hp]
  exact hw.not_ge (cut456_456 h hr hw)

theorem eq_win {m} (w : Fin m → ℝ) (p : ℝ) (hs : ∑ i,w i = 1) :
    strictExceedance w p = win w p := by
  rw [← pr_eq]
  unfold pr win
  apply E_congr
  intro v
  have hz : Z w p v = (∑ i ∈ support v,w i)-p := by
    simp only [Z,mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]
    simp only [atom,mul_ite,mul_one,mul_zero,support,sum_filter]
  simp only [ind,hz,sub_pos,winSet,mem_filter,mem_univ,true_and]

theorem heavy {p : ℝ} (hl : 1/4 ≤ p) (hu : p < 1/3)
    (w : Fin 7 → ℝ) (hw : ∀ i, 0 ≤ w i) (hcap : ∀ i,w i ≤ p)
    (htot : 3*p < ∑ i,w i) (hbig : 9/10 ≤ ∑ i,w i ∨ 9/35 ≤ p) :
    p < strictExceedance w p := by
  let e := Tuple.sort (fun i => -w i)
  let x := fun i : ℕ => if hi : i < 7 then w (e ⟨i,hi⟩) else 0
  have he (i : Fin 7) : x i.val = w (e i) := dite_eq_left i.isLt
  have hm : Ordered 7 x := by
    constructor
    · intro i
      unfold x
      split <;> simp [hw]
    · intro i j hij hj
      simp only [x,dite_eq_left hj,dite_eq_left (hij.trans_lt hj)]
      exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -w i)
        (show (⟨i,hij.trans_lt hj⟩ : Fin 7) ≤ ⟨j,hj⟩ from hij))
  have ht : ∑ i ∈ range 7,x i = ∑ i,w i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [he]
    exact Equiv.sum_comp e w
  have hc : x 0 ≤ p := by
    rw [show x 0 = w (e 0) by exact he 0]
    exact hcap _
  by_contra! hf
  have h' : strictExceedance (fun i : Fin 7 => x i.val) p ≤ p := by
    rw [funext he]
    exact (monotone p (by linarith) (by linarith) w hw e.toEmbedding).trans hf
  have hp : p < 1 := by linarith
  have hr : 1/3 ≤ p/(1-p) := (le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith)
  exact close ⟨hm,hr,odds (n:=6) x p hp h'⟩ hu (by rw [ht]; exact htot) (by rw [ht]; exact hbig) hc

theorem seven {p : ℝ} (hl : 1/4 ≤ p) (hu : p < 1/3) : CappedAt 7 p := by
  intro w hw hs hc
  exact heavy hl hu w hw hc (by linarith) (.inl (by linarith))

theorem drop {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (h : CappedAt (m+1) p) : CappedAt m p := by
  intro w hw hs hcap
  let u : Fin (m+1) → ℝ := Fin.cons 0 w
  have h0 (i) : 0 ≤ u i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [u,hw]
  have h1 (i) : u i ≤ p := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [u,hcap,hp]
  have ht : ∑ i,u i = 1 := by simp [u,Fin.sum_univ_succ,hs]
  have hh := h u h0 ht h1
  rw [eq_win _ p ht] at hh
  have he : win u p = win w p := by
    unfold win
    rw [E_succ]
    apply E_congr
    intro v
    simp [Z_cons,u]
    <;> ring
  rw [eq_win w p hs,← he]
  exact hh

end Small

/-- No limit on the number of positive weights. Only a lower bound
on the mass of some seven coordinates is needed. -/
theorem capped_heavy_seven {p : ℝ} (hl : 1/4 ≤ p) (hu : p < 1/3)
    {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hcap : ∀ i,w i ≤ p)
    (e : Fin 7 ↪ Fin m) (htot : 3*p < ∑ i,w (e i))
    (hbig : 9/10 ≤ ∑ i,w (e i) ∨ 9/35 ≤ p) :
    p < strictExceedance w p :=
  (Small.heavy hl hu (w ∘ e) (fun i => hw _) (fun i => hcap _) htot hbig).trans_le
    (Small.monotone p (by linarith) (by linarith) w hw e)

theorem capped_seven {m : ℕ} (hm : m ≤ 7) {p : ℝ} (hp : 0 < p) (hu : p < 1/3) :
    CappedAt m p := by
  have band (y : ℝ) (hl : 1/4 ≤ y) (hh : y < 1/3) : CappedAt m y := by
    have aux (a b : ℕ) (hab : a ≤ b) (h : CappedAt b y) : CappedAt a y := by
      induction b,hab using Nat.le_induction with
      | base => exact h
      | succ b _ ih => exact ih (Small.drop (by linarith) h)
    exact aux m 7 hm (Small.seven hl hh)
  have b5 := bias_step (by norm_num : (0:ℝ) < 1/4) le_rfl band
  norm_num at b5
  have b6 := bias_step (by norm_num : (0:ℝ) < 1/5) (by norm_num) b5
  norm_num at b6
  have b7 := bias_step (by norm_num : (0:ℝ) < 1/6) (by norm_num) b6
  norm_num at b7
  rcases le_total p (1/7) with h|h
  · exact fun w hw hs hc => bernoulli_strict_one_seventh_nonneg w hp h hw hs hc
  · exact b7 p h hu

theorem restricted_mms_seven (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 0 < k → (3+ε)*k ≤ n →
      ∀ x : Fin n → ℝ, 0 ≤ ∑ i,x i →
      (univ.filter fun i => 0 ≤ x i).card ≤ 7 →
      (∀ i j, x i < 0 → x j < 0 → x i = x j) →
      (n-1).choose (k-1) ≤ (nonnegKSubsets n k x).card := by
  apply restricted_mms_of_surplus 7 ε hε
  intro m hm p w hp hq
  have hu : 1/(3+ε) < 1/3 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  exact capped_seven hm (by linarith : 0 < p) (hq.trans_lt hu) w

theorem bernoulli_seven {m : ℕ} (hm : m ≤ 7) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/3)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i = 1) :
    p ≤ exceedance w p := by
  rcases hp.eq_or_lt with h|h
  · subst p
    exact sum_nonneg fun v _ => by split <;> positivity
  rcases hu.eq_or_lt with hh|hh
  · subst p
    simpa using bernoulli_exceedance_unit_fraction (q:=3) (by decide) w hs
  have he : p ≤ strictExceedance w p := by
    by_cases hc : ∀ i,w i ≤ p
    · exact (capped_seven hm h hh w hw hs hc).le
    · obtain ⟨i,hi⟩ := not_forall.mp hc
      exact strict_of_heavy w p hp (by linarith) hw i (lt_of_not_ge hi)
  apply he.trans
  apply sum_le_sum
  intro v _
  split_ifs with h1 h2
  · rfl
  · exact (h2 h1.le).elim
  · have : 0 ≤ 1-p := by linarith
    positivity
  · rfl

/-- Precisely delimit the remaining capped case for the two reductions.
No assumption of a bound on the number of coordinates in the targets. -/
theorem last_band_of_tail
    (tail : ∀ (m : ℕ) (p : ℝ), 8 ≤ m → 1/4 < p → p < 1/3 →
      ∀ w : Fin m → ℝ, (∀ i,0 ≤ w i) → ∑ i,w i = 1 → (∀ i,w i ≤ p) →
      (∀ e : Fin 7 ↪ Fin m, 3*p < ∑ i,w (e i) →
        (∑ i,w (e i)) < 9/10 ∧ p < 9/35) → p < strictExceedance w p) :
    LastBand := by
  intro m p hl hu
  rcases hl.eq_or_lt with h|h
  · subst p; exact quarter m
  rcases lt_or_ge m 8 with hm|hm
  · exact capped_seven (by omega) (by linarith) hu
  intro w hw hs hc
  by_contra! hfail
  refine hfail.not_gt (tail _ _ hm h hu w hw hs hc ?_)
  intro e he
  exact ⟨lt_of_not_ge fun h' => hfail.not_gt (capped_heavy_seven hl hu w hw hc e he (.inl h')),
    lt_of_not_ge fun h' => hfail.not_gt (capped_heavy_seven hl hu w hw hc e he (.inr h'))⟩

end
end ManickamMiklosSinghi
