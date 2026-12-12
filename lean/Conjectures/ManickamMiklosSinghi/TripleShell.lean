import Conjectures.ManickamMiklosSinghi.TripleMargin

/-! Compact parameter reduction by minimal dimension. -/
namespace ManickamMiklosSinghi
open Finset Bernoulli
noncomputable section
namespace Triple

variable {n : ℕ} {a b c p : ℝ} {w : Fin n → ℝ}

/-- The residual variance is one. The two credit inequalities on this
same residual law are available even if it is not itself capped. -/
def Shell : Prop :=
  ∀ (p a b c : ℝ), 1/4 < p → p < 1/3 → 0 < c → c ≤ b → b ≤ a →
    b < 8 → a-p*(a+b+c) < 33/8 →
    7/10 * Real.sqrt (1+p*(1-p)*(b^2+c^2)) < b →
    ∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 ≤ w i ∧ w i ≤ c) →
      p*(1-p)*W w 2 = 1 → a ≤ p*(a+b+c+∑ i,w i) →
      Credit p (tail w p) → p < mix (tail w p) p a b c

theorem solve (H : Shell) (hp : 1/4 < p) (hu : p < 1/3)
    (ih : CappedAt n p) (ih' : CappedAt (n+1) p)
    (hc : 0 < c) (hb : c ≤ b) (ha : b ≤ a)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ c)
    (hv : p*(1-p)*W w 2 = 1) (hcap : a ≤ p*(a+b+c+∑ i,w i))
    (hbig : 7/10 * Real.sqrt (1+p*(1-p)*(b^2+c^2)) < b) :
    p < mix (tail w p) p a b c := by
  have hn := fun i => (hw i).1
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have hs : 0 < ∑ i,w i := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
      by_contra! h
      have he : ∀ i,w i = 0 := fun i => le_antisymm (h i) (hn i)
      simp [W,he] at hv
    exact sum_pos' (fun j _ => hn j) ⟨i,mem_univ _,hi⟩
  have h := credit hp0 hp1 ih ih' w hn hs
  rcases le_or_gt (33/8) (a-p*(a+b+c)) with hd|hd
  · exact large_margin hp.le hu hn hv (by linarith) (by linarith) hc.le hcap hd
  rcases lt_or_ge b 8 with h8|h8
  · exact H p a b c hp hu hc hb ha h8 hd hbig n w hw hv hcap h
  have hle (x) : tail w p x ≤ 1 :=
    (E_ind_bounds hp0.le hp1.le (fun v => x < Z w p v)).2
  exact separated h hp.le hu hc.le hb ha rfl (by norm_num : (0:ℝ) < 1)
    (lower hp0.le hp1.le hv) hle (by linarith) (by linarith)

theorem reduce (H : Shell) (hp : 1/4 < p) (hu : p < 1/3)
    (ih : CappedAt n p) (ih' : CappedAt (n+1) p)
    (hc : 0 ≤ c) (hb : c ≤ b) (ha : b ≤ a)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ c)
    (hs : a+b+c+(∑ i,w i) = 1) (hcap : a ≤ p) :
    p < win (Fin.cons a (Fin.cons b (Fin.cons c w))) p := by
  let v : Fin (n+3) → ℝ := Fin.cons a (Fin.cons b (Fin.cons c w))
  have hs' : ∑ i,v i = 1 := by
    simp only [v,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    linarith
  have hv : ∀ i, 0 ≤ v i := by
    intro i
    refine Fin.cases (by change 0 ≤ a; linarith) (fun j => ?_) i
    refine Fin.cases (by change 0 ≤ b; linarith) (fun k => ?_) j
    refine Fin.cases hc (fun l => (hw l).1) k
  have hm : ∀ i, i ≠ 0 → v i ≤ b := by
    intro i
    refine Fin.cases (by simp) (fun j _ => ?_) i
    refine Fin.cases (by exact le_rfl) (fun k => ?_) j
    refine Fin.cases hb (fun l => (hw l).2.trans hb) k
  rcases le_or_gt b (7/10 * residualSD v p 0) with h|h
  · rw [← Small.eq_win v p hs']
    exact bernoulli_one_exception v hp.le hu.le hv hs' 0 hcap
      (fun i hi => (hm i hi).trans h)
  have he : ∃ i, 0 < w i := by
    by_contra! h'
    have hz : ∀ i,w i = 0 := fun i => le_antisymm (h' i) (hw i).1
    simp only [hz,sum_const_zero,add_zero] at hs
    linarith
  obtain ⟨i,hi⟩ := he
  let s := bernoulliSD w p
  have hs0 : 0 < s := Real.sqrt_pos.mpr
    (mul_pos (mul_pos (by linarith) (by linarith))
      (sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_pos hi⟩))
  have hsq : p*(1-p)*W w 2 = s^2 := by
    have hg : 0 ≤ W w 2 := sum_nonneg fun _ _ => sq_nonneg _
    exact (Real.sq_sqrt (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hg)).symm
  let u := fun j => w j/s
  have hn (j) : 0 ≤ u j ∧ u j ≤ c/s :=
    ⟨div_nonneg (hw j).1 hs0.le,div_le_div_of_nonneg_right (hw j).2 hs0.le⟩
  have hsc : a/s ≤ p*(a/s+b/s+c/s+∑ i,u i) := by
    unfold u
    rw [← sum_div,← add_div,← add_div,← add_div,hs,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right hcap hs0.le
  have hr : residualSD v p 0 / s = Real.sqrt (1+p*(1-p)*((b/s)^2+(c/s)^2)) := by
    have hn' : 0 ≤ p*(1-p)*(W v 2-(v 0)^2) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith))
      simp only [v,W_succ,Fin.cons_zero,Fin.cons_succ]
      linarith only [sq_nonneg b,sq_nonneg c,
        show 0 ≤ W w 2 from sum_nonneg fun _ _ => sq_nonneg _]
    unfold residualSD
    conv_lhs => rhs; rw [← Real.sqrt_sq hs0.le]
    rw [← Real.sqrt_div hn']
    congr 1
    simp only [v,W_succ,Fin.cons_zero,Fin.cons_succ]
    field_simp
    linarith only [hsq]
  have hbig : 7/10 * Real.sqrt (1+p*(1-p)*((b/s)^2+(c/s)^2)) < b/s := by
    rw [← hr,← mul_div_assoc]
    exact div_lt_div_of_pos_right h hs0
  have e : (fun i => v i/s) = Fin.cons (a/s) (Fin.cons (b/s) (Fin.cons (c/s) u)) := by
    funext j
    refine Fin.cases (by rfl) (fun k => ?_) j
    refine Fin.cases (by rfl) (fun l => ?_) k
    exact Fin.cases (by rfl) (fun _ => rfl) l
  rw [← win_div v p s hs0,e,win_mix]
  exact solve H hp hu ih ih' (div_pos (hi.trans_le (hw i).2) hs0)
    (div_le_div_of_nonneg_right hb hs0.le) (div_le_div_of_nonneg_right ha hs0.le)
    hn (Stein.scale w p s hs0 hsq) hsc hbig

end Triple

theorem last_band_of_shell (H : Triple.Shell) : LastBand := by
  intro m p hp hu
  rcases hp.eq_or_lt with he|hl
  · subst p
    exact quarter m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases lt_or_ge m 8 with hm|hm
    · exact capped_seven (by omega) (by linarith) hu
    obtain ⟨n,rfl⟩ : ∃ n, m = n+3 := ⟨m-3,by omega⟩
    intro w hw hs hc
    let e := Tuple.sort (fun i => -w i)
    let v := fun i => w (e i)
    have hsort : Antitone v := fun _ _ hij =>
      neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -w i) hij)
    let a := v 0
    let b := v (0 : Fin (n+2)).succ
    let c := v (0 : Fin (n+1)).succ.succ
    let u := fun i : Fin n => v i.succ.succ.succ
    have hv : v = Fin.cons a (Fin.cons b (Fin.cons c u)) := by
      funext i
      refine Fin.cases (by rfl) (fun j => ?_) i
      refine Fin.cases (by rfl) (fun k => ?_) j
      exact Fin.cases (by rfl) (fun _ => rfl) k
    have hsum : ∑ i,v i = 1 := (Equiv.sum_comp e w).trans hs
    rw [hv] at hsum
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at hsum
    rw [Small.eq_win w p hs,← win_perm w p e]
    change p < win v p
    rw [hv]
    exact Triple.reduce (w:=u) (a:=a) (b:=b) (c:=c) H hl hu
      (ih n (by omega)) (ih (n+1) (by omega)) (hw _) (hsort (by simp only [Fin.le_def,Fin.val_succ,Fin.val_zero]; omega)) (hsort (by simp only [Fin.le_def,Fin.val_succ,Fin.val_zero]; omega))
      (fun i => ⟨hw _,hsort (by simp only [Fin.le_def,Fin.val_succ,Fin.val_zero]; omega)⟩) (by linarith only [hsum]) (hc _)

end
end ManickamMiklosSinghi
