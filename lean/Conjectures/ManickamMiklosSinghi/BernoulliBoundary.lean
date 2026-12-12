import Conjectures.ManickamMiklosSinghi.Transfer

/-! Reduction of both published Bernoulli statements to the same capped
surplus, and the explicit three-coordinate obstruction just above 1/3. -/
namespace ManickamMiklosSinghi

open Finset Bernoulli Sampling
noncomputable section

/-- If one coordinate alone wins strictly, no surplus hypothesis is needed. -/
theorem strict_of_heavy {m} (w : Fin m → ℝ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (i : Fin m) (hi : p < w i) : p ≤ strictExceedance w p := by
  let d := fun j : Fin m => if i = j then (1:ℝ) else 0
  have hm := (moments d p).1
  have he : Z d p = (fun v => atom (v i)-p) := by
    funext v
    simp [Z,d]
  rw [he,E_sub,E_const] at hm
  rw [← pr_eq]
  apply le_trans (sub_eq_zero.mp hm).symm.le
  apply E_mono hp hp'
  intro v
  by_cases hv : v i = true
  · have h : p < ∑ j ∈ support v,w j :=
      hi.trans_le (single_le_sum (fun j _ => hw j) (show i ∈ support v by simp [support,hv]))
    simp [atom,hv,ind,winSet,h]
  · simp only [atom,hv,ite_false]
    exact (ind_bounds _).1

theorem strict_bernoulli_of_surplus
    (sur : ∀ m q, q < 1/3 → Surplus m q)
    {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 < p) (hp' : p < 1/3)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i = 1) :
    p ≤ strictExceedance w p ∧ ((∀ i,w i ≤ p) → p < strictExceedance w p) := by
  by_cases h : ∀ i,w i ≤ p
  · have hwin : p < strictExceedance w p := by
      rcases le_total p (1/7) with h7|h7
      · exact bernoulli_strict_one_seventh_nonneg w hp h7 hw hs h
      · exact sur m p hp' p w h7 le_rfl hw hs h
    exact ⟨hwin.le,fun _ => hwin⟩
  · refine ⟨?_,fun h' => (h h').elim⟩
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact strict_of_heavy w p hp.le (by linarith) hw i (lt_of_not_ge hi)

theorem inclusive_bernoulli_of_surplus
    (sur : ∀ m q, q < 1/3 → Surplus m q)
    {m : ℕ} (w : Fin m → ℝ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/3)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i = 1) : p ≤ exceedance w p := by
  rcases hp.eq_or_lt with h|h
  · subst p
    exact sum_nonneg fun v _ => by split <;> positivity
  rcases hp'.eq_or_lt with h'|h'
  · subst p
    simpa using bernoulli_exceedance_unit_fraction (q:=3) (by decide) w hs
  apply (strict_bernoulli_of_surplus sur w h h' hw hs).1.trans
  apply sum_le_sum
  intro v _
  split_ifs with h1 h2
  · rfl
  · exact (h2 h1.le).elim
  · have : 0 ≤ 1-p := by linarith
    positivity
  · rfl

theorem milojevicSudakovOne_of_surplus
    (sur : ∀ m q, q < 1/3 → Surplus m q) : milojevicSudakovConjectureOne :=
  fun _ hp hq _ w hw hs => inclusive_bernoulli_of_surplus sur w hp hq (fun i => (hw i).le) hs

theorem bernoulli_third_sharp (p : ℝ) (hp : 1/3 < p) (hq : p < 1/2) :
    ∃ w : Fin 3 → ℝ, (∀ i,0 < w i) ∧ (∑ i,w i = 1) ∧ exceedance w p < p := by
  let w := fun _ : Fin 3 => (1:ℝ)/3
  refine ⟨w,fun _ => by norm_num [w],by norm_num [w],?_⟩
  let f := fun v : Cube 3 =>
    ind (p ≤ atom (v 0)/3 + atom (v 1)/3 + atom (v 2)/3)
  have he : exceedance w p = E p f := by
    unfold E exceedance
    apply sum_congr rfl
    intro v _
    have hs : ∑ i ∈ support v,w i = atom (v 0)/3 + atom (v 1)/3 + atom (v 2)/3 := by
      simp only [support,sum_filter,Fin.sum_univ_succ,w,atom]
      simp [ite_div,add_assoc]
    rw [hs,bernoulli_mass_eq]
    simp [f,ind,mul_ite]
  have h1 : ¬ p ≤ 1/3 := hp.not_ge
  have h0 : ¬ p ≤ 0 := by linarith
  have h2 : p ≤ 1/3+1/3 := by linarith
  have h3 : p ≤ 1/3+1/3+1/3 := by linarith
  have hv : E p f = 3*p^2-2*p^3 := by
    have tri (a b c : Bool) : f (Fin.cons a (Fin.cons b (Fin.cons c (Fin.elim0 : Cube 0)))) =
        ind (p ≤ atom a/3 + atom b/3 + atom c/3) := by rfl
    rw [E_succ,E_succ,E_succ,E_zero_cube]
    simp only [tri,atom,Bool.false_eq_true,ite_true,ite_false,
      ind,zero_div,zero_add,add_zero,h1,h0,h2,h3]
    <;> ring
  rw [he,hv]
  nlinarith only [mul_pos (mul_pos (show 0 < p by linarith)
    (show 0 < 1-p by linarith)) (show 0 < 1-2*p by linarith)]

end
end ManickamMiklosSinghi
