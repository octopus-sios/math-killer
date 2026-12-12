import Conjectures.BalancedArrays.U24Peaks
import Mathlib.Analysis.Real.Sqrt

/-! No phase strips at the upper end: prove Turán directly at a middle-row
zero. The eight signed half-angle alternatives give a lower bound for
the leading mass uniform in the degree. -/
namespace BalancedArrays.U24
noncomputable section
open Finset Complex

theorem slack_end {a : ℝ} {n : ℕ} (hn : 81 ≤ n)
    (ha : 0 < a) (ha' : a ≤ 4/45) (hh : 9/20 ≤ n*a) :
    let D := (1-8/5*a)^(n-1)
    D*(28/25+13*a)+6*a < 3/4 := by
  let D := (1-8/5*a)^(n-1)
  have hb : 0 ≤ 1-8/5*a := by linarith
  have hd : 0 ≤ D := pow_nonneg hb _
  have H := one_add_mul_le_pow (show -2 ≤ 8/5*a by linarith) (n-1)
  have G : ((1+8/5*a)*(1-8/5*a))^(n-1) ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
  rw [mul_pow] at G
  have hp := mul_le_mul_of_nonneg_right H hd
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hp
  have h₀ : (1+8/5*((n:ℝ)-1)*a)*D ≤ 1 := by unfold D at *;linarith
  have h₁ : (81:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (1+128*a)*D ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right h₁ (mul_nonneg ha.le hd)]
  change D*(28/25+13*a)+6*a < 3/4
  rcases le_total a (11/2000) with h|h
  · have H' : D ≤ 59/100 := by linarith [mul_le_mul_of_nonneg_right hh hd,mul_le_mul_of_nonneg_right h hd]
    linarith [mul_le_mul_of_nonneg_right h hd]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+128*a by positivity)
  linarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 28/25+13*a by positivity),
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha')]

private theorem combine {ι : Type} [Fintype ι] {m n : ℕ} {a D : ℝ}
    (hm : 80 ≤ m) (ha : 0 < a) (hd : 0 ≤ D) (hs : D*(28/25+13*a)+6*a < 3/4)
    (e : ι → ℝ) (he : ∀ i, 0 ≤ e i) (E : 0 < ∑ i, e i ^ m)
    (B : ∑ i, ((1+e i)/2)^m ≤ 8*∑ i, e i ^ m)
    (F : ℕ → ι → ℂ)
    (L : ∀ i, (1-D)*e i^m - (10*a+D*(35/3*a))*(major (e i)^m-e i^m) - 11/10*loss m (e i) ≤ (F n i).re)
    (U : ∀ i j, n-1 ≤ j → ‖F (j+1) i - F j i‖ ≤
      11/10*loss m (e i)+D*(loss m (e i)+3*a*(major (e i)^m+loss m (e i))))
    (j : ℕ) (hj : n-1 ≤ j) :
    101/100*‖(∑ i, F (j+1) i) - ∑ i, F j i‖ < ‖∑ i, F n i‖ := by
  apply lt_of_lt_of_le _ ((le_abs_self _).trans (abs_re_le_norm _))
  rw [← sum_sub_distrib,re_sum]
  have h := sum_le_sum (s:=univ) (fun i _ => L i)
  have H := (norm_sum_le _ _).trans (sum_le_sum (s:=univ) (fun i _ => U i j hj))
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at h H
  rw [← sum_sub_distrib] at H
  let P := ∑ i, e i^m
  let Q := ∑ i, major (e i)^m
  let T := ∑ i, loss m (e i)
  have h₁ : Q ≤ 8/5*P := mass hm e he B
  have h₂ : T ≤ 27/250*P := by unfold T loss P;rw [← mul_sum];linarith
  have h₃ : Q+T ≤ 7/4*P := by linarith
  have h₄ : 11/10*T+D*(T+3*a*(Q+T)) ≤ (3/25+D*(11/100+21/4*a))*P := by
    have H₁ : T+3*a*(Q+T) ≤ (11/100+21/4*a)*P := by
      linarith [mul_le_mul_of_nonneg_left h₃ ha.le]
    linarith [mul_le_mul_of_nonneg_left H₁ hd]
  have h₅ : (10*a+D*(35/3*a))*(Q-P) ≤ (6*a+7*D*a)*P := by
    linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 10*a+D*(35/3*a) by positivity)]
  have h₆ : D*(28/25+13*a)*P +6*a*P < 3/4*P := by rw [← add_mul];exact mul_lt_mul_of_pos_right hs E
  have h₇ : 0 ≤ D*P := mul_nonneg hd E.le
  have h₈ := mul_nonneg ha.le h₇
  unfold P Q T at *
  linarith

theorem disks_normal {s : ℂ} (hs : 0 < s.im) (h : ‖s‖ ≤ 101/100*s.im)
    (Z : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n)
    (h₁ : 101/100*‖Z n - Z (n-1)‖ < ‖Z n‖)
    (h₂ : 101/100*‖Z (n+1) - Z n‖ < ‖Z n‖) :
    Disks s (s^(n-1)*Z (n-1)) (s^n*Z n) (s^(n+1)*Z (n+1)) := by
  have hp : 0 < ‖s‖ := by linarith [le_abs_self s.im,abs_im_le_norm s]
  constructor
  · rw [← mul_assoc,← pow_succ',← mul_sub,norm_mul,norm_mul,pow_succ s,norm_mul]
    linarith [mul_lt_mul_of_pos_left h₂ (show 0 < s.im*‖s^n‖ by rw [norm_pow]; positivity),
      mul_le_mul_of_nonneg_right h (show 0 ≤ ‖s^n‖*‖Z (n+1)-Z n‖ by positivity)]
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hn,← mul_sub,norm_mul,norm_mul]
  linarith [mul_lt_mul_of_pos_left h₁ (show 0 < s.im*‖s^n‖ by rw [norm_pow]; positivity),
    mul_le_mul_of_nonneg_right h (show 0 ≤ ‖s^n‖*‖Z n-Z (n-1)‖ by positivity)]

def sample {N : ℕ} (ω : ℂ) (u : ℝ) (j : ℕ) (i : Grid N) :=
  let x := ω^i.1.val
  let y := ω^i.2.1.val
  let z := ω^i.2.2.val
  (orient flip (ray u) x y z /peak u)^j + (orient flip (ray (-u)) x y z /peak u)^j

variable {N n : ℕ} {u : ℝ} {ω : ℂ}

private theorem peak_pos (hu : 15/4 ≤ u) : 0 < (peak u).im := by
  rw [peak_im]; nlinarith

theorem weighted_re (ho : IsPrimitiveRoot ω N) (hn : 2*n < N) (hu : 15/4 ≤ u) :
    (peak u^n * ∑ i : Grid N, sample ω u n i).re = 2*N^3 * val n (4*u^4) := by
  have hp : peak u ≠ 0 := by intro h; have := peak_pos hu; simp [h] at this
  have H : peak u^n * ∑ i : Grid N, sample ω u n i =
      moment N ω (ray u) flip n + moment N ω (ray (-u)) flip n := by
    simp only [mul_sum,sample,div_pow,mul_add,mul_div_cancel₀ _ (pow_ne_zero _ hp),
      sum_add_distrib,Fintype.sum_prod_type,moment,quad,Finset.sum_range]
  rw [H,add_re,moment_re ho hn (ray_pow _) flip,moment_re ho hn (ray_pow _) flip,neg_pow]
  norm_num
  ring

set_option maxHeartbeats 800000 in
theorem upper_disks (ho : IsPrimitiveRoot ω N) (hN : 2*(n+1) < N)
    (hn' : 81 ≤ n) (hu : 15/4 ≤ u) (hn : 9/20 ≤ n*(1/(3*u))) :
    let Z := fun j => ∑ i : Grid N, sample ω u j i
    Disks (peak u) (peak u^(n-1)*Z (n-1)) (peak u^n*Z n) (peak u^(n+1)*Z (n+1)) := by
  let a := 1/(3*u)
  have ha : 0 < a := by unfold a; positivity
  have hu' : a ≤ 4/45 := by unfold a; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let m := n/2*2
  have hm : Even m := ⟨n/2,by unfold m;omega⟩
  have hmn : m ≤ n ∧ 80 ≤ m ∧ n ≤ m+1 := by unfold m;omega
  let e (i : Grid N) := |mesh ω mode i|
  have E : 0 < ∑ i, e i ^ m := by
    let j : Fin N := ⟨0,by omega⟩
    apply sum_pos' (fun i _ => hm.pow_nonneg _)
    refine ⟨(j,j,j),mem_univ _,?_⟩
    simp [e,mesh,j,mode,axis]
    norm_num
  have hw := ho.norm'_eq_one (by omega)
  have hc (i : Grid N) : ∃ z w, Control m n a ((1-8/5*a)^(n-1)) (e i) z w ∧
      ∀ j, sample ω u j i = z^j+w^j := by
    obtain ⟨c,h,H,G⟩ := corners u (x:=ω^i.1.val) (y:=ω^i.2.1.val) (z:=ω^i.2.2.val)
      (by simp [hw]) (by simp [hw]) (by simp [hw])
    refine ⟨_,_,(modes hu H).bound (by positivity) hu' hmn.2.1 (by omega) hmn.2.2,?_⟩
    intro j
    simp only [sample,div_pow,← add_div,G]
  have H : ∀ j, n-1 ≤ j →
      101/100*‖(∑ i : Grid N, sample ω u (j+1) i) - ∑ i : Grid N, sample ω u j i‖ <
      ‖∑ i : Grid N, sample ω u n i‖ := by
    apply combine hmn.2.1 ha (pow_nonneg (by linarith : 0 ≤ 1-8/5*a) _) (slack_end hn' ha hu' hn) e (fun _ => abs_nonneg _) E (eighth ho (by omega) hm)
    · intro i
      obtain ⟨z,w,h,h'⟩ := hc i
      rw [h']; exact h.lower
    intro i j hj
    obtain ⟨z,w,h,h'⟩ := hc i
    rw [h',h']; exact h.step j hj
  refine disks_normal (peak_pos hu) (peak_bounds hu).2.1 (fun j => ∑ i : Grid N, sample ω u j i) n (by omega) ?_ (H n (by omega))
  simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using H (n-1) le_rfl

theorem upper (hn : 81 ≤ n) (hu : 15/4 ≤ u)
    (hz : val n (4*u^4) = 0) : Turan n (4*u^4) := by
  have hx := outer n (by omega) (4*u^4) (by positivity) hz
  have hnu : 9/20 ≤ n*(1/(3*u)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    by_contra! h
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) n) h.le 4,show 0 ≤ u^4 by positivity]
  let N := 2*(n+1)+1
  have hN : 2*(n+1) < N := by unfold N; omega
  have ho := Complex.isPrimitiveRoot_exp N (by omega)
  have H := upper_disks ho hN hn hu hnu
  dsimp only at H
  have G := H.negative (by rw [weighted_re ho (by omega) hu,hz,mul_zero])
  rw [weighted_re ho (by omega) hu,weighted_re ho hN hu] at G
  unfold Turan
  rw [hz,zero_pow (by decide : 2 ≠ 0)]
  apply neg_of_mul_neg_right (a:=(2*(N:ℝ)^3)^2) _ (by positivity)
  convert G using 1
  ring

/-- Only the bounded middle and lower range remains in the Turán test. -/
theorem reduce_radial (m : ℕ)
    (h : ∀ n : ℕ, 81 ≤ n → n ≤ m → ∀ u : ℝ, 0 < u → u < 15/4 →
      1 < (n:ℝ)^4*(4*u^4) → val n (4*u^4) = 0 → Turan n (4*u^4)) :
    Alternates m 4 2 (D (m+1) 4 2) := by
  apply reduce_to_turan
  intro n hn hm x hx hl _ hz
  let v := Real.sqrt (x/4)
  let u := Real.sqrt v
  have hv : 0 < v := by unfold v; positivity
  have hu : 0 < u := by unfold u; positivity
  have e : x = 4*u^4 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,show u^2=v from Real.sq_sqrt hv.le,
      show v^2=x/4 from Real.sq_sqrt (by positivity)]
    ring
  rw [e] at hz hl ⊢
  rcases lt_or_ge u (15/4) with H|H
  · exact h n hn hm u hu H hl hz
  exact upper hn H hz

end
end BalancedArrays.U24
