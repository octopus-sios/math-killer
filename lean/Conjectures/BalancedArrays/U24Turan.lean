import Conjectures.BalancedArrays.U24Edge
import Conjectures.BalancedArrays.U24Cert

/-!
A phase-free reduction: it suffices to prove the strict Turán inequality
at a zero of the middle height, inside an explicit bounded interval.
-/
namespace BalancedArrays.U24
noncomputable section
open Polynomial

theorem quota_one (n : ℕ) :
    (a n 4 2 1:ℤ) = (n:ℤ)^4-4*n^2+3*n := by
  induction n with
  | zero => rw [off 0 1 (by decide)]; norm_num
  | succ n ih =>
    cases n with
    | zero => rw [off 1 1 (by decide)]; norm_num
    | succ n =>
      have H := recurrence n (↑(1:ℕ))
      dsimp only at H
      rw [show (↑(1:ℕ):ℤ)-1=↑(0:ℕ) by decide] at H
      simp only [baseL,a_zero,ih] at H
      push_cast at H ⊢
      apply mul_left_cancel₀ (show ((n:ℤ)-1)^2+5 ≠ 0 by nlinarith [sq_nonneg ((n:ℤ)-1)])
      linarith

theorem inner (n : ℕ) (hn : 13 ≤ n) (x : ℝ) (hx : 0 < x)
    (hz : (P n 4 2).eval (-x) = 0) : 1 < (n:ℝ)^4*x := by
  by_contra! hh
  have he : (a n 4 2 1:ℝ) = (n:ℝ)^4-4*n^2+3*n := by exact_mod_cast quota_one n
  have ha : R (P n 4 2) 0 < (n:ℝ)^4 := by
    simp only [R,params.coeff,a_zero,Nat.cast_one,div_one,zero_add,he]
    nlinarith [show (13:ℝ) ≤ n by exact_mod_cast hn]
  have hi := mul_lt_mul_of_pos_right ha hx
  have H := (params.regular n).center hx (show (0:ℝ) ≤ 0 by norm_num)
    (mul_nonneg (params.rnn n 0) hx.le) (by linarith) (Nat.zero_le _)
    (fun i hi => by omega) le_rfl
  simp [hz] at H

theorem outer (n : ℕ) (hn : 13 ≤ n) (x : ℝ) (hx : 0 < x)
    (hz : (P n 4 2).eval (-x) = 0) : x < (n:ℝ)^4 := by
  by_contra! hh
  have hd : D n 4 2 = n/2 := by rw [D]; omega
  have H : ∀ i, n/2=i+1 → 1 ≤ (2/3:ℝ)*(R (P n 4 2) i*x) := by
    intro i hi
    have hc := (params.support n i).mpr (by omega)
    rw [R]
    rw [params.coeff] at hc
    rw [params.coeff,params.coeff]
    field_simp
    have hb : (3:ℝ)*a n 4 2 i ≤ 2*(n:ℝ)^4*a n 4 2 (i+1) := by
      exact_mod_cast top_ratio n hn i hi
    linarith [mul_le_mul_of_nonneg_right hh
      (show 0 ≤ (a n 4 2 (i+1):ℝ) by positivity)]
  have he := (params.regular n).center hx (by norm_num : (0:ℝ) ≤ 2/3)
    (le_refl (0:ℝ)) (by norm_num) (degree n).ge H
    (by rw [params.roff n hd.le,zero_mul])
  simp [hz] at he

def val (n : ℕ) (x : ℝ) := (P n 4 2).eval (-x)

def Turan (n : ℕ) (x : ℝ) : Prop :=
  val (n-1) x * val (n+1) x < val n x ^ 2

/-- Only zeros of the middle row have to be tested. -/
def TestAt (n : ℕ) : Prop :=
  ∀ x : ℝ, 0 < x → 1 < (n:ℝ)^4*x → x < (n:ℝ)^4 → val n x = 0 → Turan n x

private theorem from_full (n : ℕ) (h : Alternates n 4 2 (D (n+1) 4 2)) :
    Around (P n 4 2) (P (n+1) 4 2) := by
  have h₁ := params.d_succ n
  unfold Alternates at h
  dsimp only at h
  rw [min_eq_right h₁.1,min_self,← params.deg,← params.deg] at h
  rw [← params.deg,← params.deg] at h₁
  obtain ⟨u,v,hu,hv,hl,hr⟩ := h
  refine ⟨(params.regular _).ends,(params.regular _).ends,h₁.1,h₁.2,v,hv,?_⟩
  intro i hi
  apply (params.regular _).ends.sign hu (by omega)
  constructor
  · intro j hj
    rcases Nat.eq_or_lt_of_le (show j+1 ≤ i from hj) with h'|h'
    · subst i; exact hr j hi
    exact (hr j (by omega)).trans (hv.inc _ _ h' hi)
  intro j hj hj'
  rcases Nat.eq_or_lt_of_le hj with rfl|h'
  · exact hl _ hj'
  exact (hl _ (by omega)).trans (hu.inc _ _ h' hj')

theorem turan_step (n : ℕ) (hn : 13 ≤ n)
    (h : Around (P (n-1) 4 2) (P n 4 2)) (ht : TestAt n) :
    Around (P n 4 2) (P (n+1) 4 2) := by
  have hd := params.d_succ n
  rw [← params.deg,← params.deg] at hd
  obtain ⟨u,hu,_⟩ := h.2.2.2.2
  have H : Faces (P n 4 2) (P (n+1) 4 2) u := by
    intro i hi
    have hz := hu.root i hi
    have hp := hu.pos i hi
    have hs := ht (u i) hp (inner n hn _ hp hz) (outer n hn _ hp hz) hz
    unfold Turan val at hs
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at hs
    apply pos_of_mul_pos_right _ (h.at_root hu i hi).le
    rw [pow_succ]
    have he : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by rw [← mul_pow]; simp
    nlinarith only [hs,congrArg (fun z => z *
      (P (n-1) 4 2).eval (-u i) * (P (n+1) 4 2).eval (-u i)) he]
  obtain ⟨v,hv,hs,_⟩ := next_roots (params.regular _).ends
    (params.regular _).ends hu hd.2 H
  exact ⟨(params.regular _).ends,(params.regular _).ends,hd.1,hd.2,v,hv,hs⟩

theorem reduce_to_turan (m : ℕ) (h : ∀ n : ℕ, 81 ≤ n → n ≤ m → TestAt n) :
    Alternates m 4 2 (D (m+1) 4 2) := by
  induction m with
  | zero => exact through80 0 (by decide)
  | succ m ih =>
    by_cases hm : m+1 ≤ 80
    · exact through80 _ hm
    exact Around.conclusion params (turan_step (m+1) (by omega)
      (from_full m (ih (fun n hn hn' => h n hn (by omega)))) (h _ (by omega) le_rfl))

end
end BalancedArrays.U24
