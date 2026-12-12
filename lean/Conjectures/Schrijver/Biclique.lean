import Conjectures.Schrijver.Six

/-! Finite reverse Sidorenko inequality: two-edge-path comparison.
Following Sah–Sawhney–Stoner–Zhao §3, using a dual weight X^(a-c)
and only integer exponents in the two applications of Hölder. -/
namespace SchrijverEulerianOrientations
open Finset
noncomputable section

theorem weakStar {V C : Type*} [Fintype C] (s : Finset V) (hs : 0 < s.card)
    (u : C → ℝ) (f : C → V → ℝ) (p : ℝ) (q : V → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hf : ∀ x, ∀ i ∈ s, 0 ≤ f x i)
    (hq : ∀ i ∈ s, 0 ≤ q i)
    (hl : ∀ i ∈ s, ∑ x, u x * f x i ^ s.card ≤ p * q i ^ s.card) :
    (∑ x, u x * ∏ i ∈ s, f x i) ≤ p * ∏ i ∈ s, q i := by
  by_cases hp : ∀ i ∈ s, 0 < q i
  · exact (star s hs u f p q hu hf hp hl).1
  push Not at hp
  obtain ⟨i,hi,h⟩ := hp
  have he := le_antisymm h (hq i hi)
  have ht := hl i hi
  rw [he,zero_pow hs.ne',mul_zero] at ht
  rw [prod_eq_zero hi he,mul_zero]
  apply sum_nonpos
  intro x hx
  have hj (y) (_ : y ∈ univ) := mul_nonneg (hu y) (pow_nonneg (hf y i hi) s.card)
  have hz := (sum_eq_zero_iff_of_nonneg hj).mp (le_antisymm ht (sum_nonneg hj)) x hx
  rcases mul_eq_zero.mp hz with h|h
  · simp [h]
  rw [prod_eq_zero hi (eq_zero_of_pow_eq_zero h),mul_zero]

theorem blend {C : Type*} [Fintype C] (u f g : C → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (m n : ℕ) (hp : 0 < m+n) :
    (∑ i, u i * (f i ^ m * g i ^ n)) ^ (m+n) ≤
    (∑ i, u i * f i ^ (m+n)) ^ m * (∑ i, u i * g i ^ (m+n)) ^ n := by
  let S := (Finset.univ : Finset (Fin m ⊕ Fin n))
  let F (i : C) := Sum.elim (fun _ : Fin m => f i) (fun _ : Fin n => g i)
  have hc : S.card = m+n := by simp [S]
  have hn (i) (j) : 0 ≤ F i j := by cases j; exact hf _; exact hg _
  let q (j) := (∑ i, u i * F i j ^ S.card)^((S.card:ℝ)⁻¹)
  have hx (j) : 0 ≤ ∑ i, u i * F i j ^ S.card :=
    sum_nonneg fun i _ => mul_nonneg (hu i) (pow_nonneg (hn i j) _)
  have hq (j) : q j ^ S.card = ∑ i, u i * F i j ^ S.card :=
    Real.rpow_inv_natCast_pow (hx j) (by omega)
  have hh := weakStar S (by omega) u F 1 q hu (fun i j _ => hn i j)
    (fun j _ => Real.rpow_nonneg (hx j) _) (by intro j _; rw [one_mul,hq])
  rw [one_mul] at hh
  have hw := pow_le_pow_left₀ (sum_nonneg (fun i _ =>
    mul_nonneg (hu i) (prod_nonneg fun j _ => hn i j))) hh S.card
  rw [← prod_pow] at hw
  simp only [hq] at hw
  simp only [hc] at hw
  simpa [S,F,Fintype.prod_sum_type] using hw

namespace Bi
abbrev U := Color → ℝ
abbrev NN (u : U) := ∀ i, 0 ≤ u i
def wt (s : Weight) (i : Color) : ℝ := s.get i
def M (i j : Color) : ℝ := Four.M i j
theorem sym (i j) : M i j = M j i := Four.sys.sym i j
theorem pin_wt (v : Weight) (x i : Color) : wt (pin v x) i = wt v i * M x i :=
  Four.sys.update v x i
theorem nw (s : Weight) : NN (wt s) := fun _ => Nat.cast_nonneg _

variable {a b k : ℕ}
abbrev Seq (k : ℕ) := Fin k → Color
def W (v : U) (s : Seq k) := ∏ i, v (s i)
def H (u : U) (s : Seq k) := ∑ x, u x * ∏ i, M x (s i)
def K (a b : ℕ) (u v : U) := ∑ s : Seq b, W u s * H v s ^ a

theorem W_nn {v} (h : NN v) (s : Seq k) : 0 ≤ W v s := prod_nonneg fun _ _ => h _
theorem H_nn {u} (h : NN u) (s : Seq k) : 0 ≤ H u s :=
  sum_nonneg (fun i _ => mul_nonneg (h i) (prod_nonneg fun _ _ => Nat.cast_nonneg _))
theorem K_nn {u v} (hu : NN u) (hv : NN v) : 0 ≤ K a b u v :=
  sum_nonneg fun _ _ => mul_nonneg (W_nn hu _) (pow_nonneg (H_nn hv _) _)

theorem seq_sum (k : ℕ) (u : U) : ∑ s : Seq k, W u s = (∑ i, u i)^k := by
  simpa [W] using (Fintype.prod_sum (κ := fun _ : Fin k => Color) (fun _ i => u i)).symm

theorem K_sym (a b : ℕ) (u v : U) : K a b u v = K b a v u := by
  have he (k n : ℕ) (u : U) (s : Seq n) :
      H u s ^ k = ∑ t : Seq k, W u t * ∏ i, ∏ j, M (t i) (s j) := by
    unfold H
    rw [← seq_sum k (fun x => u x * ∏ i, M x (s i))]
    simp only [W,prod_mul_distrib]
  simp only [K,he,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  rw [prod_comm (s := univ) (t := univ) (f := fun i j => M (s i) (t j))]
  simp only [sym (s _) (t _),mul_left_comm]

def B (a b : ℕ) (u v : Weight) := K a b (wt u) (wt v) ^ ((↑(a*b):ℝ)⁻¹)
theorem B_nn (a b u v) : 0 ≤ B a b u v := Real.rpow_nonneg (K_nn (nw _) (nw _)) _
theorem B_sym (a b u v) : B a b u v = B b a v u := by rw [B,B,K_sym,mul_comm a b]
theorem B_pow (ha : 0 < a) (hb : 0 < b) (u v) :
    B a b u v ^ (a*b) = K a b (wt u) (wt v) :=
  Real.rpow_inv_natCast_pow (K_nn (nw _) (nw _)) (by positivity)

theorem dual {u : U} (hu : NN u) (v t : Weight) (b c : ℕ) :
    (∑ x, u x * K b c (wt (pin v x)) (wt t)) ^ (b+1) ≤
    K (b+1) c (wt v) (wt t) ^ b * K c (b+1) u (wt v) := by
  have he : (∑ x, u x * K b c (wt (pin v x)) (wt t)) =
      ∑ s : Seq c, W (wt v) s * (H (wt t) s ^ b * H u s ^ 1) := by
    simp only [K,H,W,pin_wt,prod_mul_distrib,pow_one,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro x _
    ring
  rw [he,K_sym c (b+1)]
  simpa only [pow_one,K] using blend _ _ _ (W_nn (nw v)) (H_nn (nw t)) (H_nn hu) b 1 (by omega)

theorem path {a b k : ℕ} (u v t : Weight) (hb : 0 < b) (hk : 0 < k) (hle : k ≤ a) :
    ∑ x, wt u x * (B b k (pin v x) t ^ b)^a ≤
      (B (b+1) k v t ^ b * B a (b+1) u v)^a := by
  let X (x) := B b k (pin v x) t ^ b
  let T := ∑ x, wt u x * X x ^ a
  let m := a-k
  have hm : m+k = a := Nat.sub_add_cancel hle
  have ha : 0 < a := hk.trans_le hle
  have hx (x) : 0 ≤ X x := pow_nonneg (B_nn _ _ _ _) _
  have hn : 0 ≤ T := sum_nonneg fun x _ => mul_nonneg (nw _ _) (pow_nonneg (hx x) _)
  let r (x) := wt u x * X x ^ m
  have hr : NN r := fun x => mul_nonneg (nw _ _) (pow_nonneg (hx x) _)
  have he (x) : K b k (wt (pin v x)) (wt t) = X x ^ k := by
    rw [← B_pow hb hk,pow_mul]
  have hd := dual hr v t b k
  have et (x) : r x * X x ^ k = wt u x * X x ^ a := by
    unfold r
    rw [mul_assoc, ← pow_add,hm]
  simp only [he, et, ← B_pow (Nat.succ_pos b) hk] at hd
  have hu : K k (b+1) r (wt v) ^ a ≤ T ^ ((b+1)*m) * K a (b+1) (wt u) (wt v) ^ k := by
    have hg := blend (W (k := b+1) (wt u)) (W X) (H (wt v))
      (W_nn (nw _)) (W_nn hx) (H_nn (nw _)) m k (by omega)
    have hw : (∑ s : Seq (b+1), W (wt u) s * W X s ^ a) = T^(b+1) := by
      simpa only [W,prod_mul_distrib,prod_pow,T] using seq_sum (b+1) (fun x => wt u x * X x ^ a)
    have hw' (s : Seq (b+1)) : W r s = W (wt u) s * W X s ^ m := by
      simp only [W,r,prod_mul_distrib,prod_pow]
    rw [hm,hw,← pow_mul] at hg
    simpa only [K,hw',mul_assoc] using hg
  rw [← B_pow ha (Nat.succ_pos b)] at hu
  let D := (B (b+1) k v t ^ b * B a (b+1) u v)^a
  have hp : 0 ≤ D := pow_nonneg (mul_nonneg (pow_nonneg (B_nn _ _ _ _) _) (B_nn _ _ _ _)) _
  rcases hn.eq_or_lt with h|h
  · exact h.ge.trans hp
  change T ≤ D
  apply le_of_pow_le_pow_left₀ (by positivity : (b+1)*k ≠ 0) hp
  apply le_of_mul_le_mul_left _ (pow_pos h ((b+1)*m))
  calc
    _ = (T^(b+1))^a := by rw [← pow_add, ← Nat.mul_add,hm,pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hn _) hd a
    _ = _ := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hu
      (pow_nonneg (pow_nonneg (pow_nonneg (B_nn _ _ _ _) _) _) _)
    _ = _ := by unfold D; simp only [Nat.succ_eq_add_one,mul_pow,← pow_mul]; ring

theorem leaf {a} (ha : 0 < a) (u v : Weight) :
    ∑ x, wt u x * (∑ i, wt (pin v x) i)^a = B a 1 u v ^ a := by
  have he := B_pow ha (by decide : 0 < 1) u v
  rw [mul_one] at he
  rw [he,K,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 1 => Color))]
  simp [Fintype.sum_prod_type,W,H,Fin.prod_univ_succ, pin_wt,sym (i := _)]

end Bi
end
end SchrijverEulerianOrientations
