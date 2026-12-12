import Conjectures.Schrijver.Biclique

/-! Exact biclique comparisons on the four-spin grid. -/
namespace SchrijverEulerianOrientations.Bi
open Finset
set_option maxRecDepth 8192

def normN (i : ℕ) (g : ℕ → ℕ) :=
  match i with
  | 0 => g 0
  | n+1 => g (n+1)
theorem normN_eq (i g) : normN i g = g i := by cases i <;> rfl
def normW (u : Weight) (g : Weight → ℕ) :=
  normN u.a fun a => normN u.b fun b =>
  normN u.c fun c => normN u.d fun d => g ⟨a,b,c,d⟩

def compute (a : ℕ) (u : Weight) : ℕ → Weight → ℕ
  | 0,v => (v.a + v.b + v.c + v.d)^a
  | b+1,v => ∑ i : Color, u.get i * normW (pin v i) (compute a u b)

theorem K_rec (a b : ℕ) (u v : Weight) :
    K a (b+1) (wt u) (wt v) = ∑ i, wt u i * K a b (wt u) (wt (pin v i)) := by
  rw [K,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (b+1) => Color)),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [K,mul_sum]
  apply sum_congr rfl
  intro t _
  have hx : H (wt v) (Fin.cons i t) = H (wt (pin v i)) t := by
    apply sum_congr rfl
    intro x _
    simp [Fin.prod_univ_succ,pin_wt,sym x i,mul_assoc]
  simp [Fin.consEquiv,W,Fin.prod_univ_succ,hx,mul_assoc]

theorem K_compute (a b : ℕ) (u v : Weight) :
    K a b (wt u) (wt v) = compute a u b v := by
  induction b generalizing v with
  | zero =>
    simp [K,H,W,wt,compute,Color,Fin.sum_univ_succ,Weight.get,add_assoc]
  | succ b ih =>
    rw [K_rec,compute,Nat.cast_sum]
    simp only [ih,normW,normN_eq,Nat.cast_mul,wt]

abbrev OK (a b : ℕ) :=
    compute a (initial a) b (initial b) ^ ((a+1)*(b+1)) <
      (4^((a+1)*(b+1))*tour a^(b+1))^b * (4^((a+1)*(b+1))*tour b^(a+1))^a

set_option maxHeartbeats 0 in
theorem comparisons : ∀ i j : Fin 5, i ≤ j → OK (2*(i.val+1)) (2*(j.val+1)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

noncomputable section
def rate (d : ℕ) := (4*c d)^((d:ℝ)⁻¹)

theorem rate_pos {d} (h : EvenTo 10 d) : 0 < rate d :=
  Real.rpow_pos_of_pos (mul_pos (by norm_num) (c_pos h)) _
theorem rate_pow {d} (h : EvenTo 10 d) (hp : 0 < d) : rate d ^ d = 4*c d :=
  Real.rpow_inv_natCast_pow (mul_pos (by norm_num) (c_pos h)).le hp.ne'

theorem pair_aux {a b : ℕ} (ha : EvenTo 10 a) (hb : EvenTo 10 b)
    (pa : 0 < a) (pb : 0 < b) (hle : a ≤ b) :
    B a b (initial a) (initial b) < rate a * rate b := by
  have hh : OK a b := by
    have hh := comparisons ⟨a/2-1, by omega⟩ ⟨b/2-1,by omega⟩ (Fin.mk_le_mk.mpr (by omega))
    simpa only [show 2*(a/2-1+1) = a by omega,show 2*(b/2-1+1) = b by omega] using hh
  have hpos := mul_pos (rate_pos ha) (rate_pos hb)
  apply lt_of_pow_lt_pow_left₀ (a*b) hpos.le
  apply lt_of_pow_lt_pow_left₀ ((a+1)*(b+1)) (pow_nonneg hpos.le _)
  rw [B_pow pa pb,K_compute,mul_pow (rate a),pow_mul (rate a),rate_pow ha pa,
    Nat.mul_comm a b,pow_mul (rate b),rate_pow hb pb,mul_pow _ _ ((a+1)*(b+1))]
  have e (x : ℝ) (i j : ℕ) : (x^i)^j = (x^j)^i := by rw [← pow_mul,Nat.mul_comm,pow_mul]
  rw [e (4*c a) b,e (4*c b) a,mul_pow _ (c a),mul_pow _ (c b),pow_mul (c a),c_pow,
    Nat.mul_comm (a+1) (b+1),pow_mul (c b),c_pow,Nat.mul_comm (b+1) (a+1)]
  unfold OK at hh
  exact_mod_cast hh

theorem pair {a b : ℕ} (ha : EvenTo 10 a) (hb : EvenTo 10 b)
    (pa : 0 < a) (pb : 0 < b) :
    B a b (initial a) (initial b) < rate a * rate b := by
  rcases le_total a b with h|h
  · exact pair_aux ha hb pa pb h
  rw [B_sym,mul_comm]
  exact pair_aux hb ha pb pa h

end
end SchrijverEulerianOrientations.Bi
