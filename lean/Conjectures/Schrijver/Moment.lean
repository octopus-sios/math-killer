import Conjectures.Schrijver.Spin

/-! Small quadratic-ring certificates for signed spin identities.
No approximation: at a degree r vertex every (j,k) with j+k=r is checked. -/
namespace SchrijverEulerianOrientations
open Finset
abbrev QPair := ℤ × ℤ
namespace QPair

def bar (a : QPair) : QPair := (a.1,-a.2)
def mul (D : ℤ) (a b : QPair) : QPair :=
  (a.1*b.1 + D*a.2*b.2, a.1*b.2 + a.2*b.1)
def pow (D : ℤ) (a : QPair) : ℕ → QPair
  | 0 => (1,0)
  | n+1 => mul D (pow D a n) a

noncomputable def ev (z : ℂ) (a : QPair) := (a.1 : ℂ) + z*a.2
variable {D : ℤ} {z : ℂ}

theorem ev_mul (hz : z^2 = D) (a b : QPair) :
    ev z (mul D a b) = ev z a * ev z b := by
  simp [ev,mul]
  rw [← hz]
  ring

theorem ev_pow (hz : z^2 = D) (a : QPair) (n) :
    ev z (pow D a n) = ev z a ^ n := by
  induction n with
  | zero => simp [pow,ev]
  | succ n ih => rw [pow, ev_mul hz, ih, pow_succ]

end QPair

structure Grid (C : Type*) where
  D : ℤ
  den : ℕ
  hd : den ≠ 0
  scale : ℕ
  a : C → QPair
  mat : C → C → ℤ
  start : ℕ → C → ℕ
  edge : ∀ i j, 2 * ((a i).1 * (a j).1 - D * (a i).2 * (a j).2) =
    mat i j * den^2

namespace Grid
variable {C : Type*} [Fintype C] (T : Grid C)

def coeff (j k : ℕ) (i : C) : QPair :=
  QPair.mul T.D (QPair.pow T.D (T.a i) j) (QPair.pow T.D (QPair.bar (T.a i)) k)

abbrev Check (j k m : ℕ) :=
  (∑ i, (T.start (j+k) i : ℤ) * (T.coeff j k i).1) = (m:ℤ)*T.den^(j+k) ∧
  (∑ i, (T.start (j+k) i : ℤ) * (T.coeff j k i).2) = 0

noncomputable section
def A (z : ℂ) (i : C) := QPair.ev z (T.a i) / T.den
def B (z : ℂ) (i : C) := QPair.ev z (QPair.bar (T.a i)) / T.den

variable {T} {z : ℂ}

omit [Fintype C] in
theorem contract (hz : z^2 = T.D) (i j : C) :
    ((T.mat i j : ℝ) : ℂ) = T.A z i * T.B z j + T.B z i * T.A z j := by
  have hd : (T.den : ℂ) ≠ 0 := by exact_mod_cast T.hd
  have he : 2 * (((T.a i).1:ℂ) * (T.a j).1 - T.D * (T.a i).2 * (T.a j).2) =
      (T.mat i j:ℂ) * T.den^2 := by exact_mod_cast T.edge i j
  simp only [A, B, QPair.ev, QPair.bar, Int.cast_neg, Complex.ofReal_intCast]
  field_simp
  rw [← hz] at he
  linear_combination -he

theorem evaluate (hz : z^2 = T.D) {j k m} (h : T.Check j k m) :
    Graph.moment (T.A z) (T.B z) (fun i => T.start (j+k) i) j k = (m:ℂ) := by
  have hd : (T.den : ℂ) ≠ 0 := by exact_mod_cast T.hd
  have h1 : (∑ i, (T.start (j+k) i : ℂ) * (T.coeff j k i).1) = (m:ℂ)*T.den^(j+k) := by
    exact_mod_cast h.1
  have h2 : (∑ i, (T.start (j+k) i : ℂ) * (T.coeff j k i).2) = 0 := by exact_mod_cast h.2
  have he (i : C) : T.A z i ^ j * T.B z i ^ k =
      QPair.ev z (T.coeff j k i) / T.den^(j+k) := by
    rw [coeff, QPair.ev_mul hz, QPair.ev_pow hz, QPair.ev_pow hz,
      A, B, div_pow, div_pow, div_mul_div_comm, pow_add]
  simp only [Graph.moment, he, Complex.ofReal_natCast, QPair.ev, div_eq_mul_inv,
    ← mul_assoc, ← sum_mul]
  simp only [mul_add, sum_add_distrib, mul_left_comm _ z, ← mul_sum, h1, h2,
    mul_zero, add_zero, mul_inv_cancel_right₀ (pow_ne_zero _ hd)]

variable [Nonempty C] {V : Type*} [LinearOrder V] [Fintype V]
variable (G : Graph V) (s : Finset V)

def S (T : Grid C) (G : Graph V) (s : Finset V) :=
  G.spin s (fun _ _ i j => T.mat i j) (fun v i => T.start (G.deg s v) i)

theorem identity (hz : z^2 = T.D) (m : ℕ → ℕ → ℕ)
    (ht : ∀ v ∈ s, ∀ j k, j+k = G.deg s v → T.Check j k (m j k)) :
    T.S G s = ∑ o : G.Dir s, ∏ i ∈ s, (m (Graph.outs o i) (Graph.ins o i) : ℝ) := by
  apply Complex.ofReal_injective
  rw [S, Graph.spin_moments (fun _ => T.A z) (fun _ => T.B z)
    (fun _ _ => contract hz), Complex.ofReal_sum]
  apply sum_congr rfl
  intro o _
  rw [Complex.ofReal_prod]
  apply prod_congr rfl
  intro i hi
  rw [Complex.ofReal_natCast, ← Graph.split_degree o hi]
  exact evaluate hz (ht i hi _ _ (Graph.split_degree o hi))

theorem exact_count (hz : z^2 = T.D)
    (ht : ∀ v ∈ s, ∀ j k, j+k = G.deg s v →
      T.Check j k (if j=k then Fintype.card C * T.scale^j else 0)) :
    T.S G s = G.count s * ∏ v ∈ s, ((Fintype.card C:ℝ) * T.scale^(G.deg s v / 2)) := by
  classical
  rw [identity G s hz (fun j k => if j=k then Fintype.card C * T.scale^j else 0) ht]
  unfold Graph.count
  rw [← sum_boole, sum_mul]
  apply sum_congr rfl
  intro o _
  by_cases h : Graph.Balanced o
  · rw [if_pos h, one_mul]
    apply prod_congr rfl
    intro v hv
    have ha := Graph.split_degree o hv
    have hb := h v hv
    rw [if_pos hb, Nat.cast_mul, Nat.cast_pow, show G.deg s v / 2 = Graph.outs o v by omega]
  · rw [if_neg h, zero_mul]
    unfold Graph.Balanced at h
    push Not at h
    obtain ⟨v,hv,hne⟩ := h
    exact prod_eq_zero hv (by simp [hne])

end
end Grid
end SchrijverEulerianOrientations
