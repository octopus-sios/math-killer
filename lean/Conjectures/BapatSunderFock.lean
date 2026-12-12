import Conjectures.BapatSunderCircles
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-!
# Bapat–Sunder: matrix identities and upper bound

We use the factorial inner product on polynomials to identify Gram
permanents and their minors. Normal ordering proves an indicator bound;
a dual nested-set argument turns it into the logarithmic upper bound.
Rayleigh maximization and diagonal normalization are included here to
allow the companion construction to give actual eigenvalue ratios.
-/

noncomputable section
namespace BapatSunder
open Finset MvPolynomial
open scoped ComplexConjugate
open Real (sqrt log)
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {D I : Type} [Fintype D]
abbrev Poly (D : Type) := MvPolynomial D ℂ

def fac (a : D →₀ ℕ) : ℝ := ∏ i, ((a i).factorial : ℝ)

theorem fac_pos (a : D →₀ ℕ) : 0 < fac a := by
  apply prod_pos
  intro i _
  positivity

def pair (f g : Poly D) : ℂ :=
  ∑ a ∈ f.support, conj (f.coeff a) * g.coeff a * (fac a : ℂ)

theorem pair_on (f g : Poly D) {s} (h : f.support ⊆ s) :
    pair f g = ∑ a ∈ s, conj (f.coeff a) * g.coeff a * (fac a : ℂ) := by
  apply sum_subset h
  intro a _ ha
  simp [notMem_support_iff.mp ha]

theorem pair_swap (f g : Poly D) : pair f g = conj (pair g f) := by
  classical
  rw [pair_on f g (subset_union_left (s₂ := g.support)),
    pair_on g f (subset_union_right (s₁ := f.support)), map_sum]
  apply sum_congr rfl
  intro a _
  simp [mul_comm]

theorem pair_add (f g h : Poly D) : pair (f+g) h = pair f h + pair g h := by
  classical
  rw [pair_on _ _ support_add, pair_on f h (subset_union_left (s₂ := g.support)),
    pair_on g h (subset_union_right (s₁ := f.support))]
  simp [add_mul, sum_add_distrib]

theorem pair_add' (f g h : Poly D) : pair f (g+h) = pair f g + pair f h := by
  simp [pair, mul_add, add_mul, sum_add_distrib]

theorem pair_C' (f g : Poly D) (c : ℂ) : pair f (C c * g) = c * pair f g := by
  simp only [pair, coeff_C_mul, mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem pair_C (f g : Poly D) (c : ℂ) : pair (C c * f) g = conj c * pair f g := by
  rw [pair_swap, pair_C', map_mul, ← pair_swap]

theorem pair_sum' (s : Finset I) (f : Poly D) (g : I → Poly D) :
    pair f (∑ i ∈ s, g i) = ∑ i ∈ s, pair f (g i) := by
  simp only [pair, coeff_sum, mul_sum, sum_mul]
  rw [sum_comm]

theorem pair_sum (s : Finset I) (f : I → Poly D) (g : Poly D) :
    pair (∑ i ∈ s, f i) g = ∑ i ∈ s, pair (f i) g := by
  rw [pair_swap, pair_sum', map_sum]
  exact sum_congr rfl fun i _ => (pair_swap _ _).symm

@[simp] theorem pair_zero (g : Poly D) : pair 0 g = 0 := by simp [pair]
@[simp] theorem pair_zero' (g : Poly D) : pair g 0 = 0 := by simp [pair]

theorem pair_mono (a : D →₀ ℕ) (c : ℂ) (g : Poly D) :
    pair (monomial a c) g = conj c * g.coeff a * (fac a : ℂ) := by
  apply sum_monomial_eq (b := fun a c => conj c * g.coeff a * (fac a : ℂ))
  simp

def sq (f : Poly D) := (pair f f).re

theorem sq_on (f : Poly D) {s} (h : f.support ⊆ s) :
    sq f = ∑ a ∈ s, ‖f.coeff a‖^2 * fac a := by
  rw [sq, pair_on _ _ h, Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]

theorem sq_nn (f : Poly D) : 0 ≤ sq f := by
  rw [sq_on _ (Subset.rfl)]
  exact sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (fac_pos a).le

theorem sq_pos {f : Poly D} (h : f ≠ 0) : 0 < sq f := by
  rw [sq_on _ (Subset.rfl)]
  apply sum_pos
  · intro a ha
    exact mul_pos (pow_pos (norm_pos_iff.mpr (mem_support_iff.mp ha)) _) (fac_pos a)
  · by_contra! h'
    exact h (by ext a; simp [← notMem_support_iff, h'])

theorem sq_C (c : ℂ) (f : Poly D) : sq (C c * f) = ‖c‖^2 * sq f := by
  rw [sq, pair_C, pair_C', ← mul_assoc, mul_comm (conj _), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, sq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem pair_X (i : D) (f g : Poly D) : pair (X i * f) g = pair f (pderiv i g) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, pair_add, pair_add, hp, hq]
  | monomial a c =>
    have hf : fac (a + Finsupp.single i 1) = ((a i:ℝ)+1) * fac a := by
      unfold fac
      rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => ((a j).factorial:ℝ))
        (mem_univ i)]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
      congr 2
      apply prod_congr rfl
      intro j hj
      simp [(mem_erase.mp hj).1]
    rw [mul_comm, X, monomial_mul_monomial, pair_mono, pair_mono, coeff_pderiv, hf]
    push_cast
    ring

def form (v : D → ℂ) : Poly D := ∑ i, C (v i) * X i

theorem diff_form (v : D → ℂ) (i : D) : pderiv i (form v) = C (v i) := by
  classical
  simp [form, map_sum, pderiv_C_mul, Pi.single_apply]

omit [Fintype D] in
theorem diff_prod [DecidableEq I] (s : Finset I) (f : I → Poly D) (i : D) :
    pderiv i (∏ j ∈ s, f j) = ∑ j ∈ s, pderiv i (f j) * ∏ k ∈ s.erase j, f k := by
  induction s using Finset.induction_on with
  | empty => simp [pderiv_one]
  | @insert a s ha ih =>
    rw [prod_insert ha, pderiv_mul, ih, sum_insert ha, erase_insert ha, mul_sum]
    congr 1
    apply sum_congr rfl
    intro b hb
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hb ha).symm, prod_insert (by simp [ha])]
    ring

def gram (u v : D → ℂ) := ∑ i, conj (u i) * v i

theorem pair_step [DecidableEq I] (u : D → ℂ) (v : I → D → ℂ) (f : Poly D)
    (s : Finset I) :
    pair (form u * f) (∏ j ∈ s, form (v j)) =
      ∑ j ∈ s, gram u (v j) * pair f (∏ k ∈ s.erase j, form (v k)) := by
  rw [show form u = ∑ i, C (u i) * X i from rfl]
  simp only [sum_mul, mul_assoc, pair_sum, pair_C, pair_X, diff_prod, diff_form,
    pair_sum', pair_C', mul_sum, gram]
  rw [sum_comm]

def perm {n : ℕ} (a : Fin n → Fin n → ℂ) :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, a i (σ i)

def skip {n : ℕ} (i : Fin (n+1)) (j : Fin n) := Equiv.swap 0 i j.succ

omit [Fintype D] in
theorem prod_skip {n : ℕ} (i : Fin (n+1)) (f : Fin (n+1) → Poly D) :
    ∏ j ∈ univ.erase i, f j = ∏ j, f (skip i j) := by
  let e := Equiv.swap 0 i
  have he : e 0 = i := Equiv.swap_apply_left ..
  symm
  apply prod_bij (fun j _ => skip i j)
  · intro j _
    rw [mem_erase, ← he]
    exact ⟨e.injective.ne (Fin.succ_ne_zero _), mem_univ _⟩
  · intro j _ k _ h
    exact Fin.succ_injective _ (e.injective h)
  · intro b hb
    obtain ⟨c,rfl⟩ := e.surjective b
    have hc : c ≠ 0 := fun h => (mem_erase.mp hb).1 (by rw [h,he])
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hc
    exact ⟨j,mem_univ _,rfl⟩
  · intros; rfl

theorem wick {n : ℕ} (u v : Fin n → D → ℂ) :
    pair (∏ i, form (u i)) (∏ j, form (v j)) = perm fun i j => gram (u i) (v j) := by
  induction n with
  | zero =>
    have hp : pair (1 : Poly D) 1 = 1 := by
      rw [show (1 : Poly D) = monomial 0 1 from rfl, pair_mono]
      simp [fac]
    simp [perm, hp]
  | succ n ih =>
    rw [Fin.prod_univ_succ, pair_step, perm, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    rw [prod_skip, ih (fun i => u i.succ) (fun k => v (skip j k))]
    simp only [perm, mul_sum, Fin.prod_univ_succ (n := n),
      Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.decomposeFin_symm_apply_zero, skip]

/-- Row and column deletion, enumerating the complement by a transposition
followed (in function order) after the successor inclusion. -/
def bs {n : ℕ} (a : Fin (n+1) → Fin (n+1) → ℂ) (i j : Fin (n+1)) :=
  a i j * perm (fun k l => a (skip i k) (skip j l))

def quad [Fintype I] (a : I → I → ℂ) (x : I → ℂ) :=
  (∑ i, ∑ j, conj (x i) * x j * a i j).re

def len [Fintype I] (x : I → ℂ) : ℝ := ∑ i, ‖x i‖^2

def total [Fintype I] (v : I → D → ℂ) := ∏ i, form (v i)

def marked [Fintype I] [DecidableEq I] (v : I → D → ℂ) (x : I → ℂ) (p : D) : Poly D :=
  ∑ i, C (x i * v i p) * ∏ j ∈ univ.erase i, form (v j)

def mat (v : I → D → ℂ) (i j : I) := gram (v i) (v j)

def score [Fintype I] [DecidableEq I] (v : I → D → ℂ) (x : I → ℂ) :=
  ∑ p, sq (marked v x p)

theorem gram_perm {n : ℕ} (v : Fin n → D → ℂ) :
    (perm (mat v)).re = sq (total v) := by
  rw [sq, total, wick]; rfl

theorem gram_quad {n : ℕ} (v : Fin (n+1) → D → ℂ) (x : Fin (n+1) → ℂ) :
    quad (bs (mat v)) x = score v x := by
  unfold quad score sq
  rw [← Complex.re_sum]
  congr 1
  simp only [marked, pair_sum, pair_C]
  simp only [pair_sum', pair_C', mul_sum]
  rw [sum_comm (f := fun p i => ∑ j, conj (x i * v i p) *
    (x j * v j p * pair (∏ k ∈ univ.erase i, form (v k))
      (∏ k ∈ univ.erase j, form (v k))))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := (univ : Finset D))]
  apply sum_congr rfl
  intro j _
  rw [prod_skip, prod_skip, wick (fun k => v (skip i k)) (fun k => v (skip j k))]
  simp only [bs, mat, gram, sum_mul, mul_sum, map_mul]
  apply sum_congr rfl
  intros
  ring

theorem gram_self (v : D → ℂ) : gram v v = (len v : ℂ) := by
  unfold gram len
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem total_pos [Fintype I] {v : I → D → ℂ} (h : ∀ i, 0 < len (v i)) :
    0 < sq (total v) := by
  apply sq_pos
  apply prod_ne_zero_iff.mpr
  intro i _ hi
  have hh : ∀ p, v i p = 0 := by
    intro p
    have := diff_form (v i) p
    rw [hi, map_zero] at this
    simpa using congrArg constantCoeff this.symm
  have := h i
  simp [len,hh] at this

theorem mul_form (c : ℂ) (v : D → ℂ) :
    form (fun p => c * v p) = C c * form v := by
  simp only [form, map_mul, mul_sum, mul_assoc]

theorem marked_scale [Fintype I] [DecidableEq I] (v : I → D → ℂ) (x a : I → ℂ) (p : D) :
    marked (fun i j => a i * v i j) x p =
      C (∏ i, a i) * marked v x p := by
  simp only [marked, mul_form, prod_mul_distrib, ← map_prod, mul_sum]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [← mul_prod_erase univ a (mem_univ i)]
  simp only [map_mul]
  ring

theorem total_scale [Fintype I] (v : I → D → ℂ) (a : I → ℂ) :
    total (fun i j => a i * v i j) = C (∏ i, a i) * total v := by
  simp only [total, mul_form, prod_mul_distrib, map_prod]

theorem marked_alt [Fintype I] [DecidableEq I] (v : I → D → ℂ) (x : I → ℂ) (p : D) :
    marked v x p = ∑ i, C (x i * v i p) *
      ∏ j, (if j = i then 1 else form (v j)) := by
  apply sum_congr rfl
  intro i _
  rw [← mul_prod_erase univ (fun j => if j = i then 1 else form (v j)) (mem_univ i)]
  simp only [ite_true, one_mul]
  congr 1
  exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm

theorem marked_equiv {J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : J ≃ I) (v : I → D → ℂ) (x : I → ℂ) (p : D) :
    marked (v ∘ e) (x ∘ e) p = marked v x p := by
  rw [marked_alt, marked_alt]
  apply Fintype.sum_equiv e
  intro j
  simp only [Function.comp_apply]
  congr 1
  apply Fintype.prod_equiv e
  intro k
  simp

end BapatSunder
end

noncomputable section
namespace BapatSunder
open Finset MvPolynomial
open scoped ComplexConjugate
open Real (sqrt log)
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {D : Type} [Fintype D]

theorem adj_exists (f g : Poly D) : ∃ h, ∀ p : Poly D, pair (f*p) g = pair p h := by
  induction f using MvPolynomial.induction_on generalizing g with
  | C c => exact ⟨C (conj c) * g, fun p => by rw [pair_C, pair_C']⟩
  | add f₁ f₂ h₁ h₂ =>
    obtain ⟨a,ha⟩ := h₁ g
    obtain ⟨b,hb⟩ := h₂ g
    exact ⟨a+b, fun p => by rw [add_mul, pair_add, pair_add', ha, hb]⟩
  | mul_X f i ih =>
    obtain ⟨a,ha⟩ := ih (pderiv i g)
    exact ⟨a, fun p => by rw [mul_comm f, mul_assoc, pair_X, ha]⟩

def adj (f g : Poly D) := (adj_exists f g).choose

theorem pair_adj (f g p : Poly D) : pair p (adj f g) = pair (f*p) g :=
  ((adj_exists f g).choose_spec p).symm

theorem by_pair {f g : Poly D} (h : ∀ p, pair p f = pair p g) : f = g := by
  ext a
  have hh := h (monomial a 1)
  simp only [pair_mono, map_one, one_mul] at hh
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (fac_pos a).ne') hh

theorem adj_add (f g h : Poly D) : adj (f+g) h = adj f h + adj g h := by
  apply by_pair
  intro p
  rw [pair_add', pair_adj, pair_adj, pair_adj, add_mul, pair_add]

theorem adj_sum (f g h : Poly D) : adj f (g+h) = adj f g + adj f h := by
  apply by_pair
  intro p
  rw [pair_add', pair_adj, pair_adj, pair_adj, pair_add']

theorem adj_C (c : ℂ) (h : Poly D) : adj (C c) h = C (conj c) * h := by
  apply by_pair
  intro p
  rw [pair_adj, pair_C, pair_C']

theorem adj_X (i : D) (f h : Poly D) : adj (X i*f) h = adj f (pderiv i h) := by
  apply by_pair
  intro p
  rw [pair_adj, pair_adj, mul_assoc, pair_X]

/-- Orders in the finite normal-order expansion of adj f (g*h). -/
def layer (f g h : Poly D) : ℕ → Poly D
  | 0 => g * adj f h
  | k+1 => C ((k+1 : ℂ)⁻¹) * ∑ i, layer (pderiv i f) (pderiv i g) h k

theorem layer_add (k : ℕ) (f a g h : Poly D) :
    layer (f+a) g h k = layer f g h k + layer a g h k := by
  induction k generalizing f a g with
  | zero => simp [layer, adj_add, mul_add]
  | succ k ih => simp only [layer, map_add, ih, sum_add_distrib, mul_add]

theorem layer_zero (k : ℕ) (g h : Poly D) : layer 0 g h k = 0 := by
  have := layer_add k 0 0 g h
  simpa using this.symm

theorem layer_const (k : ℕ) (c : ℂ) (g h : Poly D) :
    layer (C c) g h (k+1) = 0 := by
  simp [layer, pderiv_C, layer_zero]

theorem l_next (f g h : Poly D) (k : ℕ) :
    layer f g h (k+1) = C ((k+1 : ℂ)⁻¹) * ∑ i, layer (pderiv i f) (pderiv i g) h k :=
  by rw [layer]

theorem layer_X (i : D) (k : ℕ) (f g h : Poly D) :
    layer (X i*f) g h (k+1) =
      layer f g (pderiv i h) (k+1) + layer f (pderiv i g) h k := by
  classical
  have split (f g : Poly D) (t : ℕ) (j : D) :
      layer (pderiv j (X i*f)) (pderiv j g) h t =
      (if j = i then layer f (pderiv j g) h t else 0) +
        layer (X i * pderiv j f) (pderiv j g) h t := by
    rw [pderiv_mul, layer_add]
    by_cases hj : j = i
    · subst j; simp
    · simp [hj, pderiv_X_of_ne (Ne.symm hj), layer_zero]
  induction k generalizing f g with
  | zero =>
    rw [l_next, l_next]
    simp only [split, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    simp [layer, adj_X, add_comm]
  | succ k ih =>
    rw [l_next, l_next]
    simp only [split, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ih, pderiv_comm i]
    have aux (a b : Poly D) :
        C (((k:ℂ)+1+1)⁻¹) * (C (((k:ℂ)+1)⁻¹) * a + (b+a)) =
        C (((k:ℂ)+1+1)⁻¹) * b + C (((k:ℂ)+1)⁻¹) * a := by
      have hh : C (((k:ℂ)+1+1)⁻¹) * (C (((k:ℂ)+1)⁻¹) + 1) =
          (C (((k:ℂ)+1)⁻¹) : Poly D) := by
        rw [← map_one (C : ℂ →+* Poly D), ← map_add, ← map_mul]
        congr 1
        have h1 : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have h2 : (k:ℂ)+1+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k+1)
        field_simp
        ring
      linear_combination a * hh
    simp only [l_next f (pderiv i g) h k, Nat.cast_succ]
    exact aux _ _

inductive Depth {D : Type} : ℕ → Poly D → Prop
  | const (d : ℕ) (c : ℂ) : Depth d (C c)
  | add {d f g} (a : Depth d f) (b : Depth d g) : Depth d (f+g)
  | step {d f} (i : D) (a : Depth d f) : Depth (d+1) (X i*f)

namespace Depth
variable {d : ℕ} {f : Poly D}

theorem vanish (hf : Depth d f) (g h : Poly D) (k : ℕ) (hk : d < k) :
    layer f g h k = 0 := by
  induction hf generalizing k g h with
  | const d c => cases k with
    | zero => omega
    | succ k => exact layer_const ..
  | add a b ih jh => rw [layer_add, ih g h k hk, jh g h k hk, add_zero]
  | step i a ih =>
    cases k with
    | zero => omega
    | succ k => rw [layer_X, ih _ _ _ (by omega), ih _ _ _ (by omega), add_zero]

theorem normal (hf : Depth d f) (g h : Poly D) :
    adj f (g*h) = ∑ k ∈ range (d+1), layer f g h k := by
  induction hf generalizing g h with
  | const d c =>
    rw [sum_range_succ', adj_C, layer, adj_C]
    simp only [layer_const, sum_const_zero, zero_add]
    ring
  | add a b ih jh =>
    simp only [adj_add, ih, jh, layer_add, sum_add_distrib]
  | @step d f i a ih =>
    rw [sum_range_succ', adj_X, pderiv_mul, adj_sum, ih _ h, ih g (pderiv i h)]
    simp only [layer_X, sum_add_distrib]
    have hz : layer (X i*f) g h 0 = layer f g (pderiv i h) 0 := by
      simp only [layer, adj_X]
    rw [hz]
    have aux := sum_range_succ' (fun k => layer f g (pderiv i h) k) (d+1)
    rw [sum_range_succ, a.vanish _ _ _ (by omega), add_zero] at aux
    rw [aux]
    abel

omit [Fintype D] in
theorem deriv (hf : Depth d f) (i : D) : Depth (d-1) (pderiv i f) := by
  classical
  induction hf with
  | const d c =>
    rw [pderiv_C]
    simpa using (Depth.const (D := D) (d-1) 0)
  | add a b ih jh => rw [map_add]; exact .add ih jh
  | @step d f j a ih =>
    rw [pderiv_mul, Nat.add_sub_cancel]
    apply Depth.add
    · by_cases h : j = i
      · subst j; simpa using a
      · rw [pderiv_X_of_ne h, zero_mul]
        simpa using (Depth.const (D := D) d 0)
    · cases d with
      | zero =>
        have hz {m : ℕ} {u : Poly D} (hu : Depth m u) (hm : m = 0) : pderiv i u = 0 := by
          induction hu with
          | const => exact pderiv_C
          | add a b ja jb => rw [map_add, ja hm, jb hm, add_zero]
          | step => omega
        rw [hz a rfl, mul_zero]
        simpa using (Depth.const (D := D) 0 0)
      | succ d => exact .step j ih

theorem prod_forms {I : Type} (s : Finset I) (v : I → D → ℂ) :
    Depth s.card (∏ i ∈ s, form (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Depth.const (D := D) 0 1)
  | @insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]
    have smul {d : ℕ} {f : Poly D} (hf : Depth d f) (c : ℂ) : Depth d (C c * f) := by
      induction hf with
      | const d b => rw [← map_mul]; exact .const _ _
      | add a b ja jb => rw [mul_add]; exact .add ja jb
      | step i a ja => rw [mul_left_comm]; exact .step i ja
    rw [form, sum_mul]
    generalize (univ : Finset D) = t
    induction t using Finset.induction_on with
    | empty => simpa using (Depth.const (D := D) (s.card+1) 0)
    | @insert p t hp jt =>
      rw [sum_insert hp, mul_assoc]
      exact .add (smul (.step p ih) _) jt

end Depth

def piece (f h : Poly D) (k : ℕ) := (pair h (layer f f h k)).re

theorem piece_succ (f h : Poly D) (k : ℕ) :
    ((k:ℝ)+1) * piece f h (k+1) = ∑ i, piece (pderiv i f) h k := by
  unfold piece
  rw [layer, pair_C', pair_sum', ← Complex.re_sum,
    ← Complex.ofReal_one, ← Complex.ofReal_natCast k, ← Complex.ofReal_add, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem piece_nn (f h : Poly D) (k : ℕ) : 0 ≤ piece f h k := by
  induction k generalizing f with
  | zero =>
    rw [piece, layer, pair_swap, ← pair_adj, Complex.conj_re]
    exact sq_nn _
  | succ k ih =>
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < k+1 by positivity)
    rw [piece_succ]
    exact sum_nonneg fun _ _ => ih _

theorem piece_sum {d : ℕ} {f : Poly D} (hf : Depth d f) (h : Poly D) :
    sq (f*h) = ∑ k ∈ range (d+1), piece f h k := by
  rw [sq, ← pair_adj, hf.normal, pair_sum', Complex.re_sum]
  rfl

/-- Indicator bound in polynomial form, by a positive normal-order expansion. -/
theorem derivative_bound {d : ℕ} {f : Poly D} (hf : Depth d f) (h : Poly D) :
    ∑ i, sq (pderiv i f*h) ≤ d * sq (f*h) := by
  cases d with
  | zero =>
    have hv := hf.vanish f h 1 (by decide)
    have hz : piece f h 1 = 0 := by simp [piece,hv]
    have hsum : ∑ i, piece (pderiv i f) h 0 = 0 := by rw [← piece_succ, hz, mul_zero]
    simpa only [piece_sum (hf.deriv _) h, Nat.zero_sub, zero_add, sum_range_one,
      Nat.cast_zero, zero_mul] using hsum.le
  | succ d =>
    simp_rw [piece_sum (hf.deriv _) h, Nat.add_sub_cancel]
    rw [sum_comm, piece_sum hf, sum_range_succ' (piece f h), mul_add]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (piece_nn ..))
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    rw [← piece_succ]
    apply mul_le_mul_of_nonneg_right _ (piece_nn ..)
    exact_mod_cast (show k+1 ≤ d+1 from mem_range.mp hk)

end BapatSunder
end

noncomputable section
namespace BapatSunder
open Finset MvPolynomial
open scoped ComplexConjugate
open Real (sqrt log)
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {D I : Type} [Fintype D]

/-- Squared cost of the nested-indicator decomposition. -/
def cost (n : ℕ) := ∑ k ∈ range n, (sqrt ((k:ℝ)+1) - sqrt k)^2

theorem cost_mono : Monotone cost := by
  intro m n h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => sq_nonneg _

theorem cost_log (n : ℕ) (hn : 0 < n) :
    cost n ≤ 5/4 + log n / 4 := by
  have hh (m : ℕ) (hm : 1 ≤ m) :
      cost m ≤ 5/4 + log m / 4 - 1/(4*m) := by
    induction m, hm using Nat.le_induction with
    | base => norm_num [cost]
    | succ k hk ih =>
      have kp : (0:ℝ) < k := by exact_mod_cast hk
      have hl := Real.log_le_sub_one_of_pos
        (show 0 < (k:ℝ)/(k+1) by positivity)
      rw [Real.log_div kp.ne' (by positivity)] at hl
      have he : (k:ℝ)/(k+1) - 1 = -1/(k+1) := by field_simp; ring
      rw [he] at hl
      have hs : (sqrt ((k:ℝ)+1) - sqrt k)^2 ≤ 1/(4*k) := by
        have h1 : sqrt (k:ℝ) ≤ sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
        have h2 : (sqrt ((k:ℝ)+1) - sqrt k)*(sqrt ((k:ℝ)+1) + sqrt k) = 1 := by
          nlinarith [Real.sq_sqrt kp.le, Real.sq_sqrt (show (0:ℝ) ≤ k+1 by positivity)]
        rw [le_div_iff₀ (by positivity)]
        calc
          _ ≤ (sqrt ((k:ℝ)+1) - sqrt k)^2 * (sqrt ((k:ℝ)+1) + sqrt k)^2 := by
            gcongr
            nlinarith [Real.sq_sqrt kp.le, mul_nonneg (Real.sqrt_nonneg (k:ℝ))
              (sub_nonneg.mpr h1), sq_nonneg (sqrt ((k:ℝ)+1) - sqrt k)]
          _ = 1 := by rw [← mul_pow, h2, one_pow]
      rw [cost, sum_range_succ, Nat.cast_succ, ← show cost k = ∑ i ∈ range k, (sqrt ((i:ℝ)+1) - sqrt i)^2 from rfl]
      have ht : 1/(4*((k:ℝ)+1)) = (1/(k+1))/4 := by field_simp
      rw [ht]
      rw [neg_div] at hl
      linarith
  exact (hh n hn).trans (sub_le_self _ (by positivity))

/-- The layer estimate, in dual form. Shifting down by the minimum
removes one point and telescopes the shifted costs. -/
theorem layers (s : Finset I) (y : I → ℝ) (c t : ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i)
    (hb : ∀ a ⊆ s, ∑ i ∈ a, y i ≤ c * sqrt a.card - t * a.card) :
    ∑ i ∈ s, y i ^ 2 ≤
      c^2 * cost s.card - 2*c*t*sqrt s.card + t^2*s.card := by
  classical
  induction s using Finset.strongInductionOn generalizing y t
  · rename_i s ih
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp [cost]
    obtain ⟨i,hi,hmin⟩ := exists_min_image s y hs
    let m := y i
    have hm : 0 ≤ m := hy i hi
    have j := ih (s.erase i) (erase_ssubset hi) (fun k => y k - m) (t+m)
      (fun k hk => sub_nonneg.mpr (hmin k (mem_of_mem_erase hk))) (by
        intro a ha
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
        linarith [hb a (ha.trans (erase_subset _ _))])
    have he : ∑ k ∈ s.erase i, (y k - m)^2 = ∑ k ∈ s, (y k - m)^2 := by
      conv_rhs => rw [← add_sum_erase _ _ hi]
      simp [m]
    have hc : s.card = (s.erase i).card + 1 := (card_erase_add_one hi).symm
    rw [he] at j
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← sum_mul, ← mul_sum] at j
    have h := mul_le_mul_of_nonneg_left (hb s (Subset.rfl)) hm
    rw [hc, Nat.cast_add, Nat.cast_one] at h j ⊢
    rw [cost, sum_range_succ]
    unfold cost at j
    nlinarith only [j, h, sq_nonneg (c * (sqrt (((s.erase i).card:ℝ)+1) -
      sqrt (s.erase i).card) - (t+m))]

theorem dual [Fintype I] (y : I → ℝ) (c : ℝ)
    (hb : ∀ a : Finset I, |∑ i ∈ a, y i| ≤ c * sqrt a.card) :
    ∑ i, y i ^ 2 ≤ 2*c^2 * cost (Fintype.card I) := by
  classical
  let s := univ.filter (fun i => 0 ≤ y i)
  have aux (a : Finset I) (z : I → ℝ) (hz : ∀ i ∈ a, 0 ≤ z i)
      (h : ∀ b : Finset I, ∑ i ∈ b, z i ≤ c * sqrt b.card) :
      ∑ i ∈ a, z i ^ 2 ≤ c^2 * cost (Fintype.card I) := by
    have := layers a z c 0 hz (fun b _ => by simpa using h b)
    simpa using this.trans (by
      simp only [mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      exact mul_le_mul_of_nonneg_left (cost_mono (card_le_univ _)) (sq_nonneg _))
  have p := aux s y (fun i hi => (mem_filter.mp hi).2)
    (fun b => (abs_le.mp (hb b)).2)
  have q := aux sᶜ (fun i => -y i) (by
    intro i hi
    simp [s] at hi
    exact neg_nonneg.mpr hi.le) (fun b => by
      rw [sum_neg_distrib]
      linarith [(abs_le.mp (hb b)).1])
  simp only [neg_sq] at q
  rw [← sum_add_sum_compl s]
  linarith

theorem poly_CS (u v : D → Poly D) (hu : 0 < ∑ i, sq (u i)) :
    ‖∑ i, pair (u i) (v i)‖^2 ≤ (∑ i, sq (u i)) * ∑ i, sq (v i) := by
  let z := ∑ i, pair (u i) (v i)
  let a := ∑ i, sq (u i)
  have he (f g : Poly D) :
      sq (C z * f + C (-(a:ℂ)) * g) =
      ‖z‖^2 * sq f - 2*a*(conj z * pair f g).re + a^2 * sq g := by
    have hc : ‖(-(a:ℂ))‖^2 = a^2 := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hfg := sq_C z f
    have hgg := sq_C (-(a:ℂ)) g
    rw [hc] at hgg
    unfold sq at *
    rw [pair_add, pair_add', pair_add', Complex.add_re, Complex.add_re, Complex.add_re,
      hfg,hgg,pair_swap (C _ * g),Complex.conj_re,pair_C,pair_C',mul_left_comm]
    simp only [neg_mul, Complex.neg_im, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, mul_zero, add_zero]
    ring
  have hh := sum_nonneg (s := (univ : Finset D)) (fun i _ =>
    sq_nn (C z * u i + C (-(a:ℂ)) * v i))
  simp_rw [he] at hh
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← Complex.re_sum, ← mul_sum, ← show z = ∑ i, pair (u i) (v i) from rfl, mul_comm (conj z),
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hh
  change 0 ≤ ‖z‖^2 * a - 2*a*‖z‖^2 + a^2 * ∑ i, sq (v i) at hh
  change ‖z‖^2 ≤ a * ∑ i, sq (v i)
  apply le_of_mul_le_mul_left _ (show 0 < a from hu)
  linarith

variable [Fintype I] [DecidableEq I]

def col (v : I → D → ℂ) (i : I) (p : D) : Poly D :=
  C (v i p) * ∏ j ∈ univ.erase i, form (v j)

theorem indicator (v : I → D → ℂ) (s : Finset I) :
    ∑ p, sq (∑ i ∈ s, col v i p) ≤ s.card * sq (total v) := by
  let g := ∏ j ∈ sᶜ, form (v j)
  have ht : total v = (∏ j ∈ s, form (v j)) * g :=
    (prod_mul_prod_compl s (fun j => form (v j))).symm
  rw [ht]
  convert derivative_bound (Depth.prod_forms s v) g using 1
  apply sum_congr rfl
  intro p _
  rw [diff_prod, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [col, diff_form, mul_assoc]
  congr 1
  have hd : Disjoint (s.erase i) sᶜ :=
    disjoint_compl_right.mono_left (erase_subset _ _)
  have he : s.erase i ∪ sᶜ = univ.erase i := by
    ext j
    by_cases h : j = i
    · simp [h,hi]
    · simp [h,em]
  unfold g
  rw [← prod_union hd, he]

def probe (v : I → D → ℂ) (x : I → ℂ) (i : I) :=
  ∑ p, pair (marked v x p) (col v i p)

theorem probe_bound (v : I → D → ℂ) (x : I → ℂ) (hp : 0 < score v x) (s : Finset I) :
    ‖∑ i ∈ s, probe v x i‖ ≤ sqrt (score v x * sq (total v)) * sqrt s.card := by
  rw [← Real.sqrt_mul (mul_nonneg hp.le (sq_nn _))]
  apply Real.le_sqrt_of_sq_le
  unfold probe
  rw [sum_comm]
  simp_rw [← pair_sum']
  apply (poly_CS _ _ hp).trans
  calc
    _ ≤ score v x * (s.card * sq (total v)) :=
      mul_le_mul_of_nonneg_left (indicator v s) hp.le
    _ = _ := by ring

theorem score_eq (v : I → D → ℂ) (x : I → ℂ) :
    score v x = ∑ i, (x i * probe v x i).re := by
  unfold score sq
  rw [← Complex.re_sum, ← Complex.re_sum]
  congr 1
  simp only [probe, mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_congr rfl
  intro p _
  rw [show marked v x p = ∑ i, C (x i) * col v i p by
    simp [marked,col,map_mul,mul_assoc]]
  rw [pair_sum']
  simp_rw [pair_C']

theorem upper (v : I → D → ℂ) (x : I → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hn : 0 < Fintype.card I) (hf' : 0 < sq (total v))
    (hx : r = 1 ∨ ∀ i, (x i).im = 0) :
    score v x ≤ (2+2*r) * cost (Fintype.card I) * len x * sq (total v) := by
  have hl : 0 ≤ len x := sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ cost (Fintype.card I) := sum_nonneg fun _ _ => sq_nonneg _
  have hf := sq_nn (total v)
  rcases le_or_gt (score v x) 0 with h|h
  · exact h.trans (by positivity)
  let c := sqrt (score v x * sq (total v))
  let y := probe v x
  have hy : ∑ i, (y i).re^2 ≤ 2*c^2 * cost (Fintype.card I) := by
    apply dual
    intro s
    rw [← Complex.re_sum]
    exact (Complex.abs_re_le_norm _).trans (probe_bound v x h s)
  have hz : ∑ i, (y i).im^2 ≤ 2*c^2 * cost (Fintype.card I) := by
    apply dual
    intro s
    rw [← Complex.im_sum]
    exact (Complex.abs_im_le_norm _).trans (probe_bound v x h s)
  let a := (2+2*r) * cost (Fintype.card I) * sq (total v)
  have ha : 0 ≤ a := by unfold a; positivity
  have hs : ∑ i, ((y i).re^2 + r*(y i).im^2) ≤ a * score v x := by
    rw [sum_add_distrib, ← mul_sum]
    apply (add_le_add hy (mul_le_mul_of_nonneg_left hz hr)).trans
    unfold a c
    rw [Real.sq_sqrt (mul_nonneg h.le hf)]
    exact le_of_eq (by ring)
  have hk (i : I) :
      2*a*(x i * y i).re ≤ a^2 * ‖x i‖^2 + ((y i).re^2 + r*(y i).im^2) := by
    rw [Complex.mul_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rcases hx with rfl|hx
    · nlinarith only [sq_nonneg (a*(x i).re - (y i).re),sq_nonneg (a*(x i).im + (y i).im)]
    · rw [hx i]
      nlinarith only [sq_nonneg (a*(x i).re - (y i).re),mul_nonneg hr (sq_nonneg (y i).im)]
  have sumh := sum_le_sum (s := univ) (fun i _ => hk i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← score_eq] at sumh
  have hpos : 0 < a := by
    have cp : 0 < cost (Fintype.card I) :=
      lt_of_lt_of_le (show 0 < cost 1 by norm_num [cost]) (cost_mono hn)
    unfold a
    positivity
  rw [show (2+2*r) * cost (Fintype.card I) * len x * sq (total v) = a * len x by
    unfold a; ring]
  apply le_of_mul_le_mul_left _ hpos
  unfold len
  nlinarith only [sumh,hs]

end BapatSunder
end

noncomputable section
namespace BapatSunder
open Finset MvPolynomial
open scoped ComplexConjugate
open Real (sqrt log)
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-- Admissible correlation matrices, represented as Grams in arbitrary
finite dimension. For r=1 both their entries and the Rayleigh tests
are real; r=0 allows complex data. -/
def ratios (r : ℝ) (n : ℕ) : Set ℝ :=
  {b | ∃ (d : ℕ) (v : Fin (n+1) → Fin d → ℂ) (x : Fin (n+1) → ℂ),
    (∀ i, mat v i i = 1) ∧ (r = 1 → (∀ i j, conj (mat v i j) = mat v i j) ∧
      ∀ i, conj (x i) = x i) ∧ 0 < len x ∧
    b = quad (bs (mat v)) x / (len x * (perm (mat v)).re)}

theorem ratio_upper {n : ℕ} {r γ b : ℝ}
    (hr : (r = 1 ∧ γ = 1/2) ∨ (r = 0 ∧ γ = 1))
    (h : b ∈ ratios r n) : b ≤ γ * log (n+1) + 5*γ := by
  obtain ⟨d,v,x,hd,hm,hx,rfl⟩ := h
  have hp := total_pos (v := v) (by
    intro i
    have hh := hd i
    rw [mat, gram_self] at hh
    have he : len (v i) = 1 := by exact_mod_cast hh
    rw [he]; norm_num)
  rw [gram_quad, gram_perm, div_le_iff₀ (mul_pos hx hp)]
  have hu := upper v x (r := 1-r) (by rcases hr with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num)
    (by simp) hp (by
      rcases hr with ⟨rfl,_⟩|⟨rfl,_⟩
      · right
        intro i
        have := congrArg Complex.im ((hm rfl).2 i)
        simp only [Complex.conj_im] at this
        linarith
      · left; ring)
  rw [Fintype.card_fin] at hu
  apply hu.trans
  rw [mul_assoc _ (len x)]
  apply mul_le_mul_of_nonneg_right _ (mul_pos hx hp).le
  have hh := cost_log (n+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at hh
  rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith

theorem normalize {D I : Type} [Fintype D] [Fintype I] [DecidableEq I]
    {n : ℕ} (e : Fin (n+1) ≃ I) (v : I → D → ℂ) (x : I → ℂ)
    (hd : ∀ i, 0 < len (v i)) (hx : 0 < len x) (r : ℝ)
    (hr : r = 1 → (∀ i j, conj (mat v i j) = mat v i j) ∧ ∀ i, conj (x i) = x i) :
    score v x / (len x * sq (total v)) ∈ ratios r n := by
  let a (i : I) := ((sqrt (len (v i)))⁻¹:ℝ)
  let w (i : I) (p : D) := (a i:ℂ) * v i p
  let f := (Fintype.equivFin D).symm
  let u (j : Fin (n+1)) (p : Fin (Fintype.card D)) := w (e j) (f p)
  have he (j k) : mat u j k = (a (e j):ℂ) * a (e k) * mat v (e j) (e k) := by
    unfold mat gram
    rw [mul_sum]
    apply Fintype.sum_equiv f
    intro p
    simp [u,w]
    ring
  -- avoid dimension change in polynomial sums via the Gram expressions
  have he' : mat u = mat (w ∘ e) := by
    funext j k
    exact Fintype.sum_equiv f _ _ (fun _ => rfl)
  have hl : len (x ∘ e) = len x := Fintype.sum_equiv e _ _ (fun _ => rfl)
  refine ⟨_,u,x ∘ e,?_,?_,hl.symm ▸ hx,?_⟩
  · intro j
    rw [he,mat,gram_self,← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hh : a (e j)*a (e j)*len (v (e j)) = 1 := by
      unfold a
      rw [← mul_inv, ← pow_two, Real.sq_sqrt (hd _).le,inv_mul_cancel₀ (hd _).ne']
    rw [hh,Complex.ofReal_one]
  · intro hc
    exact ⟨fun i j => by rw [he,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
      (hr hc).1],fun i => (hr hc).2 (e i)⟩
  · rw [he',gram_quad,gram_perm,hl]
    have heq : total (w ∘ e) = total w := Fintype.prod_equiv e _ _ (fun _ => rfl)
    rw [heq]
    simp only [score,marked_equiv e,w,marked_scale,total_scale,sq_C,← mul_sum]
    have hp : ‖∏ i, (a i:ℂ)‖^2 ≠ 0 := by
      apply pow_ne_zero
      apply norm_ne_zero_iff.mpr
      exact prod_ne_zero_iff.mpr fun i _ =>
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (hd i)).ne')
    rw [mul_left_comm (len x), mul_div_mul_left _ _ hp]

end BapatSunder
end

noncomputable section
namespace BapatSunder
open Finset MvPolynomial
open scoped ComplexConjugate
open Real (sqrt log)
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {n : ℕ}

theorem bs_hermitian {D : Type} [Fintype D] (v : Fin (n+1) → D → ℂ)
    (i j : Fin (n+1)) :
    conj (bs (mat v) i j) = bs (mat v) j i := by
  have he (i j : Fin (n+1)) :
      bs (mat v) i j = gram (v i) (v j) *
        pair (∏ k, form (v (skip i k))) (∏ k, form (v (skip j k))) := by
    rw [wick (fun k => v (skip i k)) (fun k => v (skip j k))]
    rfl
  rw [he,he,map_mul,← pair_swap]
  simp [gram,mul_comm]

theorem gram_perm_real {D : Type} [Fintype D] (v : Fin n → D → ℂ) :
    perm (mat v) = (sq (total v) : ℂ) := by
  have h : perm (mat v) = pair (total v) (total v) := (wick v v).symm
  have hi := congrArg Complex.im (pair_swap (total v) (total v))
  rw [Complex.conj_im] at hi
  rw [h]
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]; linarith

section
variable {I : Type} [Fintype I]

def row (F : I → I → ℂ) (x : I → ℂ) (i : I) := ∑ j, F i j * x j

def Eigen (F : I → I → ℂ) (z : ℂ) : Prop :=
  ∃ x, x ≠ 0 ∧ ∀ i, row F x i = z * x i

def Largest (F : I → I → ℂ) (l : ℝ) : Prop :=
  Eigen F l ∧ ∀ z, Eigen F z → ∃ t : ℝ, z = t ∧ t ≤ l

def cross (F : I → I → ℂ) (x y : I → ℂ) : ℂ :=
  ∑ i, conj (x i) * row F y i

theorem quad_cross (F : I → I → ℂ) (x : I → ℂ) :
    quad F x = (cross F x x).re := by
  unfold quad cross row
  simp only [mul_sum,mul_assoc,mul_comm (x _)]

theorem cross_sym {F : I → I → ℂ} (h : ∀ i j, conj (F i j) = F j i)
    (x y : I → ℂ) :
    conj (cross F x y) = cross F y x := by
  simp only [cross,row,mul_sum,map_sum,map_mul,h,starRingEnd_self_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intros
  ring

theorem len_pos {x : I → ℂ} (h : x ≠ 0) : 0 < len x := by
  have he : ∃ i, x i ≠ 0 := by
    by_contra! h'
    exact h (funext h')
  obtain ⟨i,hi⟩ := he
  exact (pow_pos (norm_pos_iff.mpr hi) 2).trans_le
    (single_le_sum (f := fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i))

theorem len_scale (x : I → ℂ) (t : ℝ) :
    len (fun i => (t:ℂ)*x i) = t^2 * len x := by
  simp [len,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_sum]

theorem quad_scale (F : I → I → ℂ) (x : I → ℂ) (t : ℝ) :
    quad F (fun i => (t:ℂ)*x i) = t^2 * quad F x := by
  simp only [quad,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [map_mul, Complex.conj_ofReal, show (t:ℂ)*conj (x i)*(t*x j)*F i j =
      ((t^2:ℝ):ℂ) * (conj (x i)*x j*F i j) by push_cast; ring]
  rw [Complex.re_ofReal_mul]

theorem rayleigh_max [Nonempty I] (F : I → I → ℂ) :
    ∃ (l : ℝ) (x : I → ℂ), len x = 1 ∧ quad F x = l ∧ ∀ y, quad F y ≤ l * len y := by
  classical
  have cl : Continuous (len (I := I)) := by unfold len; fun_prop
  have cq : Continuous (quad F) := by unfold quad; fun_prop
  let S := {x : I → ℂ | len x = 1}
  have hs : IsCompact S := by
    apply (isCompact_closedBall (0 : I → ℂ) 1).of_isClosed_subset
      (isClosed_eq cl continuous_const)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hh : ‖x i‖^2 ≤ len x :=
      single_le_sum (f := fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    change len x = 1 at hx
    nlinarith
  have hn : S.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨Pi.single i 1,?_⟩
    change len _ = 1
    simp [len,Pi.single_apply,apply_ite norm,ite_pow]
  obtain ⟨x,hx,hmax⟩ := hs.exists_isMaxOn hn cq.continuousOn
  refine ⟨quad F x,x,hx,rfl,?_⟩
  intro y
  by_cases hy : y = 0
  · simp [hy,quad,len]
  have hp := len_pos hy
  let t := (sqrt (len y))⁻¹
  have ht : t^2 = (len y)⁻¹ := by unfold t; rw [inv_pow,Real.sq_sqrt hp.le]
  have ht' : (fun i => (t:ℂ)*y i) ∈ S := by
    change len _ = 1
    rw [len_scale,ht,inv_mul_cancel₀ hp.ne']
  have hb : quad F (fun i => (t:ℂ)*y i) ≤ quad F x := hmax ht'
  rw [quad_scale,ht,inv_mul_le_iff₀ hp,mul_comm] at hb
  exact hb

theorem quad_delta [DecidableEq I] {F : I → I → ℂ}
    (h : ∀ i j, conj (F i j) = F j i) (x : I → ℂ) (i : I) (z : ℂ) :
    quad F (x + (Pi.single i z : I → ℂ)) =
      quad F x + 2 * (conj z * row F x i).re + ‖z‖^2 * (F i i).re := by
  have he (u : I → ℂ) : cross F (x + (Pi.single i z : I → ℂ)) u =
      cross F x u + conj z * row F u i := by
    simp [cross,Pi.single_apply,add_mul,sum_add_distrib,apply_ite (conj : ℂ → ℂ),ite_mul]
  have he' : row F (x + (Pi.single i z : I → ℂ)) i = row F x i + F i i * z := by
    simp [row,Pi.single_apply,mul_add,sum_add_distrib,mul_ite]
  rw [quad_cross,quad_cross,he,← cross_sym h (x + (Pi.single i z : I → ℂ)) x,he,he',
    Complex.add_re,Complex.conj_re,Complex.add_re, mul_add,Complex.add_re,
    mul_left_comm (conj z) (F i i), mul_comm (conj z) z,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  ring

theorem len_delta [DecidableEq I] (x : I → ℂ) (i : I) (z : ℂ) :
    len (x + (Pi.single i z : I → ℂ)) = len x + 2 * (conj z * x i).re + ‖z‖^2 := by
  rw [len,len,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase univ (fun j => ‖x j‖^2) (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, ‖(x + (Pi.single i z : I → ℂ)) j‖^2 =
      ∑ j ∈ univ.erase i, ‖x j‖^2 := by
    apply sum_congr rfl
    intro j hj
    simp [Pi.single_apply,(mem_erase.mp hj).1]
  rw [he,Pi.add_apply,Pi.single_eq_same]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem is_eigen [DecidableEq I] {F : I → I → ℂ}
    (h : ∀ i j, conj (F i j) = F j i) {l : ℝ} {x : I → ℂ}
    (hx : len x = 1) (hq : quad F x = l) (hb : ∀ y, quad F y ≤ l * len y) :
    Eigen F l := by
  refine ⟨x,by intro he; simp [he,len] at hx,?_⟩
  intro i
  let z := row F x i - l*x i
  suffices z = 0 from sub_eq_zero.mp this
  by_contra hn
  let a := (F i i).re - l
  let t := (|a|+1)⁻¹
  have hp : 0 < t := by unfold t; positivity
  have ht : 0 < 2 + t*a := by
    have hu := mul_le_mul_of_nonneg_left (neg_abs_le a) hp.le
    have : t*(|a|+1) = 1 := inv_mul_cancel₀ (by positivity)
    linarith
  have hh := hb (x + Pi.single i ((t:ℂ)*z))
  rw [quad_delta h,len_delta,hx,hq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,map_mul,Complex.conj_ofReal,mul_assoc (t:ℂ),mul_assoc (t:ℂ) _ (x i)] at hh
  have hz : (conj z * row F x i).re - l * (conj z * x i).re = ‖z‖^2 := by
    have he : conj z * row F x i - (l:ℂ) * (conj z * x i) = conj z * z := by
      rw [mul_left_comm (l:ℂ),← mul_sub]
    rw [mul_comm (conj z) z,Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
    simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero] using congrArg Complex.re he
  have re (v : ℂ) : ((t:ℂ)*v).re = t*v.re := by simp
  rw [re,re] at hh
  have ht' := mul_pos (mul_pos hp (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))) ht
  unfold a at ht'
  linarith only [hh,ht',congrArg (fun u => t*u) hz]

theorem eigen_cross {F : I → I → ℂ} {z : ℂ} {x : I → ℂ}
    (he : ∀ i, row F x i = z * x i) : cross F x x = z * len x := by
  rw [← gram_self,gram,mul_sum,cross]
  apply sum_congr rfl
  intro i _
  rw [he,mul_left_comm]

theorem largest_of_bound {F : I → I → ℂ}
    (h : ∀ i j, conj (F i j) = F j i) {l : ℝ} (he : Eigen F l)
    (hb : ∀ y, quad F y ≤ l * len y) :
    Largest F l := by
  refine ⟨he,?_⟩
  rintro z ⟨x,hx,he⟩
  have hp := len_pos hx
  have hi := congrArg Complex.im (cross_sym h x x)
  rw [Complex.conj_im,eigen_cross he,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add] at hi
  have hz : z.im = 0 :=
    (mul_eq_zero.mp (show z.im * len x = 0 by linarith)).resolve_right hp.ne'
  refine ⟨z.re,by apply Complex.ext <;> simp [hz],?_⟩
  have hh := hb x
  rw [quad_cross,eigen_cross he,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] at hh
  exact le_of_mul_le_mul_right hh hp

theorem has_largest [Nonempty I] {F : I → I → ℂ}
    (h : ∀ i j, conj (F i j) = F j i) :
    ∃ l, Largest F l ∧ ∀ y, quad F y ≤ l * len y := by
  classical
  obtain ⟨l,x,hx,hq,hb⟩ := rayleigh_max F
  exact ⟨l,largest_of_bound h (is_eigen h hx hq hb) hb,hb⟩

theorem real_eigen {F : I → I → ℂ} (h : ∀ i j, conj (F i j) = F i j)
    {l : ℝ} (he : Eigen F l) :
    ∃ x, x ≠ 0 ∧ (∀ i, row F x i = l * x i) ∧ ∀ i, conj (x i) = x i := by
  obtain ⟨x,hx,hq⟩ := he
  let y (i : I) := x i + conj (x i)
  by_cases hy : y = 0
  · refine ⟨fun i => Complex.I * x i,?_,?_,?_⟩
    · intro hz
      apply hx
      funext i
      exact (mul_eq_zero.mp (congrFun hz i)).resolve_left Complex.I_ne_zero
    · intro i
      rw [mul_left_comm (l:ℂ),← hq i,row,row,mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    · intro i
      have hi : conj (x i) = -(x i) := eq_neg_of_add_eq_zero_right (congrFun hy i)
      rw [map_mul,hi,Complex.conj_I,neg_mul_neg]
  · refine ⟨y,hy,?_,by intro i; simp [y,add_comm]⟩
    intro i
    have hh := congrArg (conj : ℂ → ℂ) (hq i)
    simp only [row,map_sum,map_mul,h,Complex.conj_ofReal] at hh
    simpa only [row,y,mul_add,sum_add_distrib] using congrArg₂ (· + ·) (hq i) hh

end
end BapatSunder
end
