import Conjectures.NbKPoisson

/-! Expected first hitting times as sums of survival probabilities. -/

noncomputable section
namespace NbK
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Net
set_option linter.unusedSectionVars false
variable (G : Net V)

open Filter Topology
open scoped Classical

/-- Probability of avoiding the target at times 0 through n, given initial arc xy.
The recursion averages over the permitted next arcs. -/
def survive (T : V → V → Prop) : ℕ → V → V → ℝ
  | 0, x, y => if y ∈ G.N x ∧ ¬T x y then 1 else 0
  | n+1, x, y =>
    if y ∈ G.N x ∧ ¬T x y then G.P (survive T n) x y else 0

def truncHit (T : V → V → Prop) (n : ℕ) (x y : V) :=
  ∑ i ∈ range n, G.survive T i x y

/-- Expected hitting time, using the tail-sum definition. -/
def hit (T : V → V → Prop) (x y : V) := ∑' i, G.survive T i x y

variable {G} {T : V → V → Prop}
theorem survive_nn (h : G.Admissible) (T : V → V → Prop) (n : ℕ) (x y : V) :
    0 ≤ G.survive T n x y := by
  induction n generalizing x y with
  | zero => rw [survive]; split <;> norm_num
  | succ n ih =>
    rw [survive]
    split
    · exact div_nonneg (sum_nonneg fun z _ => ih y z) (by linarith [dle h y])
    · exact le_rfl

theorem trunc_succ (G : Net V) (T : V → V → Prop) (n : ℕ) (x y : V) :
    G.truncHit T (n+1) x y =
      if y ∈ G.N x ∧ ¬T x y then 1 + G.P (G.truncHit T n) x y else 0 := by
  unfold truncHit
  rw [sum_range_succ']
  by_cases hh : y ∈ G.N x ∧ ¬T x y
  · have hs (i : ℕ) : G.survive T (i+1) x y = G.P (G.survive T i) x y := by rw [survive, if_pos hh]
    rw [show G.survive T 0 x y = 1 by rw [survive, if_pos hh], if_pos hh]
    simp only [hs, P]
    simp only [div_eq_mul_inv, sum_mul]
    rw [add_comm, sum_comm]
  · have hs (i : ℕ) : G.survive T i x y = 0 := by cases i <;> simp [survive, hh]
    simp [hs, hh]

theorem limit_hit (h : G.Admissible) (ht : G.Target T) (x y : V) :
    HasSum (fun i => G.survive T i x y) (G.hit T x y) := by
  obtain ⟨f, hf⟩ := (invertible h ht).2 (G.survive T 0)
  have hn := maximum_principle h ht f (fun u v => by rw [hf]; exact survive_nn h T 0 u v)
  have le (n : ℕ) (u v : V) : G.truncHit T n u v ≤ f u v := by
    induction n generalizing u v with
    | zero => simpa [truncHit] using hn u v
    | succ n ih =>
      rw [trunc_succ]
      split
      next hv =>
        have he := congrFun (congrFun hf u) v
        simp only [killed, LinearMap.coe_mk, AddHom.coe_mk, survive, if_pos hv, g] at he
        have hl := P_mono h (f := G.truncHit T n) (l := f) (fun a b _ => ih a b) u v
        linarith
      next => exact hn u v
  have sm : Summable (fun i => G.survive T i x y) :=
    summable_of_sum_range_le (fun i => survive_nn h T i x y) (le · x y)
  exact sm.hasSum

theorem hit_nn (h : G.Admissible) (T : V → V → Prop) (x y : V) :
    0 ≤ G.hit T x y := tsum_nonneg fun i => survive_nn h T i x y

theorem hit_on (G : Net V) (x y : V) (ht : T x y) : G.hit T x y = 0 := by
  have hz (n : ℕ) : G.survive T n x y = 0 := by
    cases n <;> simp [survive, ht]
  simp [hit, hz]

theorem hit_off (h : G.Admissible) (ht : G.Target T) (x y : V)
    (hy : y ∈ G.N x) (nt : ¬T x y) : G.g (G.hit T) x y = 1 := by
  have hl (a b : V) : Tendsto (fun n => G.truncHit T n a b) atTop (𝓝 (G.hit T a b)) :=
    (limit_hit h ht a b).tendsto_sum_nat
  have hp : Tendsto (fun n => G.P (G.truncHit T n) x y) atTop (𝓝 (G.P (G.hit T) x y)) :=
    (tendsto_finsetSum (f := fun z n => G.truncHit T n y z)
      ((G.N y).erase x) (fun z _ => hl y z)).div_const _
  have lt : Tendsto (fun n => G.truncHit T (n+1) x y) atTop (𝓝 (G.hit T x y)) :=
    (hl x y).comp (tendsto_add_atTop_nat 1)
  simp only [trunc_succ, if_pos (And.intro hy nt)] at lt
  have he := tendsto_nhds_unique lt (hp.const_add 1)
  exact sub_eq_iff_eq_add.mpr he

/-- Deficit of the Poisson right-hand side from one. -/
def mass (G : Net V) (T : V → V → Prop) (x y : V) := 1 - G.g (G.hit T) x y

theorem mass_nn (h : G.Admissible) (ht : G.Target T)
    (x y : V) (hy : y ∈ G.N x) : 0 ≤ G.mass T x y := by
  unfold mass
  by_cases hh : T x y
  · have hp : 0 ≤ G.P (G.hit T) x y :=
      div_nonneg (sum_nonneg fun z _ => hit_nn h T y z) (by linarith [dle h y])
    rw [g, G.hit_on x y hh]
    linarith
  rw [hit_off h ht x y hy hh, sub_self]

theorem mass_total (h : G.Admissible) (T : V → V → Prop) : G.arcs (G.mass T) = G.D := by
  have hz := g_total h (G.hit T)
  simp only [arcs] at hz
  simp only [arcs, mass, sum_sub_distrib, hz, sub_zero, sum_const, nsmul_eq_mul, mul_one, D, d]

def AtHead (G : Net V) (T : V → V → Prop) (t : V) :=
  G.Target T ∧ ∀ x y, y ∈ G.N x → T x y → y = t

def sink (G : Net V) (t x : V) := G.d x - if x = t then G.D else 0

theorem sink_sum (G : Net V) (t : V) : ∑ x, G.sink t x = 0 := by simp [sink, sum_sub_distrib, D]

theorem hit_div (h : G.Admissible) {t : V} (ht : G.AtHead T t) (x : V) :
    G.div (cur (G.hit T)) x = G.sink t x := by
  have hz (a : V) (ha : a ≠ t) : (∑ y ∈ G.N a, G.mass T y a) = 0 := by
    refine sum_eq_zero fun y hy => ?_
    have nt : ¬ T y a := fun e => ha (ht.2 y a (G.sym hy) e)
    rw [mass, hit_off h ht.1 y a (G.sym hy) nt, sub_self]
  have hi : (∑ y ∈ G.N x, G.mass T y x) = if x = t then G.D else 0 := by
    split
    next he =>
      subst x
      rw [← mass_total h T, G.swap]
      exact (sum_eq_single_of_mem t (mem_univ t) (fun a _ ha => hz a ha)).symm
    next he => exact hz x he
  simp only [mass, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hi
  rw [← g_in h, sink, ← hi]
  unfold d
  ring

end Net
end NbK

