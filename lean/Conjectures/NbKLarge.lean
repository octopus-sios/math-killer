import Conjectures.NbKFanBound

/-! Dissipation estimate on the support of a two-path flow. Only
counts of vertices and incidences are needed, not cyclic orders. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}
variable {s t a b x y : V} {S X Y : Finset V}

namespace Block

structure Double (G : Net V) (S : Finset V) (a b : V) (A : Finset V)
    (F : V → V → ℝ) : Prop where
  flow : Flow G S a b F
  first : a ∉ A
  last : b ∉ A
  sub : A ⊆ S
  positive : ∀ x ∈ A, 0 < (G.N x).card
  degA : 2 ≤ deg G S a
  degB : 2 ≤ deg G S b
  la : load G F a = 1/2
  lb : load G F b = 1/2
  mid : ∀ x ∈ A, load G F x ≤ 1/2
  off : ∀ x ∈ S, x ≠ a → x ≠ b → x ∉ A → load G F x = 0

def extra (G : Net V) (S : Finset V) (a b : V) :=
  (deg G S a : ℝ) + deg G S b - 4

structure Counts (G : Net V) (S : Finset V) (a b : V) (A : Finset V) : Prop where
  many : 3 ≤ A.card
  neighbors : extra G S a b ≤ (S.card:ℝ)-A.card-2
  internal : (∑ x ∈ A, G.d x) ≤ 5*(A.card:ℝ) - 4 +
    6*((S.card:ℝ)-A.card-2) - 2*extra G S a b

private theorem linear_rate {x : V} (hx : 0 < (G.N x).card) :
    11*G.halfCost x * (1/2) ≤ 11/15 + 11/60 * G.d x := by
  have hn : 0 < G.d x := by unfold Net.d; exact_mod_cast hx
  have hp : 0 ≤ (G.d x - 5)*(G.d x - 6) := by
    rcases le_or_gt (G.N x).card 5 with le|gt
    · have h : G.d x ≤ 5 := by unfold Net.d; exact_mod_cast le
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h : 6 ≤ G.d x := by unfold Net.d; exact_mod_cast (show 6 ≤ (G.N x).card by omega)
      exact mul_nonneg (by linarith) (by linarith)
  unfold halfCost
  rw [max_def]
  split
  · field_simp
    linarith only [hp]
  · linarith

theorem Double.bound {A : Finset V} {F : V → V → ℝ} (p : Double G S a b A F)
    (h : Zone G s t S a b) :
    expense G S a b F ≤ pole (deg G S a) (extDeg G S a) (1/2) +
      pole (deg G S b) (extDeg G S b) (1/2) + (11/15*A.card + 11/60 * ∑ x ∈ A, G.d x) := by
  let c := price G S a b F
  have sub : insert a (insert b A) ⊆ S :=
    insert_subset h.start (insert_subset h.stop p.sub)
  have he : expense G S a b F = ∑ x ∈ insert a (insert b A), c x := by
    symm
    refine sum_subset sub fun z hz hn => ?_
    simp only [mem_insert,not_or] at hn
    simp [c,price,hn.1,hn.2.1,p.off z hz hn.1 hn.2.1 hn.2.2]
  have hmid : (∑ x ∈ A, c x) ≤ 11/15*A.card + 11/60 * ∑ x ∈ A, G.d x := by
    calc
      _ ≤ ∑ x ∈ A, (11/15 + 11/60*G.d x) := by
        refine sum_le_sum fun x hx => ?_
        have ha : x ≠ a := fun e => p.first (e ▸ hx)
        have hb : x ≠ b := fun e => p.last (e ▸ hx)
        have hn : 0 ≤ G.halfCost x := le_max_left _ _
        simp only [c,price,ha,hb,false_or,if_false]
        exact (mul_le_mul_of_nonneg_left (p.mid x hx) (mul_nonneg (by norm_num) hn)).trans
          (linear_rate (p.positive x hx))
      _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]; ring
  rw [he,sum_insert (by simp [h.ne,p.first]),sum_insert p.last,← add_assoc]
  have h1 : c a = pole (deg G S a) (extDeg G S a) (1/2) := by simp [c,price,p.la]
  have h2 : c b = pole (deg G S b) (extDeg G S b) (1/2) := by simp [c,price,p.lb]
  rw [h1,h2]
  exact add_le_add_right hmid _

theorem Double.plan {A : Finset V} {F : V → V → ℝ} (p : Double G S a b A F)
    (h : Zone G s t S a b) (q : Counts G S a b A) : Plan G s t S a b := by
  apply empty_plan p.flow
  have hlo {d : ℕ} (hd : 2 ≤ d) : bonus d ≤ (d:ℝ) - 2 := by
    unfold bonus
    split
    next he => subst d; norm_num
    next he =>
      have : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
      linarith
  have hhi (d : ℕ) : bonus d ≤ 1 := by unfold bonus; split <;> norm_num
  have he : (3:ℝ) ≤ A.card := by exact_mod_cast q.many
  have hN := q.neighbors
  have hI := q.internal
  unfold extra at hN hI
  unfold toll
  linarith only [p.bound h, he, hN, hI, pole_half p.degA (extDeg G S a),
    pole_half p.degB (extDeg G S b), hlo p.degA,hlo p.degB,hhi (deg G S a),hhi (deg G S b)]

end Block
end Net
end NbK
