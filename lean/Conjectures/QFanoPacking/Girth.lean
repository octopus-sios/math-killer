import Conjectures.QFanoPacking.Shadow

/-! Weighted incidence inequalities on the graph of nonspread lines.
In an induced graph on t vertices the non-returning walks of lengths one
and two starting at a fixed vertex have distinct endpoints. This bounds
the sum of squared degrees by t(t-1). -/

noncomputable section
open Finset Submodule
open scoped Classical
namespace QFanoPacking
attribute [local instance] Fintype.ofFinite
set_option linter.unusedSectionVars false
variable {E : Type*} [AddCommGroup E] [Module 𝔽 E] [Finite E]
variable {H F R B C P Q L A : Space E} {K S D : Finset (Space E)} {b : Form E} {a x y r : E}
variable {T : Finset (Space E)}

def weight (R : Space E) (T : Finset (Space E)) (f : Space E → ℕ) (A : Space E) :=
  ∑ B ∈ T, if adj R A B then f B else 0
def degree (R : Space E) (T : Finset (Space E)) (A : Space E) :=
  cnt T (adj R A)
def support (R F : Space E) (T : Finset (Space E)) :=
  (points R F).filter (fun P => 0 < cnt T (P ≤ ·))

lemma ind' {α : Type*} (P : Prop) [Decidable P] (T : Finset α) (f : α → ℕ) :
    (∑ i ∈ T, if P then f i else 0) = if P then ∑ i ∈ T, f i else 0 := by
  by_cases h : P <;> simp [h]

lemma weighted_sum (R : Space E) (T : Finset (Space E)) (f : Space E → ℕ) :
    ∑ A ∈ T, weight R T f A = ∑ A ∈ T, degree R T A * f A := by
  unfold weight
  rw [sum_comm]
  apply sum_congr rfl
  intro A h
  rw [degree,← ind,sum_mul]
  apply sum_congr rfl
  intro B j
  by_cases v : adj R A B
  · simp [v,v.rev]
  · have n : ¬ adj R B A := fun l => v l.rev
    simp [v,n]

namespace Grid
variable (q : Grid b R F S D) (s : T ⊆ D)
include q s
lemma radius (i : A ∈ T) : weight R T (degree R T) A + 1 ≤ #T := by
  have t : ∀ B ∈ T, (if adj R A B then degree R T B else 0) =
      cnt T (fun L => adj R A B ∧ adj R B L ∧ L ≠ A) + (if adj R A B then 1 else 0) := by
    intro B h
    split
    · next a =>
      have u : cnt T (fun L => adj R A B ∧ adj R B L ∧ L ≠ A) =
          cnt T (fun L => adj R B L ∧ ¬L = A) := ce fun _ _ => by simp [a]
      have v : cnt T (fun L => adj R B L ∧ L = A) = 1 :=
        uniq.mpr ⟨A,⟨i,a.rev,rfl⟩,fun _ h => h.2.2⟩
      have j := cnt_add T (adj R B) (· = A)
      rw [v] at j
      rw [degree,u,add_comm,j]
    · next a => rw [miss (P:=fun L => adj R A B ∧ adj R B L ∧ L ≠ A)
        (fun _ _ h => a h.1)]
  have l : ∀ L ∈ T, cnt T (fun B => adj R A B ∧ adj R B L ∧ L ≠ A) +
      (if adj R A L then 1 else 0) + (if L = A then 1 else 0) ≤ 1 := by
    intro L j
    by_cases h : L = A
    · subst L
      simp [cnt,adj]
    by_cases v : adj R A L
    · have n := miss (T:=T) (P:=fun B => adj R A B ∧ adj R B L ∧ L ≠ A)
        (fun B k a => q.no_tri (s i) (s k) (s j) a.1 v a.2.1)
      rw [n,ite_eq_right h,ite_eq_left v]
    simp only [ite_eq_right h,ite_eq_right v,add_zero]
    apply cle.mpr
    intro B k x C u y
    exact q.no_square (s i) (s j) (s k) (s u) (Ne.symm h) x.1 x.2.1.rev y.1 y.2.1.rev
  have h := sl l
  have e : cnt T (· = A) = 1 := uniq.mpr ⟨A,⟨i,rfl⟩,fun _ j => j.2⟩
  rw [sum_add_distrib,sum_add_distrib,Flat.indicator T (· = A),e,sum_const,smul_eq_mul,mul_one] at h
  rw [weight,sum_congr rfl t,sum_add_distrib,
    flip T T (fun B L => adj R A B ∧ adj R B L ∧ L ≠ A)]
  exact h

lemma sparse :
    4 * (∑ A ∈ T, degree R T A) ≤ #T * #T + #T*3 := by
  have a : ∀ A ∈ T, 4 * degree R T A ≤ degree R T A * degree R T A + 4 := by
    intro A _
    nlinarith [sq_nonneg ((degree R T A : ℤ)-2)]
  have h := sl a
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← weighted_sum] at h
  have r := sl (s:=T) (f:=fun A => weight R T (degree R T) A + 1) (fun _ i => q.radius s i)
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at r
  omega

lemma degree_eq (i : A ∈ T) :
    degree R T A + 3 = ∑ P ∈ points R A, cnt T (P ≤ ·) := by
  have t : ∀ B ∈ T, cnt (points R A) (· ≤ B) =
      (if adj R A B then 1 else 0) + (if B = A then 1 else 0)*3 := by
    intro B j
    by_cases e : B = A
    · subst B
      rw [hit (fun _ p => (mq.mp p).2.2),(q.nd (s i)).three]
      simp [adj]
    rw [(q.nd (s i)).inc (q.nd (s j)) (Ne.symm e),ite_eq_right e]; simp
  have e : cnt T (· = A) = 1 := uniq.mpr ⟨A,⟨i,rfl⟩,fun _ j => j.2⟩
  rw [flip (points R A) T (· ≤ ·),sum_congr rfl t,sum_add_distrib,← sum_mul,
    Flat.indicator T (· = A),e,ind,degree,one_mul]

lemma identity :
    (∑ A ∈ T, degree R T A) + 2 * #(support R F T) = 6 * #T := by
  let f := fun P : Space E => cnt T (P ≤ ·)
  have r : ∀ P ∈ points R F, f P * f P + 2*(if 0 < f P then 1 else 0) = 3*f P := by
    intro P p
    have h : f P ≤ 2 := (cnt_sub s _).trans (q.deg p).le
    interval_cases _ : f P <;> decide
  have a := congrArg (fun m => m) (total_nodes (fun _ h => q.nd (s h)))
  change (∑ P ∈ points R F, f P) = #T*3 at a
  have m := sum_congr rfl r
  rw [sum_add_distrib,← mul_sum,← mul_sum,a,← card_filter] at m
  have v : ∀ A ∈ T, degree R T A + 3 =
      ∑ P ∈ points R F, if P ≤ A then f P else 0 := by
    intro A i
    rw [q.degree_eq s i,← sum_filter]
    have eq : (points R F).filter (· ≤ A) = points R A := by
      ext P
      exact ⟨fun h => (q.nd (s i)).transfer (mem_filter.mp h).1 (mem_filter.mp h).2,
        fun h => mem_filter.mpr ⟨(q.nd (s i)).left h,(mq.mp h).2.2⟩⟩
    rw [eq]
  have w := sum_congr rfl v
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_comm] at w
  have z : ∀ P ∈ points R F, (∑ A ∈ T, if P ≤ A then f P else 0) = f P * f P := by
    intro P _
    rw [← sum_filter,sum_const,smul_eq_mul]; rfl
  rw [sum_congr rfl z] at w
  change _ + 2 * #(support R F T) = _ at m
  omega

lemma isolated (j : #T = 4) (m : #(support R F T) ≤ 9) (i : A ∈ T) :
    1 ≤ degree R T A := by
  by_contra! h
  have z : degree R T A = 0 := by omega
  have u : ∀ B ∈ T.erase A, degree R (T.erase A) B = degree R T B := by
    intro B r
    have n : ¬ adj R B A := fun l => by
      have t : 0 < cnt T (adj R A) := cpos.mpr ⟨B,(mem_erase.mp r).2,l.rev⟩
      change 0 < degree R T A at t; omega
    unfold degree cnt
    rw [filter_erase,erase_eq_of_notMem (by simp [n])]
  have t := q.sparse ((erase_subset A T).trans s)
  rw [card_erase_of_mem i,j,sum_congr rfl u] at t
  have e := q.identity s
  rw [j,← add_sum_erase T (degree R T) i,z] at e
  have a : ∀ x y : ℕ, y ≤ 9 → 4*x ≤ 18 → 0+x+2*y = 24 → False := by omega
  exact a ((T.erase A).sum (degree R T)) _ m t e

lemma limitations (w : Space E → ℕ) (n : ℕ) (pos : 0 < n)
    (o : ∀ L ∈ T, 1 ≤ w L)
    (total : ∑ L ∈ T, w L = n)
    (bounds : ∀ L ∈ T, 3 * w L + weight R T w L ≤ n)
    (m : #(support R F T) ≤ 9) :
    #T = 3 ∧ #(support R F T) = 9 := by
  have e := q.identity s
  have a := q.sparse s
  have b := sl bounds
  rw [sum_add_distrib,← mul_sum,total,weighted_sum,sum_const,smul_eq_mul] at b
  have t := card_le_card s
  rw [q.sizes.2] at t
  have t3 : 3 ≤ #T := by
    by_contra! h
    have := Nat.mul_le_mul_right n (show #T ≤ 2 by omega)
    omega
  have t4 : #T ≤ 4 := by
    by_contra! h
    interval_cases _ : #T <;> omega
  have y : ∀ L ∈ T, degree R T L ≤ degree R T L * w L := fun L h => by
    simpa using Nat.mul_le_mul_left (degree R T L) (o _ h)
  have f := sl y
  by_cases j : #T = 4
  · have l : ∀ L ∈ T, w L + degree R T L ≤ degree R T L * w L + 1 := by
      intro L h
      have := o L h
      have := q.isolated s j m h
      nlinarith
    have g := sl l
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,total] at g
    rw [j] at b
    omega
  have j' : #T = 3 := by omega
  rw [j'] at b
  omega

end Grid
end QFanoPacking
