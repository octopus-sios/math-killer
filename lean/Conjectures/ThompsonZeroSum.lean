import Conjectures.ThompsonPartition
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! A group-ring proof of the zero-sum bound for generators of prime-power
orders. The induction peels off one factor by expanding along the axes. -/
namespace ThompsonCyclicMatrix.ZeroSum
open Finset AddMonoidAlgebra
variable {G F J ι : Type*} [AddCommMonoid G] [Field F] [Fintype J]

noncomputable def delta (F : Type*) [Field F] (x : G) : AddMonoidAlgebra F G :=
  1 - single x 1

lemma nil {p : ℕ} [Fact p.Prime] [CharP F p] {x : G} {b : ℕ} (h : (p^b) • x = 0) :
    delta F x ^ (p^b) = 0 := by
  let R := AddMonoidAlgebra F G
  have : CharP R p := CharP.of_ringHom_of_ne_zero (algebraMap F R) p (Fact.out : p.Prime).pos.ne'
  rw [delta,sub_pow_expChar_pow,one_pow,single_pow,h,one_pow,← one_def,sub_self]

def Generates (a : J → G) : Prop :=
  ∀ P : G → Prop, P 0 → (∀ x y, P x → P y → P (x+y)) → (∀ i, P (a i)) → ∀ x, P x

lemma vanish (a : J → G) (hg : Generates a) (n : J → ℕ)
    (hn : ∀ i, delta F (a i) ^ n i = 0) (s : Finset ι) (x : ι → G)
    (c : J → ℕ) (h : (∑ i, (n i - 1)) < #s + ∑ i, c i) :
    (∏ i ∈ s, delta F (x i)) * ∏ j, delta F (a j) ^ c j = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    rw [card_empty,zero_add] at h
    obtain ⟨i,hi⟩ : ∃ i, n i ≤ c i := by
      by_contra! e
      exact h.not_ge (sum_le_sum fun i _ => Nat.le_sub_one_of_lt (e i))
    rw [prod_empty,one_mul]
    apply prod_eq_zero (mem_univ i)
    rw [← Nat.add_sub_of_le hi,pow_add,hn,zero_mul]
  | @insert b s hb ih =>
    rw [card_insert_of_notMem hb] at h
    rw [prod_insert hb,mul_assoc]
    let r := (∏ i ∈ s, delta F (x i)) * ∏ j, delta F (a j) ^ c j
    apply hg (fun y => delta F y * r = 0)
    · rw [delta,← one_def,sub_self,zero_mul]
    · intro u v hu hv
      have e : delta F (u+v) = delta F u + single u 1 * delta F v := by
        rw [delta,delta,delta,mul_sub,mul_one,single_mul_single,one_mul]; abel
      rw [e,add_mul,mul_assoc,hu,hv,mul_zero,add_zero]
    · intro i
      let c' := fun j => c j + if i = j then 1 else 0
      have hc : ∑ j, c' j = (∑ j, c j) + 1 := by simp [c',sum_add_distrib]
      have hp : (∏ j, delta F (a j) ^ c' j) =
          (∏ j, delta F (a j) ^ c j) * delta F (a i) := by
        simp only [c',pow_add,prod_mul_distrib]
        congr 1
        simp [apply_ite]
      have hi := ih c' (by rw [hc]; omega)
      rw [hp,← mul_assoc,mul_comm _ (delta F (a i))] at hi
      exact hi

private lemma expansion (x : ι → G) (s : Finset ι) :
    (∏ i ∈ s, -single (x i) (1 : F)) = single (∑ i ∈ s, x i) ((-1 : F)^#s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_def]
  | @insert b s hb ih =>
    rw [prod_insert hb,ih,neg_mul,single_mul_single,one_mul,sum_insert hb,
      card_insert_of_notMem hb,pow_succ,mul_neg_one]
    simp

lemma find (F : Type*) [Field F] (s : Finset ι) (x : ι → G)
    (h : (∏ i ∈ s, delta F (x i)) = 0) :
    ∃ t ⊆ s, t.Nonempty ∧ ∑ i ∈ t, x i = 0 := by
  classical
  by_contra! he
  simp only [delta,sub_eq_add_neg,prod_one_add] at h
  have eq := congrArg (fun r : AddMonoidAlgebra F G => r.coeff 0) h
  simp only [coeff_sum,Finsupp.finsetSum_apply,expansion,coeff_single,coeff_zero,
    Finsupp.zero_apply] at eq
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))] at eq
  · simp at eq
  · intro t ht hn
    have e := he t (mem_powerset.mp ht) (nonempty_iff_ne_empty.mpr hn)
    exact Finsupp.single_eq_of_ne (Ne.symm e)

theorem zero_sum (F : Type*) [Field F] (a : J → G) (hg : Generates a) (n : J → ℕ)
    (hn : ∀ i, delta F (a i) ^ n i = 0) (s : Finset ι) (x : ι → G)
    (h : (∑ i, (n i - 1)) < #s) : ∃ t ⊆ s, t.Nonempty ∧ ∑ i ∈ t, x i = 0 := by
  apply find F
  simpa using vanish a hg n hn s x (fun _ => 0) (by simpa using h)

end ThompsonCyclicMatrix.ZeroSum
