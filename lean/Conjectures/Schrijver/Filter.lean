import Conjectures.Schrijver.Saving
import Conjectures.Schrijver.Pins

/-! A five-phase upper filter. Use the fifth root with trace -φ; this
permutes the projective phases and avoids choosing any tenth roots.
All unbalanced surviving terms are nonnegative, even at degree ten. -/
namespace SchrijverEulerianOrientations.Five
open Finset
noncomputable section
open scoped Classical

def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_eq : phi^2 = phi + 1 := by
  unfold phi
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem phi_bounds : 1 ≤ phi ∧ 987 * phi ≤ 1597 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have := Real.sqrt_nonneg 5
  unfold phi
  constructor <;> nlinarith

theorem roots : ∃ z t : ℂ, z*t = 1 ∧ z+t = -(phi : ℂ) ∧ z^5 = 1 ∧ t^5 = 1 := by
  let s := Real.sqrt (4 - phi^2)
  have hs : (s:ℂ)^2 = 4 - (phi:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 4-phi^2 by rw [phi_eq]; linarith [phi_bounds.2])
  let z := (-(phi:ℂ) + Complex.I*s)/2
  let t := (-(phi:ℂ) - Complex.I*s)/2
  have ht : z+t = -(phi:ℂ) := by unfold z t; ring
  have hm : z*t = 1 := by
    unfold z t
    linear_combination -(s:ℂ)^2/4 * Complex.I_sq + hs / 4
  have hv : (phi:ℂ)^2 = (phi:ℂ) + 1 := by exact_mod_cast phi_eq
  have aux (x y : ℂ) (h : x*y = 1) (k : x+y = -(phi:ℂ)) : x^5 = 1 := by
    have e : x^2 + (phi:ℂ)*x + 1 = 0 := by linear_combination x*k - h
    linear_combination (x-1)*(x^2 + (1-(phi:ℂ))*x+1)*e + (x-1)*x^2*hv
  exact ⟨z,t,hm,ht,aux _ _ hm ht,aux _ _ (by rw [mul_comm,hm]) (by rw [add_comm,ht])⟩

def signed (i j : F) : ℝ :=
  if i=j then 2 else if (i.val+1)%5=j.val ∨ (j.val+1)%5=i.val then -phi else phi-1

theorem dominance (i j : F) : |987 * signed i j| ≤ (mat i j:ℝ) := by
  unfold mat signed
  split_ifs <;> rw [abs_le] <;> constructor <;> push_cast <;> linarith [phi_bounds.1,phi_bounds.2]

variable {z t : ℂ}

set_option maxHeartbeats 1500000 in
theorem contraction (hm : z*t=1) (ha : z+t = -(phi:ℂ)) (hz : z^5=1) (ht : t^5=1)
    (i j : F) : (signed i j : ℂ) = z^i.val * t^j.val + t^i.val * z^j.val := by
  have hv : (phi:ℂ)^2 = (phi:ℂ) + 1 := by exact_mod_cast phi_eq
  have h2 : z^2+t^2 = (phi:ℂ)-1 := by linear_combination (z+t-(phi:ℂ))*ha - 2*hm + hv
  have e3 : z^3 = t^2 := by
    calc
      _ = z^3 * (z*t)^2 := by rw [hm]; ring
      _ = z^5 * t^2 := by ring
      _ = _ := by rw [hz,one_mul]
  have e4 : z^4 = t := by
    calc
      _ = z^4 * (z*t) := by rw [hm,mul_one]
      _ = z^5 * t := by ring
      _ = _ := by rw [hz,one_mul]
  have f3 : t^3 = z^2 := by
    rw [← e4, ← pow_mul, show 4*3=5*2+2 by decide,
      pow_add, pow_mul, hz]; ring
  have f4 : t^4 = z := by
    rw [← e4, ← pow_mul, show 4*4=5*3+1 by decide,
      pow_add, pow_mul, hz]; ring
  have aux (m n : ℕ) (h : m ≤ n) :
      z^m*t^n+t^m*z^n = z^(n-m)+t^(n-m) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left,pow_add,pow_add,← mul_assoc,← mul_assoc,← mul_pow,
      ← mul_pow,hm,mul_comm t z,hm]
    simp [add_comm]
  have H (i j : F) (h : i.val ≤ j.val) :
      (signed i j : ℂ) = z^i.val * t^j.val + t^i.val * z^j.val := by
    rw [aux _ _ h]
    fin_cases i <;> fin_cases j <;> first | (simp at h; done) |
      (norm_num [signed,e3,e4,f3,f4] <;> first | exact ha.symm | exact h2.symm |
        (rw [add_comm]; first | exact ha.symm | exact h2.symm) | ring)
  rcases le_total i.val j.val with h|h
  · exact H i j h
  have he : signed i j = signed j i := by simp [signed,eq_comm,or_comm]
  rw [he,H j i h]; ring

def phase (z : ℂ) (i : F) := (Real.sqrt 987:ℂ) * z^i.val

theorem edge (hm : z*t=1) (ha : z+t = -(phi:ℂ)) (hz : z^5=1) (ht : t^5=1)
    (i j : F) : ((987 * signed i j : ℝ) : ℂ) = phase z i * phase t j + phase t i * phase z j := by
  have hs : (Real.sqrt 987:ℂ)^2 = 987 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 987)
  rw [Complex.ofReal_mul,contraction hm ha hz ht]
  norm_num [phase]
  linear_combination -(z^i.val*t^j.val+t^i.val*z^j.val)*hs

theorem average (hz : z^5=1) (ht : t^5=1) (j k : ℕ) :
    Graph.moment (phase z) (phase t) (fun _ => 1) j k =
    ((if z^j*t^k=1 then (Real.sqrt 987)^(j+k)*5 else 0 : ℝ):ℂ) := by
  let a := z^j*t^k
  have hv : a^5 = 1 := by
    unfold a
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm k,
      pow_mul,pow_mul,hz,ht]; simp
  have he (i : F) : phase z i ^ j * phase t i ^ k =
      (Real.sqrt 987:ℂ)^(j+k) * a^i.val := by
    unfold phase a
    rw [pow_add,mul_pow,mul_pow,mul_pow]
    ring
  simp only [Graph.moment,Complex.ofReal_one,one_mul,he,← mul_sum]
  split
  · next h => simp [a,h,F]
  · next h =>
    have hh : (∑ i : F, a^i.val) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => a^i)]
      apply mul_right_cancel₀ (sub_ne_zero.mpr (show a ≠ 1 from h))
      rw [geom_sum_mul,hv,sub_self,zero_mul]
    simp [hh]

theorem filter_bound {V : Type*} [Fintype V] [LinearOrder V] {G : Graph V} {s : Finset V}
    (h : ∀ i ∈ s, G.deg s i % 2 = 0) :
    G.count s * (∏ v ∈ s, ((987:ℝ)^(G.deg s v / 2)*5)) ≤
      G.spin s (fun _ _ i j => mat i j) (fun _ _ => 1) := by
  classical
  obtain ⟨z,t,hm,ha,hz,ht⟩ := roots
  let M : V → V → F → F → ℝ := fun (_ _ : V) i j => (987:ℝ)*signed i j
  let f (j k : ℕ) := if z^j*t^k=1 then (Real.sqrt 987)^(j+k)*5 else 0
  have he : G.spin s M (fun _ _ => 1) =
      ∑ o : G.Dir s, ∏ i ∈ s, f (Graph.outs o i) (Graph.ins o i) := by
    apply Complex.ofReal_injective
    rw [Graph.spin_moments (fun _ => phase z) (fun _ => phase t)
      (fun _ _ => edge hm ha hz ht),Complex.ofReal_sum]
    simp only [Complex.ofReal_prod, average hz ht, f]
  apply le_trans _ (show G.spin s M (fun _ _ => 1) ≤ _ from ?_)
  · rw [he, Graph.count, ← sum_boole, sum_mul]
    apply sum_le_sum
    intro o _
    split
    · next ho =>
      rw [one_mul]
      apply le_of_eq
      apply prod_congr rfl
      intro i hi
      have hf := ho i hi
      have hs := Graph.split_degree o hi
      unfold f
      rw [hf,← mul_pow,hm,one_pow,ite_eq_left rfl,← two_mul, pow_mul,
        Real.sq_sqrt (by norm_num), show G.deg s i / 2 = Graph.ins o i by omega]
    · rw [zero_mul]
      exact prod_nonneg (fun _ _ => by unfold f; split <;> positivity)
  · unfold Graph.spin
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro σ _
    simp only [Graph.term,prod_const_one,one_mul]
    apply le_trans (le_abs_self _)
    rw [abs_prod]
    generalize G.edges s = es
    induction es using Finset.induction_on with
    | empty => simp
    | @insert e es hn ih =>
      rw [prod_insert hn,prod_insert hn]
      exact mul_le_mul (dominance _ _) ih (prod_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)

end
end SchrijverEulerianOrientations.Five
