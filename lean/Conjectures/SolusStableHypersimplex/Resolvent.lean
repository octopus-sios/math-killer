import Conjectures.SolusStableHypersimplex.Kernel

/-!
Switch the roles of the two variables. `mix n s p` is the series in x with
k-th coefficient [zⁿ] p(z) T(z)^k. The tridiagonal equation gives a
two-step recursion in n. Rescaling this recursion moves the restriction
from arbitrary gaps to positive gaps and from the full to the inner states.
-/

noncomputable section
namespace SolusStableHypersimplex.Transfer

open PowerSeries Finset
variable {d : ℕ}

private def mix (n : ℕ) (s : Bool) (p : (Mat d)⟦X⟧) : (Mat d)⟦X⟧ :=
  mk fun k => coeff n (p * T d s ^ k)

private theorem add (n : ℕ) (s : Bool) (p q : (Mat d)⟦X⟧) :
    mix n s (p + q) = mix n s p + mix n s q := by
  apply PowerSeries.ext; simp only [mix,coeff_mk,map_add,add_mul,forall_const]

private theorem sub (n : ℕ) (s : Bool) (p q : (Mat d)⟦X⟧) :
    mix n s (p - q) = mix n s p - mix n s q := by
  apply PowerSeries.ext; simp only [mix,coeff_mk,map_sub,sub_mul,forall_const]

private theorem one (n : ℕ) (s : Bool) :
    mix n s (1 : (Mat d)⟦X⟧) = (if n = 0 then 1 else 0) + X * mix n s (T d s) := by
  apply PowerSeries.ext
  rintro (_|k)
  · rw [map_add, coeff_zero_X_mul, add_zero]
    simp only [mix,coeff_mk,pow_zero,one_mul,coeff_one]
    split <;> simp
  · rw [map_add,coeff_succ_X_mul]
    simp only [mix,coeff_mk,pow_succ',one_mul]
    split <;> simp [coeff_one]

private theorem liftA (s : Bool) (p : (Mat d)⟦X⟧) (n : ℕ) :
    mix (n+1) s (X * C (A d) * p) = C (A d) * mix n s p := by
  apply PowerSeries.ext; intro k
  simp only [mix,coeff_mk,mul_assoc,coeff_succ_X_mul,coeff_C_mul]

private theorem liftZ (s : Bool) (p : (Mat d)⟦X⟧) (n : ℕ) :
    mix (n+2) s (Z d * p) = C (E d) * mix n s p := by
  apply PowerSeries.ext; intro k
  simp only [mix,Z,coeff_mk,mul_assoc,coeff_succ_X_mul,coeff_C_mul]

private theorem lowZ (s : Bool) (p : (Mat d)⟦X⟧) (n : ℕ) (hn : n < 2) :
    mix n s (Z d * p) = 0 := by
  apply PowerSeries.ext; intro k
  rcases n with _|_|n <;> try omega
  all_goals simp only [mix,Z,coeff_mk,mul_assoc,coeff_succ_X_mul,
    coeff_zero_X_mul,map_zero]

private theorem lowA (s : Bool) (p : (Mat d)⟦X⟧) :
    mix 0 s (X * C (A d) * p) = 0 := by
  apply PowerSeries.ext; intro k
  simp only [mix,coeff_mk,mul_assoc,coeff_zero_X_mul,map_zero]

private def G (d n : ℕ) (s : Bool) := mix n s (M d)

private theorem rec_eq (hd : 0 < d) (n : ℕ) (s : Bool) :
    G d n s - mix n s (X * C (A d) * M d) + mix n s (Z d * M d) =
      (if n = 0 then 1 else 0) + X * mix n s (T d s) := by
  rw [← one, ← inverse hd]
  unfold Q G
  rw [add_mul,sub_mul,one_mul,add,sub]

private theorem balance (hd : 0 < d) (n : ℕ) (s : Bool) :
    (if s then G d n s else (1-X) * G d n s) =
      (if n = 0 then 1 else 0) + mix n s (X * C (A d) * M d) -
      (if s then (1-X) else 1) * mix n s (Z d * M d) := by
  have h := rec_eq hd n s
  cases s <;> simp only [T,W,G,Bool.false_eq_true,ite_true,ite_false,one_mul,sub_mul] at h ⊢
  · rw [← sub_eq_iff_eq_add'.mpr h]; abel
  · rw [← sub_eq_iff_eq_add'.mpr h]; abel

theorem central {R : Type} [Ring R] (p : R⟦X⟧) (n : ℕ) :
    Commute ((1-X)^n) p := by
  exact ((Commute.one_left p).sub_left (commute_X p).symm).pow_left n

private theorem scale (hd : 0 < d) (n : ℕ) :
    G d n true = (1-X)^(n+1) * G d n false := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have a := balance hd n true
    have b := balance hd n false
    simp only [ite_true, Bool.false_eq_true,ite_false,one_mul] at a b
    rw [pow_succ, mul_assoc,b,a]
    rcases n with _|_|m
    · simp [lowA,lowZ _ _ 0 (by decide)]
    · simp only [liftA,lowZ _ _ 1 (by decide),mul_zero,sub_zero,Nat.succ_ne_zero,
        ite_false,zero_add]
      change C _ * G d 0 true = _
      rw [ih 0 (by decide), ← (central (C (A d)) 1).left_comm]
      rfl
    · simp only [liftA,liftZ,Nat.succ_ne_zero,ite_false,zero_add,mul_sub]
      change C _ * G d (m+1) true - (1-X) * (C _ * G d m true) = _
      rw [ih (m+1) (by omega),ih m (by omega), ← (central (C (A d)) (m+2)).left_comm,
        ← (central (C (E d)) (m+1)).left_comm,← mul_assoc (1-X),← pow_succ']
      rfl

def P (d : ℕ) (s : Bool) : (Mat d)⟦X⟧ :=
  (1-Z d) * M d + (if s then 1 else -1)

private theorem identity (hd : 0 < d) (n : ℕ) :
    mix (n+2) true (P d true) = (1-X)^(n+2) * mix (n+2) false (P d false) := by
  simp only [P,ite_true,Bool.false_eq_true,ite_false,← sub_eq_add_neg,sub_mul,
    one_mul,add,sub,one,T,W,Nat.succ_ne_zero,zero_add,liftZ]
  change G d (n+2) true - C _ * G d n true + X * (C _ * G d n true) =
    (1-X)^(n+2) * (G d (n+2) false - C _ * G d n false - X * G d (n+2) false)
  rw [scale hd,scale hd]
  simp_rw [← (central (C (E d)) (n+1)).left_comm]
  rw [show ∀ x y : (Mat d)⟦X⟧, x - y + X*y = x - (1-X)*y by intros; noncomm_ring,
    show ∀ x y : (Mat d)⟦X⟧, x - y - X*x = (1-X)*x - y by intros; noncomm_ring,
    mul_sub ((1-X)^(n+2)), ← mul_assoc (1-X), ← pow_succ', ← mul_assoc _ (1-X), ← pow_succ]


/-- Twisted trace pairs a height with the reflected height at the cut. -/
def twist (p : Mat d) : ℤ := ∑ i, p i i.rev

def projected (p : (Mat d)⟦X⟧) : ℤ⟦X⟧ := mk fun n => twist (coeff n p)

theorem proj_scale (n : ℕ) (p : (Mat d)⟦X⟧) :
    projected ((1-X)^n * p) = (1-X)^n * projected p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' (1-X : ℤ⟦X⟧),mul_assoc,mul_assoc,← ih,sub_mul,one_mul,
      sub_mul,one_mul]
    apply PowerSeries.ext
    rintro (_|m) <;>
      simp only [projected,coeff_mk,map_sub,coeff_zero_X_mul,sub_zero,coeff_succ_X_mul,
        twist,Matrix.sub_apply,sum_sub_distrib, Matrix.zero_apply,sum_const_zero]

theorem rev_T (s : Bool) (m : ℕ) (i j : Site d) :
    coeff m (T d s) i.rev j.rev = coeff m (T d s) i j := by
  have a (k : ℕ) : coeff k (M d) i.rev j.rev = coeff k (M d) i j := by
    rw [entry,entry]
    simp only [fits,Fin.val_rev]
    split <;> split <;> omega
  have b : inner i.rev ↔ inner i := by simp only [inner,Fin.val_rev]; omega
  cases s
  · simpa only [T,W,Bool.false_eq_true,ite_false,one_mul] using a m
  · rcases m with _|_|m <;>
      simp only [T,W,ite_true,Z,mul_assoc,coeff_zero_X_mul,coeff_succ_X_mul,coeff_C_mul,
        E_mul,b,a,Matrix.zero_apply]

theorem rev_pow (s : Bool) (k m : ℕ) (i j : Site d) :
    coeff m (T d s ^ k) i.rev j.rev = coeff m (T d s ^ k) i j := by
  induction k generalizing m i j with
  | zero =>
    rw [pow_zero, coeff_one]
    split
    · simp [Matrix.one_apply]
    · rfl
  | succ k ih =>
    rw [pow_succ,coeff_mul,Matrix.sum_apply,Matrix.sum_apply]
    apply sum_congr rfl
    intro p _
    rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply,ih,rev_T]

private theorem rotate (s : Bool) (k n : ℕ) (p : (Mat d)⟦X⟧) :
    twist (coeff n (T d s ^ k * p)) = twist (coeff n (p * T d s ^ k)) := by
  simp only [twist,coeff_mul,Matrix.sum_apply,Matrix.mul_apply]
  rw [sum_comm, sum_comm (s := univ) (t := antidiagonal n),← Finset.Nat.sum_antidiagonal_swap]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp Fin.revPerm]
  simp only [Fin.revPerm_apply,Fin.rev_rev,Prod.fst_swap,Prod.snd_swap]
  apply sum_congr rfl
  intro j _
  rw [mul_comm,← rev_pow s k _ j.rev i,Fin.rev_rev]

def F (d n : ℕ) (s : Bool) := projected (mix n s (P d s))

theorem positive_coeff (hd : 0 < d) (n k : ℕ) (s : Bool) :
    coeff (k+1) (F d n s) = twist (coeff n (T d s ^ k * D (T d s))) := by
  rw [DT hd,← mul_assoc,← pow_succ,rotate]
  simp only [F,projected,mix,P,coeff_mk]

theorem zeroth (hd : 0 < d) {n : ℕ} (hn : d ≤ n) (hp : n%2=d%2) (s : Bool) :
    coeff 0 (F d (n+2) s) = 2 := by
  simp only [F,projected,mix,coeff_mk,pow_zero,mul_one,P,sub_mul,one_mul,Z,
    map_add,map_sub,mul_assoc,coeff_succ_X_mul,coeff_C_mul]
  have z : coeff (n+2) (if s then 1 else -1 : (Mat d)⟦X⟧) = 0 := by
    split <;> simp [coeff_one]
  rw [z,add_zero]
  let a : Site d := ⟨0,by omega⟩
  let b : Site d := ⟨d,by omega⟩
  have h (i : Site d) :
      (coeff (n+2) (M d) - E d * coeff n (M d)) i i.rev =
        (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
    rw [Matrix.sub_apply,E_mul,entry,entry]
    simp only [fits,Fin.val_rev,inner,a,b,Fin.ext_iff]
    split_ifs <;> omega
  simp only [twist,h,sum_add_distrib]
  simp

/-- Resolvent identity, with the factor needed for the Ehrhart numerator. -/
theorem transform (hd : 0 < d) {n : ℕ} (hn : 2 ≤ n) :
    F d n true = (1-X)^n * F d n false := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2, by omega⟩
  rw [F,identity hd,proj_scale]; rfl

end SolusStableHypersimplex.Transfer
