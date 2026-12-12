import Conjectures.Schrijver.Fields

namespace SchrijverEulerianOrientations.Mix
open Five Finset
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
variable {a b : ℕ} {s t : Rec}

def Row (a b : ℕ) (s t : Rec) :=
  dot (target s.high a b t) (source a s) ≤ limit a b

theorem dots (a b : ℕ) (s t : Rec) :
    ∑ x, rho a s x * child (tag x) b t x ^ a =
      dot (target s.high a b t) (source a s) := by
  obtain ⟨h,q,p⟩ := s
  have hh (n) : ceil 0 n = 0 := by
    cases n
    · rfl
    simp [ceil,Nat.div_eq_of_lt]
  cases h <;> simp [Fintype.sum_sum_type,tag,Color,F,Fin.sum_univ_succ,rho,source,
    target,dot,vector,val,hh,Nat.add_assoc,Nat.mul_comm]

noncomputable section

theorem up_source (hs : valid a s) (h : Safe a s) (x : C) :
    (val s x:ℝ)*T * (units (tag x):ℝ)^a ≤ (rho a s x:ℝ) * price a s := by
  by_cases hh : tag x = s.high
  · rw [hh]
    have h1 : (val s x:ℝ)*S*T * (units s.high:ℝ)^a ≤ (rho a s x:ℝ)*lo a s :=
      by exact_mod_cast (h.2 x).1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (bounds hs).1 (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<S by norm_num [S])
    linarith
  have he : val s x = 0 := by cases x <;> cases he : s.high <;> simp_all [tag,val,he]
  simp [rho,he]
  exact mul_nonneg (Nat.cast_nonneg _) (nn _ _)

theorem up_child (ht : valid b t) (hp : 0 < b) (h : Safe b t) (x : C) :
    (T:ℝ)*price (b-1) (step t x) ≤
      (child (tag x) b t x:ℝ) * (units (tag x) * price b t) := by
  have h1 : (T:ℝ)*up (b-1) (step t x) ≤
      (child (tag x) b t x:ℝ) * (units (tag x) * (lo b t:ℝ)) :=
    by
      have hc := (h.2 x).2.1
      rw [nextUp_eq] at hc
      exact_mod_cast hc
  have h2 := (mul_le_mul_of_nonneg_left (bounds (down ht hp x)).2 (Nat.cast_nonneg T)).trans
    (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bounds ht).1
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<S by norm_num [S])
  linarith

theorem lim_cast (a b) : (limit a b:ℝ) ≤ (T:ℝ)^(a+1)*((gain a b:ℝ)/1000)^a := by
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),pow_succ]
  have h : (limit a b:ℝ)*1000^a ≤ (T * (gain a b:ℝ))^a*T := by
    exact_mod_cast Nat.div_mul_le_self ((T * gain a b)^a * T) (1000^a)
  rw [mul_pow] at h; linarith

theorem sum_bound (hs : valid a s) (ht : valid b t) (hp : 0 < b)
    (hu : Safe a s) (hv : Safe b t) (h : Row a b s t) :
    ∑ x, (val s x:ℝ) * price (b-1) (step t x) ^ a ≤
      price a s * (((gain a b:ℝ)/1000) * price b t)^a := by
  have hw (x : C) : (T:ℝ)^(a+1)*((val s x:ℝ)*price (b-1) (step t x)^a) ≤
      ((rho a s x:ℝ)*(child (tag x) b t x:ℝ)^a)*(price a s*price b t^a) := by
    have hn := nn (b-1) (step t x)
    have hq := nn a s
    have hc := mul_le_mul (up_source hs hu x)
      (pow_le_pow_left₀ (by positivity) (up_child ht hp hv x) a)
      (by positivity) (by positivity)
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<(units (tag x):ℝ)^a by
      unfold units D; split <;> positivity)
    convert hc using 1 <;> ring
  have hn := mul_nonneg (nn a s) (pow_nonneg (nn b t) a)
  have hl : ∑ x, (rho a s x:ℝ)*(child (tag x) b t x:ℝ)^a ≤ (limit a b:ℝ) := by
    exact_mod_cast (dots a b s t).le.trans h
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(T:ℝ)^(a+1) by unfold T; positivity)
  rw [mul_sum]
  have hh := sum_le_sum (s := univ) (fun x _ => hw x)
  rw [← sum_mul] at hh
  apply (hh.trans (mul_le_mul_of_nonneg_right (hl.trans (lim_cast a b)) hn)).trans
  exact le_of_eq (by ring)
end
end SchrijverEulerianOrientations.Mix
