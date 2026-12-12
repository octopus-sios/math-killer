import Conjectures.ManickamMiklosSinghi.BiasDescent

/-! Strict surplus at one quarter, hence all unit fractions below
one third. Two fair coins and a tie-breaking involution suffice. -/

namespace ManickamMiklosSinghi
open Finset Bernoulli Sampling
noncomputable section

namespace Fair
variable {m : ℕ}

def amount (w : Fin m → ℝ) (v : Cube m) := ∑ i,w i * atom (v i)
def ok (w : Fin m → ℝ) (v : Cube m) := ind (1/4 < amount w v)
def fairFlip (v : Cube m) : Cube m := fun i => !(v i)
def toggle (i : Fin m) (v : Cube m) : Cube m :=
  fun j => if i = j then !(v j) else v j

theorem avg_inv (σ : Cube m → Cube m) (hσ : Function.Involutive σ) (f : Cube m → ℝ) :
    E (1/2) (fun v => f (σ v)) = E (1/2) f := by
  let e : Equiv.Perm (Cube m) := ⟨σ,σ,hσ,hσ⟩
  have hc (v : Cube m) : mass (1/2) v = (1/2)^m := by
    simp only [mass,show (1:ℝ)-1/2=1/2 by norm_num,ite_self,prod_const,card_univ,Fintype.card_fin]
  simp only [E,hc,← mul_sum]
  exact congrArg (fun z : ℝ => (1/2)^m*z) (Equiv.sum_comp e f)

theorem fairFlip_avg (f : Cube m → ℝ) :
    E (1/2) (fun v => f v + f (fairFlip v)) = 2*E (1/2) f := by
  rw [E_add,avg_inv fairFlip (by intro v; funext i; simp [fairFlip]),two_mul]

theorem fairFlip_total (w : Fin m → ℝ) (v : Cube m) :
    amount w v + amount w (fairFlip v) = ∑ i,w i := by
  unfold amount
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases h : v i <;> simp [fairFlip,atom,h]

theorem fairFlip_bound (w : Fin m → ℝ) (hv : 1/2 < ∑ i,w i) (v : Cube m) :
    1 ≤ ok w v + ok w (fairFlip v) := by
  unfold ok ind
  split_ifs <;> linarith [fairFlip_total w v]

theorem avg_lt {f g : Cube m → ℝ} (h : ∀ v, f v ≤ g v) (v : Cube m) (hv : f v < g v) :
    E (1/2) f < E (1/2) g := by
  apply sum_lt_sum
  · exact fun a _ => mul_le_mul_of_nonneg_left (h a) (mass_nn (by norm_num) (by norm_num) a)
  · refine ⟨v,mem_univ _,mul_lt_mul_of_pos_left hv ?_⟩
    unfold mass
    apply prod_pos
    intro i _
    split <;> norm_num

theorem half (w : Fin m → ℝ) (hv : 1/2 < ∑ i,w i) :
    1/2 ≤ E (1/2) (ok w) := by
  have h := E_mono (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (fairFlip_bound w hv)
  rw [fairFlip_avg,E_const] at h
  linarith

theorem toggle_diff (w : Fin m → ℝ) (i : Fin m) (hi : 0 < w i) (v : Cube m) :
    amount w v ≠ amount w (toggle i v) := by
  unfold amount
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _
    (fun j => w j * atom (toggle i v j)) (mem_univ i)]
  have he : ∑ j ∈ univ.erase i,w j*atom (toggle i v j) =
      ∑ j ∈ univ.erase i,w j*atom (v j) :=
    sum_congr rfl fun j hj => by simp [toggle,Ne.symm (mem_erase.mp hj).1]
  rw [he]
  cases h : v i <;> simp [toggle,atom,h] <;> linarith

theorem tie (w : Fin m → ℝ) (hv : 1/2 = ∑ i,w i) :
    1/4 ≤ E (1/2) (ok w) := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
    by_contra! h
    linarith [sum_nonpos (s:=univ) (fun i _ => h i)]
  let f := fun v => ok w v + ok w (fairFlip v)
  have hl (v) : 1 ≤ f v + f (toggle i v) := by
    have hh := toggle_diff w i hi v
    unfold f ok ind
    split_ifs <;> rcases lt_or_gt_of_ne hh with h|h <;>
      linarith [fairFlip_total w v,fairFlip_total w (toggle i v)]
  have h := E_mono (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl
  have hf : Function.Involutive (toggle i) := by
    intro v
    funext j
    by_cases h : i = j <;> simp [toggle,h]
  rw [E_add,avg_inv _ hf,E_const] at h
  unfold f at h
  rw [fairFlip_avg] at h
  linarith

theorem crossing (w : Fin m → ℝ) (hw : ∀ i,w i ≤ 1/4) (S : Finset (Fin m))
    (h : 1/4 < ∑ i ∈ S,w i) :
    ∃ T : Finset (Fin m), 1/4 < ∑ i ∈ T,w i ∧ (∑ i ∈ T,w i) ≤ 1/2 := by
  induction S using Finset.induction_on with
  | empty => norm_num at h
  | @insert i S hi ih =>
    rw [sum_insert hi] at h
    rcases lt_or_ge (1/4) (∑ i ∈ S,w i) with h'|h'
    · exact ih h'
    · refine ⟨insert i S,by rw [sum_insert hi]; exact h,?_⟩
      rw [sum_insert hi]
      linarith [hw i]

theorem half_strict (w : Fin m → ℝ) (hw : ∀ i,w i ≤ 1/4) (hs : ∑ i,w i=1) :
    1/2 < E (1/2) (ok w) := by
  obtain ⟨S,h1,h2⟩ := crossing w hw univ (by rw [hs]; norm_num)
  let v : Cube m := fun i => decide (i ∈ S)
  have ha : amount w v = ∑ i ∈ S,w i := by
    simp [amount,v,atom,mul_ite,← sum_filter]
  have hv : 1 < ok w v + ok w (fairFlip v) := by
    have he : 1/4 < amount w (fairFlip v) := by linarith [fairFlip_total w v]
    norm_num [ok,ind,he,ha,h1]
  have h := avg_lt (fairFlip_bound w (by rw [hs]; norm_num)) v hv
  rw [fairFlip_avg,E_const] at h
  linarith

theorem two_fair (f : Cube m → ℝ) :
    E (1/2) (T (1/2) f) = E (1/4) f := by
  induction m with
  | zero =>
    simp only [E_zero_cube,T]
    exact congrArg f (Subsingleton.elim _ _)
  | succ m ih =>
    have h : bar (1/2) (T (1/2) f) = T (1/2) (bar (1/4) f) := by
      funext a
      unfold bar
      simp only [T_cons,Bool.not_true,Bool.not_false]
      unfold T
      rw [E_add,E_mul,E_mul]
      ring
    rw [E_bar _ (T _ _),h,ih,← E_bar]

theorem restrict_fair (w : Fin m → ℝ) (a : Cube m) :
    T (1/2) (ok w) a = E (1/2) (ok (rest w a)) := by
  apply E_congr
  intro v
  have he : amount w (mask a v) = amount (rest w a) v := by
    apply sum_congr rfl
    intro i _
    cases h : a i <;> simp [rest,mask,atom,h]
  simp only [ok,he]

theorem nonneg (w : Fin m → ℝ) : 0 ≤ E (1/2) (ok w) :=
  E_nn (by norm_num) (by norm_num) (fun _ => (ind_bounds _).1)

end Fair

open Fair in
theorem quarter (m : ℕ) : CappedAt m (1/4) := by
  intro w _ hs hw
  let g := T (1/2) (ok w)
  have he (v : Cube m) : g v = E (1/2) (ok (rest w v)) := Fair.restrict_fair w v
  have h (v : Cube m) : 1/2 ≤ g v + g (fairFlip v) := by
    rw [he,he]
    have hc : (∑ i, rest w v i)+(∑ i,rest w (fairFlip v) i)=1 := by
      rw [← hs,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by cases h : v i <;> simp [rest,fairFlip,h]
    rcases lt_trichotomy (1/2) (∑ i, rest w v i) with h1|h1|h1
    · exact (half _ h1).trans (le_add_of_nonneg_right (Fair.nonneg _))
    · have h2 : 1/2 = ∑ i, rest w (fairFlip v) i := by linarith
      linarith [tie _ h1,tie _ h2]
    · have h2 : 1/2 < ∑ i, rest w (fairFlip v) i := by linarith
      exact (half _ h2).trans (le_add_of_nonneg_left (Fair.nonneg _))
  let z : Cube m := fun _ => false
  have hz : (1:ℝ)/2 < g z + g (fairFlip z) := by
    have hu : rest w z=w := by funext i; simp [rest,z]
    rw [he,he,hu]
    exact (half_strict w hw hs).trans_le (le_add_of_nonneg_right (Fair.nonneg _))
  have hl := avg_lt h z hz
  rw [E_const,fairFlip_avg] at hl
  have hg : E (1/2) g = strictExceedance w (1/4) := by
    unfold g
    rw [two_fair,← pr_eq]
    apply E_congr
    intro v
    have hc : amount w v = ∑ i ∈ support v,w i := by
      simp [amount,support,atom,sum_filter,mul_ite]
    simp only [ok,hc,ind,winSet,mem_filter,mem_univ,true_and]
  linarith only [hl,hg]

theorem capped_unit_fractions (m q : ℕ) (hq : 4 ≤ q) : CappedAt m (1/(q:ℝ)) := by
  induction q,hq using Nat.le_induction with
  | base => simpa using quarter m
  | succ q h ih =>
    have hq : (4:ℝ) ≤ q := by exact_mod_cast h
    have h0 : (0:ℝ) < q := by linarith
    have h1 : (1:ℝ)/q ≤ 1 := (div_le_one h0).mpr (by linarith)
    rw [Nat.cast_succ]
    apply Sampling.descend (by positivity) ((div_lt_one (by positivity : 0 < (q:ℝ)+1)).mpr (by linarith))
      (by positivity) h1 _ ih
    field_simp
    <;> ring

end
end ManickamMiklosSinghi
