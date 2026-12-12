import Conjectures.BalancedArrays.U24Turan

/-! Height is a polynomial variable at fixed quota. Use finite differences
directly so that a finite table can certify a sign at all heights. -/
namespace BalancedArrays.U24.Low
noncomputable section
open Finset
open scoped Classical

def delta (f : ℕ → ℝ) (i : ℕ) := f (i+1)-f i

def diff : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0,f => f
  | k+1,f => diff k (delta f)

def Deg (k : ℕ) (f : ℕ → ℝ) := ∀ n, diff (k+1) f n = 0

variable {f g : ℕ → ℝ} {a b : ℕ}

theorem diff_step (k : ℕ) (f : ℕ → ℝ) : diff (k+1) f = delta (diff k f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact ih (delta f)

theorem deg_const (c : ℝ) (k : ℕ) : Deg k (fun _ => c) := by
  have H (k) : ∀ i, diff k (fun _ => 0) i = 0 := by
    induction k with
    | zero => intro i; rfl
    | succ k ih => intro i; rw [diff_step,delta,ih,ih,sub_self]
  intro i
  rw [diff,show delta (fun _ => c) = (fun _ => 0) by ext; simp [delta]]
  exact H k i

theorem Deg.up (hf : Deg a f) (h : a ≤ b) : Deg b f := by
  induction b, h using Nat.le_induction with
  | base => exact hf
  | succ b _ ih =>
    intro i
    rw [diff_step,delta,ih _,ih _,sub_self]

theorem Deg.shift (hf : Deg a f) (k : ℕ) : Deg a (fun i => f (i+k)) := by
  have H (j i) : diff j (fun n => f (n+k)) i = diff j f (i+k) := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      rw [diff_step,diff_step j f,delta,delta,ih,ih,show i+1+k=i+k+1 by omega]
  exact fun i => (H _ _).trans (hf _)

theorem Deg.sub (hf : Deg a f) (hg : Deg a g) : Deg a (fun i => f i - g i) := by
  have H (j i) : diff j (fun n => f n-g n) i = diff j f i - diff j g i := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      rw [diff_step,diff_step j f,diff_step j g,delta,delta,delta,ih,ih]
      ring
  intro i
  rw [H,hf _,hg _,sub_self]

theorem Deg.add (hf : Deg a f) (hg : Deg a g) : Deg a (fun i => f i + g i) := by
  simpa only [zero_sub,sub_neg_eq_add] using hf.sub ((deg_const 0 a).sub hg)

private theorem flat (h : Deg 0 f) (i : ℕ) : f (i+1) = f i := sub_eq_zero.mp (h i)

theorem Deg.mul (hf : Deg a f) (hg : Deg b g) : Deg (a+b) (fun i => f i * g i) := by
  suffices H : ∀ k, ∀ {a b : ℕ} {f g : ℕ → ℝ}, Deg a f → Deg b g → a+b=k → Deg k (fun i => f i*g i) from H _ hf hg rfl
  clear hf hg
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b f g hf hg hk
    cases k with
    | zero =>
      obtain ⟨rfl,rfl⟩ : a=0 ∧ b=0 := by omega
      intro i
      exact sub_eq_zero.mpr (congrArg₂ (· * ·) (flat hf i) (flat hg i))
    | succ k =>
      have H : delta (fun i => f i*g i) =
          fun i => delta f i * g (i+1) + f i * delta g i := by
        ext i; simp only [delta];ring
      change Deg k (delta (fun i => f i * g i))
      rw [H]
      apply Deg.add
      · cases a with
        | zero =>
          simp only [delta,flat hf,sub_self,zero_mul]
          exact deg_const _ _
        | succ a => exact ih _ (by omega : a+b < k+1) (a:=a) (f:=delta f) hf (hg.shift 1) rfl |>.up (by omega)
      cases b with
      | zero =>
        simp only [delta,flat hg,sub_self,mul_zero]
        exact deg_const _ _
      | succ b => exact ih _ (by omega : a+b < k+1) (b:=b) (g:=delta g) hf hg rfl |>.up (by omega)

theorem Deg.pow (hf : Deg a f) (k : ℕ) : Deg (a*k) (fun i => f i ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact deg_const _ _
  | succ k ih => simp only [pow_succ,Nat.mul_succ]; exact ih.mul hf

theorem deg_sum {ι : Type} (s : Finset ι) (G : ι → ℕ → ℝ) (a : ℕ)
    (h : ∀ j ∈ s, Deg a (G j)) : Deg a (fun i => ∑ j ∈ s, G j i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact deg_const _ _
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j (by simp)).add (ih (fun k hk => h k (by simp [hk])))

def cnt (v : V) (n : ℕ) := (C n 2 v : ℝ)

private theorem remove (v : V) (n : ℕ) :
    delta (cnt v) n =
      ∑ s ∈ univ.erase (fun _ : Fin 4 => false),
        (if weight s ≤ 2 then cnt (v-bits s) n else 0) := by
  have h := mark_remove n 2 v (fun _ => 1)
  have he : markRow 2 v (0 : Fin (n+1)) (fun _ => 1) = C (n+1) 2 v := by
    simp [C,markRow]
  rw [he] at h
  simp only [one_mul] at h
  have H : cnt v (n+1) = ∑ s : Row 4, if weight s ≤ 2 then cnt (v-bits s) n else 0 := by
    unfold cnt
    exact_mod_cast h
  let z : Row 4 := fun _ => false
  have hz : bits z = 0 := by ext; simp [z,bits,bit]
  rw [delta,H,← add_sum_erase _ _ (mem_univ z)]
  have h0 : weight z ≤ 2 := by rw [weight,hz];simp
  rw [ite_eq_left h0,hz,sub_zero]
  unfold z;ring

theorem cnt_deg (v : V) (a : ℕ) (ha : ∑ j, v j ≤ (a:ℤ)) : Deg a (cnt v) := by
  have bad (w : V) (h : ∑ j, w j < 0) : cnt w = fun _ => 0 := by
    ext n
    have H : C n 2 w = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hp
      exact h.not_ge (sum_nonneg fun j _ => ((C_pos.mp hp).1 j).1)
    simp [cnt,H]
  have hw (v : V) (s : Row 4) (hs : s ∈ univ.erase (fun _ : Fin 4 => false)) :
      ∑ j, (v-bits s) j < ∑ j, v j := by
    simp only [Pi.sub_apply,sum_sub_distrib,sub_lt_self_iff]
    apply sum_pos' (fun i _ => (bit_bounds _).1)
    have hne := (mem_erase.mp hs).1
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    refine ⟨j,mem_univ _,?_⟩
    change s j ≠ false at hj
    cases he : s j <;> simp [he,bit] at hj ⊢
  induction a generalizing v with
  | zero =>
    intro n
    change delta (cnt v) n = 0
    rw [remove]
    apply sum_eq_zero
    intro s hs
    have := hw v s hs
    simp [bad _ (by omega : ∑ j, (v-bits s) j < 0)]
  | succ a ih =>
    change Deg a (delta (cnt v))
    rw [show delta (cnt v) = _ from funext (remove v)]
    apply deg_sum _ (fun s i => if weight s ≤ 2 then cnt (v-bits s) i else 0)
    intro s hs
    by_cases h : weight s ≤ 2
    · simp only [h,↓reduceIte]
      apply ih
      · have := hw v s hs;omega
    simp only [h,↓reduceIte]
    exact deg_const _ _

theorem entry_deg (k : ℕ) : Deg (4*k) (fun n => (BalancedArrays.a n 4 2 k:ℝ)) := by
  apply cnt_deg (fun _ => (k:ℤ))
  simp

end
end BalancedArrays.U24.Low
