import Conjectures.YiboGaoWeylConvexBalance.Centroid
import Conjectures.YiboGaoWeylConvexBalance.LightWall

namespace YiboGaoWeylConvexBalance.Cuts

/-! Remaining volume problem. A failure of the stated bounds
would give a specific small-moment wall which cannot admit the
projected cap law, in any positive dimension. -/

open Real Finset Gaps Peaks Caps
noncomputable section
open Classical

def K : ℝ := 2 * exp (7/6)

lemma K_bounds : 6 < K ∧ K < 8 := by
  have g : (7/6 : ℝ) = 1 + 1/6 := by norm_num
  have p := exp_one_gt_d9
  have l := Real.add_one_le_exp (1/6)
  have h := exp_bound_div_one_sub_of_interval (x := 1/6) (by norm_num) (by norm_num)
  rw [K,g,exp_add]
  constructor
  · nlinarith
  · nlinarith [exp_one_lt_three,exp_pos 1]

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def RealCut (cs : CoxeterSystem M W) (C : Finset W) : Prop :=
  ∃ t, cs.IsReflection t ∧ (C.card : ℝ) ≤ K * minority cs (· ∈ C) t

variable (cs : CoxeterSystem M W) {C : Finset W}

lemma six_real (h : AtLeast cs C 6) : RealCut cs C := by
  obtain ⟨t,ht,le⟩ := h
  refine ⟨t,ht,le_trans ?_ (mul_le_mul_of_nonneg_right K_bounds.1.le (Nat.cast_nonneg _))⟩
  exact_mod_cast le

lemma real_eight (h : RealCut cs C) : AtLeast cs C 8 := by
  obtain ⟨t,ht,le⟩ := h
  refine ⟨t,ht,?_⟩
  have := le.trans (mul_le_mul_of_nonneg_right K_bounds.2.le (Nat.cast_nonneg _))
  exact_mod_cast this

variable [Fintype B] {e : ℤ} (m : Model M e)

def Missing (C : Finset W) (a b : ℤ) := ∃ x i,
  Witness m cs C x i a b ∧ ∀ n : ℕ, 0 < n →
    IsEmpty (Slice n ((sector cs C x i).card / (C.card : ℝ))
      ((m.moment cs C x i : ℝ) / (C.card * ((n:ℝ)+1))))

lemma missing (hn : 1 < C.card) (bad : ¬ RealCut cs C)
    {a b : ℤ} (bpos : 0 < b) (le : 6 * a ≤ 7 * b)
    (pick : ∃ x i, Witness m cs C x i a b) : Missing cs m C a b := by
  obtain ⟨x,i,g⟩ := pick
  refine ⟨x,i,g,fun n n0 => ⟨fun P => ?_⟩⟩
  obtain ⟨_,_,_,_,minor,small⟩ := g
  have cpos : 0 < (C.card : ℝ) := by exact_mod_cast (show 0 < C.card by omega)
  have small' : (b:ℝ) * m.moment cs C x i ≤ (a:ℝ) * C.card := by exact_mod_cast small
  have ab : (6:ℝ)*a ≤ 7*b := by exact_mod_cast le
  have bp : 0 < (b:ℝ) := by exact_mod_cast bpos
  have mean : ((n:ℝ)+1) * ((m.moment cs C x i : ℝ) / (C.card * ((n:ℝ)+1))) ≤ 7/6 := by
    have d : 0 < (n:ℝ)+1 := by positivity
    rw [← mul_div_assoc,mul_comm (C.card:ℝ),mul_div_mul_left _ _ d.ne',div_le_iff₀ cpos]
    apply le_of_mul_le_mul_left _ bp
    linarith [mul_le_mul_of_nonneg_right ab cpos.le]
  have area := cap_bound P n0 (by norm_num : (1:ℝ) ≤ 7/6) mean
  have kp : 0 < K := lt_trans (by norm_num) K_bounds.1
  obtain ⟨t,ht,wall⟩ := sector_wall cs C x i
  apply bad
  refine ⟨t,ht,?_⟩
  rw [wall,min_eq_left (by omega)]
  change 1 / K ≤ _ at area
  linarith [(div_le_div_iff₀ kp cpos).mp area]

/-- At the sharper D threshold. -/
theorem typeD_residual [Finite W] {n : ℕ} (sys : CoxeterSystem (forkD n) W)
    {U : Finset W} (cv : Cuts.Convex sys U) (hn : 1 < U.card)
    (bad : ¬RealCut sys U) : Missing sys (modelD n) U 7 6 :=
  missing sys _ hn bad (by decide) (by decide)
    (Gaps.fork sys cv hn (fun h => bad (six_real sys h)))

def Unresolved {n : ℕ} {N : CoxeterMatrix (Fin n)} (g : Model N e) (a b : ℤ) :=
  Finite N.Group ∧ ∃ U : Finset N.Group, Cuts.Convex N.toCoxeterSystem U ∧
    1 < U.card ∧ ¬AtLeast N.toCoxeterSystem U 8 ∧ Missing N.toCoxeterSystem g U a b

private lemma flat {n : ℕ} {N : CoxeterMatrix (Fin n)} (g : Model N 0)
    (h : Bad N 8) : Unresolved g 1 1 := by
  obtain ⟨fin,U,cv,hn,bad⟩ := h
  have low : ¬RealCut N.toCoxeterSystem U := fun p => bad (real_eight _ p)
  exact ⟨fin,U,cv,hn,bad,missing _ g hn low (by decide) (by decide)
    (plain g _ cv hn (fun t => low (six_real _ t)) rfl)⟩

omit [Fintype B] in
theorem uniform_residual [Finite W] (cv : Cuts.Convex cs C) (hn : 1 < C.card)
    (bad : ¬AtLeast cs C 8) :
    (∃ n, 9 ≤ n ∧ Unresolved (modelA n) 1 1) ∨
    (∃ n, 9 ≤ n ∧ Unresolved (modelB n) 1 1) ∨
    (∃ n, 8 ≤ n ∧ Unresolved (modelD n) 7 6) := by
  rcases obstruction cs cv hn bad with ⟨n,k,h⟩|⟨n,k,h⟩|⟨n,k,fin,U,u,r,f⟩
  · exact .inl ⟨n,k,flat _ h⟩
  · exact .inr (.inl ⟨n,k,flat _ h⟩)
  · exact .inr (.inr ⟨n,k,fin,U,u,r,f,typeD_residual _ u r (fun l => f (real_eight _ l))⟩)

end

end YiboGaoWeylConvexBalance.Cuts
