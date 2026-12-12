import Conjectures.RamseyMultiplicityTensor.Formula
import Mathlib.Analysis.SpecificLimits.Basic

/-! The limiting weighted multiplicity. We order the four distinct vertices
(the same factor 4! in numerator and denominator). For fixed vertices the
six edge indicators are independent, even when block labels repeat. -/
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset

open Filter Topology
variable {G D : Type} [Fintype G] [AddCommGroup G] [Fintype D]

def Valid (p : G → ℝ) : Prop := Sym p ∧ ∀ x, 0 ≤ p x ∧ p x ≤ 1

def av4 (f : D → D → D → D → ℝ) := A fun a => A fun b => A fun c => A (f a b c)

def mono (p : G → ℝ) (a b c d : G) :=
  p (b-a) * p (c-a) * p (d-a) * p (b-c) * p (b-d) * p (c-d)

def chance (p : G → ℝ) (a b c d : G) :=
  mono p a b c d + mono (fun x => 1-p x) a b c d

def distinct [DecidableEq D] (a b c d : D) : ℝ :=
  if a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d then 0 else 1

def sample [DecidableEq G] (p : G → ℝ) (k : ℕ) (a b c d : G × Fin k) :=
  distinct a b c d * chance p a.1 b.1 c.1 d.1

/-- Expected fraction of monochromatic K₄ in the balanced independent blow-up. -/
def expected [DecidableEq G] (p : G → ℝ) (k : ℕ) :=
  av4 (sample p k) / av4 (distinct (D:=G × Fin k))

theorem Amono {f g : D → ℝ} (h : ∀ i, f i ≤ g i) : A f ≤ A g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem liftMono [Nonempty D] (p : G → ℝ) :
    av4 (fun a b c d : G × D => mono p a.1 b.1 c.1 d.1) = K p p p p p p := by
  unfold av4 mono K
  rw [prodA]
  simp only [prodA, Ac]
  conv_rhs => rw [← Ac (G:=G) (A fun x => A fun y => A fun z =>
    p x * p y * p z * p (x-y) * p (x-z) * p (y-z))]
  apply Acongr; intro a
  conv_lhs =>
    rw [← shift a]
    arg 1; ext b; rw [← shift a]
    arg 1; ext c; rw [← shift a]
  simp

theorem liftChance [Nonempty D] (p : G → ℝ) :
    av4 (fun a b c d : G × D => chance p a.1 b.1 c.1 d.1) = rooted p := by
  unfold av4 chance
  simp only [Aadd]
  exact congrArg₂ (· + ·) (liftMono (D:=D) p) (liftMono (D:=D) _)

omit [Fintype G] in
private theorem prob (p : G → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (a b c d : G) :
    0 ≤ mono p a b c d ∧ mono p a b c d ≤ 1 := by
  unfold mono
  constructor
  · repeat' first | exact (hp _).1 | apply mul_nonneg
  · have step {u v : ℝ} (hu : u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) : u*v ≤ 1 :=
      (mul_le_of_le_one_left hv.1 hu).trans hv.2
    repeat' first | exact (hp _).2 | apply step _ (hp _)

private theorem between (p : G → ℝ) (hp : Valid p) (a b c d : G) :
    0 ≤ chance p a b c d ∧ chance p a b c d ≤ 2 := by
  have r := prob p hp.2 a b c d
  have b' := prob (fun x => 1-p x) (by intro x; constructor <;> linarith [hp.2 x]) a b c d
  unfold chance; constructor <;> linarith

variable [DecidableEq D]

def hit4 (a b : D) : ℝ := if a=b then 1 else 0
theorem hitA (a : D) : A (hit4 a) = 1 / Fintype.card D := by simp [A, hit4]

theorem collision [Nonempty D] (f : D → D → D → D → ℝ)
    (h : ∀ a b c d, 0 ≤ f a b c d ∧ f a b c d ≤ 2) :
    0 ≤ av4 f - av4 (fun a b c d => distinct a b c d * f a b c d) ∧
    av4 f - av4 (fun a b c d => distinct a b c d * f a b c d) ≤ 12 / Fintype.card D := by
  have sub (f g : D → ℝ) : A f - A g = A (fun x => f x - g x) := by
    simp [A, sum_sub_distrib, sub_div]
  unfold av4
  simp only [sub]
  constructor
  · conv_lhs => rw [← Ac (G:=D) 0]
    apply Amono; intro a; rw [← Ac (G:=D) 0]
    apply Amono; intro b; rw [← Ac (G:=D) 0]
    apply Amono; intro c; rw [← Ac (G:=D) 0]
    apply Amono; intro d
    unfold distinct; split <;> simp [(h a b c d).1]
  · let g := fun a b c d : D =>
      2 * (hit4 a b + hit4 a c + hit4 a d + hit4 b c + hit4 b d + hit4 c d)
    have hg : av4 g = 12 / Fintype.card D := by
      unfold av4 g
      simp only [Amul, Aadd, Ac, hitA]; ring
    rw [← hg]; unfold av4
    apply Amono; intro a; apply Amono; intro b; apply Amono; intro c; apply Amono; intro d
    have hh (x y : D) : 0 ≤ hit4 x y := by unfold hit4; split <;> norm_num
    have ht (x y : D) (e : x = y) : hit4 x y = 1 := by simp [hit4,e]
    unfold g distinct
    have := h a b c d
    split
    · next e =>
        rcases e with e|e|e|e|e|e <;> linarith [ht _ _ e, hh a b, hh a c, hh a d, hh b c, hh b d, hh c d]
    · linarith [hh a b, hh a c, hh a d, hh b c, hh b d, hh c d]

variable [DecidableEq G]

theorem limit (p : G → ℝ) (hp : Valid p) :
    Tendsto (expected p) atTop (𝓝 (rooted p)) := by
  have err : Tendsto (fun k : ℕ => 12 / (Fintype.card (G × Fin k) : ℝ)) atTop (𝓝 0) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← div_div]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have close (f : ℕ → ℝ) (r : ℝ) (h : ∀ᶠ k in atTop,
      0 ≤ r - f k ∧ r - f k ≤ 12 / (Fintype.card (G × Fin k) : ℝ)) :
      Tendsto f atTop (𝓝 r) := by
    have t : Tendsto (fun k => r - f k) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds err
        (h.mono fun _ hk => hk.1) (h.mono fun _ hk => hk.2)
    simpa using (tendsto_const_nhds (x:=r)).sub t
  have num : Tendsto (fun k => av4 (sample p k)) atTop (𝓝 (rooted p)) := by
    apply close
    filter_upwards [eventually_gt_atTop 0] with k hk
    let : NeZero k := ⟨hk.ne'⟩
    rw [← liftChance (D:=Fin k)]
    exact collision _ (fun a b c d => between p hp _ _ _ _)
  have den : Tendsto (fun k => av4 (distinct (D:=G × Fin k))) atTop (𝓝 1) := by
    apply close
    filter_upwards [eventually_gt_atTop 0] with k hk
    let : NeZero k := ⟨hk.ne'⟩
    simpa only [av4, Ac, mul_one] using
      collision (fun _ _ _ _ : G × Fin k => 1) (by intros; norm_num)
  have t := num.div den one_ne_zero
  rw [div_one] at t
  exact t

end RamseyTensor
