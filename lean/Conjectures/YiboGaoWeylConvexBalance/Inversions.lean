import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.Tactic.Group

/-!
# Right inversions in the presented Coxeter system

We supply the converse to Mathlib's `isRightInversion_of_mem_rightInvSeq`.
Conjugate a marked reflection, reversing its sign whenever the generator
equals its current value. The relator of length 2m tests twice against
the same list of m reflections. Thus this really is an action of W;
neither the exchange condition nor a root system is assumed.
-/

namespace YiboGaoWeylConvexBalance.Cuts

open CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

noncomputable section
open Classical

private def step (a : W) : Function.End (W × Bool) :=
  fun p => (a * p.1 * a⁻¹, if p.1 = a then !p.2 else p.2)

private def scan (u a g : W) : ℕ → Bool → Bool
  | 0, b => b
  | k+1, b => if u = a * g^k then !(scan u a g k b) else scan u a g k b

private lemma scan_flip (u a g : W) (k : ℕ) (b : Bool) :
    scan u a g k (!b) = !(scan u a g k b) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [scan, ih]; split <;> rfl

private lemma scan_twice (u a g : W) {m : ℕ} (h : g^m = 1) (b : Bool) :
    scan u a g (2*m) b = b := by
  have shift (k : ℕ) : scan u a g (m+k) b = scan u a g k (scan u a g m b) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← Nat.add_assoc, scan, ih, pow_add, h, one_mul]; simp only [scan]
  rw [two_mul, shift]
  rcases Bool.eq_or_eq_not (scan u a g m b) b with hb|hb
  · rw [hb, hb]
  · rw [hb, scan_flip, hb, Bool.not_not]

private lemma unturn (g u a : W) : g * u * g⁻¹ = a ↔ u = g⁻¹ * a * g := by
  constructor
  · intro h; rw [← h]; group
  · intro h; rw [h]; group

private lemma steps (i j : B) (u : W) (b : Bool) (k : ℕ) :
    ((step (s i) * step (s j)) ^ k : Function.End (W × Bool)) (u,b) =
    ((s i * s j)^k * u * ((s i * s j)^k)⁻¹, scan u (s j) (s i * s j) (2*k) b) := by
  let g := s i * s j
  have flip (n : ℕ) : (g^n)⁻¹ * s j = s j * g^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_inv_rev, mul_assoc, show g⁻¹ * s j = s j * g by simp [g,mul_assoc],
        ← mul_assoc, ih, mul_assoc, ← pow_succ, pow_succ']
  induction k with
  | zero => simp only [pow_zero, one_mul, inv_one, mul_one, Nat.mul_zero]; rfl
  | succ k ih =>
    rw [pow_succ']
    change step (s i) (step (s j) (((step (s i) * step (s j)) ^ k :
      Function.End (W × Bool)) (u,b))) = _
    rw [ih, Nat.mul_succ, scan, scan]
    apply Prod.ext
    · simp only [step, pow_succ' (s i * s j), mul_inv_rev, mul_assoc]
    · have h₁ : g^k * u * (g^k)⁻¹ = s j ↔ u = s j * g^(2*k) := by
        rw [unturn, flip, mul_assoc, two_mul, pow_add]
      have h₂ : s j * (g^k * u * (g^k)⁻¹) * (s j)⁻¹ = s i ↔ u = s j * g^(2*k+1) := by
        rw [unturn, unturn, cs.inv_simple, show s j * s i * s j = s j * g by rw [mul_assoc],
          ← mul_assoc, flip, mul_assoc, mul_assoc, ← pow_succ', ← pow_add]
        rw [show k + (k+1) = 2*k+1 by omega]
      dsimp only [g] at h₁ h₂
      simp only [step,h₁,h₂]

private lemma liftSteps : M.IsLiftable (fun i => step (s i)) := by
  intro i j
  funext ⟨u,b⟩
  rw [steps, scan_twice _ _ _ (cs.simple_mul_simple_pow i j), cs.simple_mul_simple_pow]
  simp only [one_mul, inv_one, mul_one]; rfl

private def act : W →* Function.End (W × Bool) :=
  cs.lift ⟨_, liftSteps cs⟩

private lemma act_mul (x y : W) (p : W × Bool) :
    act cs (x*y) p = act cs x (act cs y p) := by rw [map_mul]; rfl

private lemma act_one (p : W × Bool) : act cs 1 p = p := by rw [map_one]; rfl

private lemma act_simple (i : B) (p : W × Bool) :
    act cs (s i) p = step (s i) p := by rw [act,cs.lift_apply_simple]

private lemma first (w t : W) (b : Bool) :
    (act cs w (t,b)).1 = w * t * w⁻¹ := by
  induction w using cs.simple_induction_left with
  | one => simp [act_one]
  | mul_simple_left w i ih => simp only [act_mul,act_simple,step,ih,mul_inv_rev,mul_assoc]

private lemma second (w t : W) (b : Bool) :
    (act cs w (t,!b)).2 = !(act cs w (t,b)).2 := by
  induction w using cs.simple_induction_left with
  | one => simp [act_one]
  | mul_simple_left w i ih =>
    simp only [act_mul,act_simple,step,ih,first]; split <;> rfl

private lemma on_self {t : W} (ht : cs.IsReflection t) (b : Bool) :
    act cs t (t,b) = (t,!b) := by
  obtain ⟨w,i,rfl⟩ := ht
  let t := w * s i * w⁻¹
  have f : (act cs w⁻¹ (t,b)).1 = s i := by rw [first]; unfold t; group
  have aux : act cs (s i) (act cs w⁻¹ (t,b)) = act cs w⁻¹ (t,!b) := by
    apply Prod.ext
    · rw [act_simple,first]; change s i * _ * _ = _
      rw [f]; simp [t,mul_assoc]
    · simp [act_simple, step, f, second]
  rw [act_mul, act_mul, aux, ← act_mul, mul_inv_cancel, act_one]

private lemma sign_mem {a : List B} (h : cs.IsReduced a) (t : W) :
    (act cs (π a) (t,false)).2 = true ↔ t ∈ cs.rightInvSeq a := by
  induction a with
  | nil => simp [act_one]
  | cons i a ih =>
    have r : cs.IsReduced a := h.drop 1
    have nd := (List.nodup_cons.mp (IsReduced.nodup_rightInvSeq cs h)).1
    simp only [wordProd_cons, act_mul, act_simple, step, first, unturn,
      rightInvSeq,List.mem_cons]
    split
    · next eq =>
      have hn : t ∉ cs.rightInvSeq a := eq.symm ▸ nd
      have no := (ih r).not.mpr hn
      rw [Bool.not_eq_true] at no; rw [no]; simp [eq]
    · next ne => simp [ne,ih r]

private lemma sign_iff (w t : W) :
    (act cs w (t,false)).2 = true ↔ cs.IsRightInversion w t := by
  have forward (x : W) (h : (act cs x (t,false)).2 = true) : cs.IsRightInversion x t := by
    obtain ⟨a,r,rfl⟩ := cs.exists_isReduced x
    exact cs.isRightInversion_of_mem_rightInvSeq r ((sign_mem cs r t).mp h)
  refine ⟨forward w,fun h => ?_⟩
  by_contra hn
  have inv := forward (w*t) (by rw [act_mul,on_self cs h.1,second]; simpa using hn)
  have := inv.2
  rw [mul_assoc,h.1.mul_self,mul_one] at this
  exact (not_lt_of_ge this.le) h.2

theorem rightInvSeq_iff {a : List B} (h : cs.IsReduced a) (t : W) :
    t ∈ cs.rightInvSeq a ↔ cs.IsRightInversion (π a) t :=
  (sign_mem cs h t).symm.trans (sign_iff cs _ _)

/-- Transport cuts by arbitrary right translation, keeping track of
which side contains the translated identity. -/
theorem translate_iff (x y t : W) :
    cs.IsRightInversion (x*y⁻¹) (y*t*y⁻¹) ↔
      ¬ (cs.IsRightInversion x t ↔ cs.IsRightInversion y t) := by
  let u := x*y⁻¹
  have e : act cs x (t,false) = act cs u (y*t*y⁻¹,(act cs y (t,false)).2) := by
    rw [← first cs y t false, Prod.mk.eta, ← act_mul, show u*y = x by simp [u]]
  simp only [← sign_iff, e]
  cases h : (act cs y (t,false)).2 with
  | false => simp [u]
  | true =>
    have hh := second cs u (y*t*y⁻¹) false
    simp only [Bool.not_false] at hh
    rw [hh]; simp [u]

theorem rightInversions_separate {x y : W}
    (h : ∀ t, cs.IsRightInversion x t ↔ cs.IsRightInversion y t) : x = y := by
  by_contra ne
  obtain ⟨i,d⟩ := cs.exists_rightDescent_of_ne_one (show x * y⁻¹ ≠ 1 by
    intro eq
    exact ne (by simpa using congrArg (· * y) eq))
  have f := (translate_iff cs x y (y⁻¹ * s i * y)).mp (by
    simpa [← mul_assoc] using d)
  exact f (h _)

theorem commute_simple {i j : B} (h : M i j = 2) : s i * s j = s j * s i := by
  have p := cs.simple_mul_simple_pow i j
  rw [h,pow_two] at p
  calc
    _ = (s i * s j)⁻¹ := (eq_inv_of_mul_eq_one_left p)
    _ = _ := by simp

end

end YiboGaoWeylConvexBalance.Cuts
