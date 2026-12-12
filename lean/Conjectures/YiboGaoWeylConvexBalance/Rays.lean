import Conjectures.YiboGaoWeylConvexBalance.Budget

namespace YiboGaoWeylConvexBalance.Diagram

/-! Each edge from a vertex of maximum weight starts a string.
The bound at each step from the tip back to the centre is the
continued fraction 2 - 1/(2 - ...). -/

noncomputable section
open Finset
variable {B : Type} {M : CoxeterMatrix B}

structure Ray (q : Budget M) (r : B) where
  n : ℕ
  f : ℕ → B
  zero : f 0 = r
  step : ∀ i, i < n → Adj M (f i) (f (i+1)) ∧ q.x (f (i+1)) ≤ q.x (f i)
  simple : ∀ i, i+1 < n → M (f (i+1)) (f (i+2)) = 3
  loose : ∀ i, i+1 < n → f (i+2) ≠ f i
  full : ∀ i, i < n → ∀ z, Adj M (f (i+1)) z →
    z = f i ∨ (i+1 < n ∧ z = f (i+2))
  price : 0 < n → n * q.fee (f 1) r < (n + 1 : ℝ) * q.x (f 1)

namespace Ray
variable {q : Budget M} {r : B}

def empty (q : Budget M) (r : B) : Ray q r :=
  ⟨0,fun _ => r,rfl,by simp,by simp,by simp,by simp,by simp⟩

private def push {s : B} (a : Ray q s) (h : Adj M r s) (l : q.x s ≤ q.x r)
    (avoid : 0 < a.n → a.f 1 ≠ r)
    (start : ∀ z, Adj M s z → z ≠ r → a.n = 0 → False) : Ray q r where
  n := a.n+1
  f := fun i => Nat.casesOn i r a.f
  zero := rfl
  step
    | 0, _ => by change Adj M r (a.f 0) ∧ q.x (a.f 0) ≤ q.x r; rw [a.zero]; exact ⟨h,l⟩
    | i+1, hi => a.step i (by omega)
  simple
    | 0, hi => by
      change M (a.f 0) (a.f 1) = 3
      have g := a.step 0 (by omega)
      have hd : q.x (a.f 0) ≤ q.fee (a.f 0) r := by rw [a.zero]; exact l.trans (q.base h.symm)
      exact (q.forward hd g.1 (avoid (by omega))).1
    | i+1, hi => a.simple i (by omega)
  loose
    | 0, hi => avoid (by omega)
    | i+1, hi => a.loose i (by omega)
  full
    | 0, hi, z, hz => by
      change Adj M (a.f 0) z at hz
      rw [a.zero] at hz
      by_cases e : z = r
      · exact .inl e
      have hn : 0 < a.n := by
        by_contra! no
        exact False.elim (start z hz e (by omega))
      have g := (a.step 0 hn).1
      rw [a.zero] at g
      exact .inr ⟨by omega,q.unique (l.trans (q.base h.symm)) hz g e (avoid hn)⟩
    | i+1, hi, z, hz => by
      rcases a.full i (by omega) z hz with e|⟨g,e⟩
      · exact .inl e
      · exact .inr ⟨by omega,e⟩
  price := by
    intro _
    change (↑(a.n+1 : ℕ) : ℝ) * q.fee (a.f 0) r < ((↑(a.n+1 : ℕ) : ℝ) + 1) * q.x (a.f 0)
    rw [a.zero,Nat.cast_add,Nat.cast_one]
    by_cases hn : 0 < a.n
    · have h1 := (a.step 0 hn).1
      rw [a.zero] at h1
      have p := a.price hn
      have o := q.pair s (avoid hn)
      have t := mul_lt_mul_of_pos_left o (show 0 < (a.n : ℝ) + 1 by positivity)
      have b := mul_le_mul_of_nonneg_left (q.base h1)
        (show 0 ≤ (a.n : ℝ) + 1 by positivity)
      have d := mul_le_mul_of_nonneg_left (q.base h1.symm) (Nat.cast_nonneg (α := ℝ) a.n)
      linarith
    rw [show a.n = 0 by omega,Nat.cast_zero]
    linarith [q.single s r]

lemma exist_ray [Fintype B] {s : B} (h : Adj M r s) (le : q.x s ≤ q.x r) :
    ∃ a : Ray q r, 0 < a.n ∧ a.f 1 = s := by
  classical
  let small (u : B) := univ.filter fun z => q.x z < q.x u
  induction he : (small s).card using Nat.strong_induction_on generalizing s r with
  | h n ih =>
    by_cases has : ∃ t, Adj M s t ∧ t ≠ r
    · obtain ⟨t,g,ne⟩ := has
      have lt := (q.forward (le.trans (q.base h.symm)) g ne).2
      have dec : (small t).card < n := by
        rw [← he]
        apply card_lt_card
        refine ⟨fun z hz => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hz).2).trans lt⟩,?_⟩
        intro sub
        exact lt_irrefl _ (mem_filter.mp (sub (show t ∈ small s from
          mem_filter.mpr ⟨mem_univ _,lt⟩))).2
      obtain ⟨a,p,f⟩ := ih _ dec g lt.le rfl
      exact ⟨push a h le (by simp [f,ne]) (fun _ _ _ _ => by omega),by simp [push],a.zero⟩
    · exact ⟨push (empty q s) h le (by simp [empty])
        (fun z hz e _ => has ⟨z,hz,e⟩),by simp [push],rfl⟩

variable (a : Ray q r)

lemma up {i : ℕ} (hi : i < a.n) : q.x (a.f (i+1)) ≤ q.fee (a.f (i+1)) (a.f i) :=
  (a.step _ hi).2.trans (q.base (a.step _ hi).1.symm)

lemma below {i : ℕ} (hi : i < a.n) : a.f (i+1) ≠ r ∧ q.x (a.f (i+1)) ≤ q.x r := by
  induction i with
  | zero =>
    have g := a.step 0 hi
    rw [a.zero] at g
    exact ⟨Ne.symm g.1.1,g.2⟩
  | succ i ih =>
    have g := a.step (i+1) hi
    have ne : a.f (i+2) ≠ a.f i := by
      exact a.loose i hi
    have lt := (q.forward (a.up (by omega : i < a.n)) g.1 ne).2.trans_le (ih (by omega)).2
    exact ⟨fun e => lt.ne (congrArg q.x e),lt.le⟩

lemma cost (p : 0 < a.n) :
    (a.n : ℝ) * (bond (M r (a.f 1)) ^ 2) * q.x r <
      (a.n+1 : ℝ) * q.fee r (a.f 1) := by
  have g := (a.step 0 p).1
  rw [a.zero] at g
  have H := mul_lt_mul_of_pos_left (a.price p) (zero_lt_one.trans_le g.one)
  have he : bond (M r (a.f 1)) = c M r (a.f 1) := by
    rw [c,if_neg (M.off_diagonal _ _ g.1)]
  rw [he]
  unfold Budget.fee at *
  rw [c_symm M (a.f 1) r] at H
  linarith

end Ray
end

end YiboGaoWeylConvexBalance.Diagram
