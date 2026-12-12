import Conjectures.YiboGaoWeylConvexBalance.Shapes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # The binary recursion counts actual paths

We represent a prefix by the sequence of its states, zero beyond the
prefix. Projection onto the preceding prefix and one bit is an injection
whose image consists of exactly the steps landing within the new walls.
-/

namespace YiboGaoWeylConvexBalance.Path

open Walls Ideals Finset
noncomputable section
open Classical


@[ext] structure Walk (S : Walls) (q : ℕ) where
  atTime : ℕ → ℕ
  start : atTime 0 = 0
  step : ∀ t < q, atTime t ≤ atTime (t+1) ∧ atTime (t+1) ≤ atTime t + 1
  room : ∀ t ≤ q, S.lo t ≤ atTime t ∧ atTime t ≤ S.hi t
  stop : ∀ t, q < t → atTime t = 0

variable {S : Walls} {q : ℕ}

namespace Walk

lemma bound (p : Walk S q) (t : ℕ) : p.atTime t ≤ t := by
  induction t with
  | zero => rw [p.start]
  | succ t ih =>
    by_cases h : t < q
    · have := p.step t h; omega
    · rw [p.stop _ (by omega)]; omega

instance : Fintype (Walk S q) := by
  let f (p : Walk S q) (i : Fin (q+1)) : Fin (q+1) :=
    ⟨p.atTime i,(p.bound _).trans_lt i.isLt⟩
  apply Fintype.ofInjective f
  intro p r h
  ext t
  by_cases ht : t ≤ q
  · exact congrArg Fin.val (congrFun h ⟨t,by omega⟩)
  · rw [p.stop _ (by omega),r.stop _ (by omega)]

def prev (p : Walk S (q+1)) : Walk S q where
  atTime t := if t ≤ q then p.atTime t else 0
  start := by simp [p.start]
  step t ht := by simpa [ht.le,ht] using p.step t (by omega)
  room t ht := by simpa [ht] using p.room t (by omega)
  stop t ht := by simp [ht.not_ge]

lemma prev_time (p : Walk S (q+1)) {t : ℕ} (ht : t ≤ q) :
    p.prev.atTime t = p.atTime t := ite_eq_left ht

def encode (p : Walk S (q+1)) : Walk S q × Bool :=
  (p.prev, decide (p.atTime q < p.atTime (q+1)))

def lastVal (z : Walk S q × Bool) := z.1.atTime q + z.2.toNat

lemma last_encode (p : Walk S (q+1)) : lastVal p.encode = p.atTime (q+1) := by
  simp only [lastVal,encode,prev_time p (le_refl _)]
  have := p.step q (by omega)
  by_cases h : p.atTime q < p.atTime (q+1) <;> simp [h] <;> omega

lemma inj : Function.Injective (encode (S := S) (q := q)) := by
  intro p r h
  have hp : p.prev = r.prev := congrArg Prod.fst h
  ext t
  rcases lt_trichotomy t (q+1) with ht|rfl|ht
  · rw [← prev_time p (show t ≤ q by omega), hp,prev_time _ (by omega)]
  · rw [← last_encode, h,last_encode]
  · rw [p.stop _ ht,r.stop _ ht]

lemma in_range (z : Walk S q × Bool)
    (h : S.lo (q+1) ≤ lastVal z ∧ lastVal z ≤ S.hi (q+1)) : z ∈ Set.range encode := by
  let p : Walk S (q+1) :=
    { atTime := fun t => if t = q+1 then lastVal z else z.1.atTime t
      start := by simp [z.1.start]
      step := by
        intro t ht
        rcases lt_or_eq_of_le (show t ≤ q by omega) with lt|rfl
        · simpa [ht.ne,lt.ne] using z.1.step t lt
        · simp [lastVal]; cases z.2 <;> simp
      room := by
        intro t ht
        split
        · next eq => subst t; exact h
        · exact z.1.room t (by omega)
      stop := by intro t ht; simp [ht.ne',z.1.stop t (by omega)] }
  refine ⟨p,Prod.ext ?_ ?_⟩
  · change p.prev = _
    ext t
    by_cases ht : t ≤ q
    · rw [prev_time _ ht]; simp [p,show t ≠ q+1 by omega]
    · rw [stop _ _ (by omega),stop _ _ (by omega)]
  · simp [encode,p,lastVal]; cases z.2 <;> simp

lemma step_sum (w : Row) (F : Walk S q → ℕ → ℕ)
    (zero : ∀ p, F p 0 = 0) :
    (∑ p : Walk S (q+1), F p.prev (w (p.atTime (q+1)))) =
    ∑ p : Walk S q, (F p (S.clip (q+1) w (p.atTime q)) +
      F p (S.clip (q+1) w (p.atTime q + 1))) := by
  let g (z : Walk S q × Bool) := F z.1 (S.clip (q+1) w (lastVal z))
  trans ∑ z, g z
  · apply Fintype.sum_of_injective encode inj
    · intro z hz
      simp [g,clip,mt (in_range z) hz,zero]
    · intro p
      simp only [g,last_encode,clip,p.room _ (le_refl _),ite_true]; rfl
  · rw [Fintype.sum_prod_type]
    apply Fintype.sum_congr
    intro p
    rw [Fintype.sum_bool,Nat.add_comm]
    simp [g,lastVal]

lemma sum_front (v : S.Valid q) (w : Row) :
    (∑ p : Walk S q, w (p.atTime q)) = S.front q w := by
  induction q generalizing w with
  | zero =>
    let z : Walk S 0 := ⟨fun _ => 0,rfl,by simp,
      by intro t ht; simp [show t = 0 by omega,v.lo_zero,v.hi_zero],by simp⟩
    let _ : Unique (Walk S 0) := ⟨⟨z⟩,fun p => by
      ext t
      cases t with
      | zero => exact p.start
      | succ t => exact p.stop _ (by omega)⟩
    rw [Fintype.sum_unique,front]; rfl
  | succ q ih =>
    have short : S.Valid q := ⟨v.lo_zero,v.hi_zero,
      fun t h => v.step_lo t (by omega),fun t h => v.step_hi t (by omega),
      fun t h l => v.wide t h (by omega)⟩
    rw [front,← ih short]
    exact step_sum w (fun _ n => n) (fun _ => rfl)

lemma sum_cut (v : S.Valid q) (w : Row) {t : ℕ} (ht : t ≤ q) (k : ℕ) :
    (∑ p : Walk S q, if p.atTime t ≤ k then w (p.atTime q) else 0) = S.cut q w t k := by
  have aux (n : ℕ) (hn : t ≤ n) (hn' : n ≤ q) :
      (∑ p : Walk S n, if p.atTime t ≤ k then S.suffix q w n (p.atTime n) else 0)
      = S.cut q w t k := by
    induction n, hn using Nat.le_induction with
    | base =>
      have short : S.Valid t := ⟨v.lo_zero,v.hi_zero,
        fun i h => v.step_lo i (by omega),fun i h => v.step_hi i (by omega),
        fun i h l => v.wide i h (by omega)⟩
      exact sum_front short (fun i => if i ≤ k then S.suffix q w t i else 0)
    | succ n le ih =>
      rw [← ih (by omega)]
      have a := step_sum (S := S) (S.suffix q w (n+1)) (fun p m => if p.atTime t ≤ k then m else 0)
        (by simp)
        (q := n)
      simp only [prev_time _ le] at a
      rw [a]
      apply Fintype.sum_congr
      intro p
      have suf : S.suffix q w n = S.clip n (pascal (S.suffix q w (n+1))) := by
        unfold suffix
        rw [show q-n=q-(n+1)+1 by omega,suffixAux]
      have idclip (i) : S.clip (n+1) (S.suffix q w (n+1)) i = S.suffix q w (n+1) i := by
        unfold suffix; cases q-(n+1) <;> simp only [suffixAux,clip] <;> split_ifs <;> rfl
      rw [suf,idclip,idclip]
      simp only [clip,p.room n (le_refl _),ite_true,pascal]
      split <;> simp
  rw [← aux q ht (le_refl _)]
  apply Fintype.sum_congr
  intro p
  simp [suffix,suffixAux,clip,p.room _ (le_refl _)]

end Walk
end

end YiboGaoWeylConvexBalance.Path
