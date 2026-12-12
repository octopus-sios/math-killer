import Conjectures.StanleyJackPieri

/-!
# Reduction of the near-column scalar product

The endpoints can now both be arbitrary diagrams. The input of size
r+2 is the near column determined by the power-coordinate Gram
criterion. The other input and output are the triangular integral
vectors constructed in the row model.
-/

namespace StanleyJackNearPieri.Power
open Finset Nat.Partition
variable {R : Type*} [Field R] [CharZero R] {n m : ℕ}

def observe (F : Sym R n) (h : Cycles → R) := ∑ p, F p * h p.parts

omit [CharZero R] in
theorem observe_mul (F : Sym R n) (G : Sym R m) (h : Cycles → R) :
    observe (mul F G) h = ∑ p, F p * observe G (fun t => h (p.parts + t)) := by
  have he := test_mul F G (fun p => h p.parts)
  unfold observe
  rw [show (∑ p, mul F G p * h p.parts) = _ from he]
  exact sum_congr rfl fun p _ => by
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by simp [join,mul_assoc]

omit [CharZero R] in
theorem observe_one (F : Sym R n) (h : Cycles → R) :
    observe (timesOne F) h = observe F (fun t => h (1 ::ₘ t)) := by
  let f (p : Nat.Partition (n+1)) := timesOne F p * h p.parts
  let has (p : Nat.Partition (n+1)) := 1 ∈ p.parts
  have ho : (∑ p : {p : Nat.Partition (n+1) // ¬has p}, f p) = 0 := by
    refine sum_eq_zero fun p _ => ?_
    have ht : 1 ∉ p.val.parts := p.property
    simp [f,timesOne,ht]
  change ∑ p, f p = _
  rw [← Fintype.sum_subtype_add_sum_subtype has f, ho, add_zero]
  let e := partitionWithPartEquiv (a := 1) (by decide) (Nat.succ_pos n)
  rw [← Equiv.sum_comp e.symm (fun p => f p.val)]
  refine sum_congr rfl fun q _ => ?_
  have hq : timesOne F (e.symm q).val = F q := by
    rw [timesOne, dite_eq_left (e.symm q).property]
    exact congrArg F (e.apply_symm_apply q)
  unfold f
  rw [hq]
  rfl

omit [CharZero R] in
theorem observe_eq (F G : Sym R n) (h : ∀ t, observe F t = observe G t) : F=G := by
  funext p
  let t (r : Cycles) : R := if r=p.parts then 1 else 0
  have hh (H : Sym R n) : observe H t = H p := by
    unfold observe
    rw [sum_eq_single p]
    · simp [t]
    · intro q _ hn
      simp [t,show q.parts ≠ p.parts from fun he => hn (Nat.Partition.ext he)]
    · simp
  rw [← hh F, ← hh G,h]

theorem observe_cut (i n k : ℕ) (he : i+n=k) (g h : Cycles → R) :
    observe (encode k (cut i g)) h =
      ∑ p, elem R i p * observe (encode n g) (fun t => h (p.parts+t)) := by
  subst k
  rw [encode_cut,observe_mul]

theorem second_mul (r n : ℕ) (g : Cycles → R) :
    mul (second R r) (encode n g) = encode (r+2+n) (cut 1 (cut (r+1) g)) := by
  apply observe_eq
  intro t
  rw [observe_mul,observe_cut 1 (r+1+n) _ (by omega)]
  have he : (∑ p, elem R 1 p * observe (encode (r+1+n) (cut (r+1) g))
      (fun s => t (p.parts+s))) =
      observe (encode (r+1+n) (cut (r+1) g)) (fun s => t (1 ::ₘ s)) := by
    simp [elem,z,Multiset.singleton_add]
  rw [he, observe_cut (r+1) n _ rfl]
  have hx := observe_one (elem R (r+1))
    (fun s => observe (encode n g) (fun u => t (s+u)))
  unfold second
  simp only [observe,Multiset.cons_add] at hx ⊢
  exact hx

omit [CharZero R] in
theorem mixed_product (a b c : R) (F G : Sym R n) (H : Sym R m) :
    mul (fun p => a*F p+b*G p) (fun p => c*H p) =
      fun p => (a*c)*mul F H p + (b*c)*mul G H p := by
  funext t
  unfold mul
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun q _ => by split <;> ring

end StanleyJackNearPieri.Power

namespace StanleyJackNearPieri.Exchange
open Finset Power
open scoped Classical
noncomputable section
variable {N : ℕ}

def strip (p q : Rows N) (i : ℕ) : Q :=
  ∑ s : Finset (Fin N), if s.card=i ∧ addBoxes p s=q then U p s else 0

def two (p q : Rows N) (i : ℕ) : Q :=
  ∑ s : Finset (Fin N), if s.card=1 ∧ addBoxes (removeBoxes q s) s=q ∧
    Monotone (removeBoxes q s) then
      strip p (removeBoxes q s) i * U (removeBoxes q s) s else 0

theorem single_coeff {p q : Rows N} (hp : Monotone p) (hq : Monotone q)
    (i : ℕ) (he : boxes q = i+boxes p) :
    dn i (diagram p) q = monicNorm q * strip p q i := by
  rw [pivot_step hp (represents p hp).2.2 i hq he,strip,mul_sum]
  exact sum_congr rfl fun s _ => by split <;> simp

theorem two_coeff {p q : Rows N} (hp : Monotone p) (hq : Monotone q)
    (i : ℕ) (he : boxes q = i+1+boxes p) :
    dn 1 (dn i (diagram p)) q = monicNorm q * two p q i := by
  unfold dn two
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  change (if s.card=1 then D q s * dn i (diagram p) (removeBoxes q s) else 0) = _
  by_cases hs : s.card=1 ∧ addBoxes (removeBoxes q s) s=q ∧ Monotone (removeBoxes q s)
  · obtain ⟨h₁,h₂,h₃⟩ := hs
    have hh := boxes_add (removeBoxes q s) s
    rw [h₂,h₁] at hh
    have hb := detailed_balance _ s h₃ (by rw [h₂]; exact hq)
    rw [h₂] at hb
    simp only [h₁,h₂,h₃,and_self,↓reduceIte]
    rw [single_coeff hp h₃ i (by omega), ← mul_assoc, mul_comm (D q s), ← hb]
    ring
  · rw [ite_eq_right hs,mul_zero]
    split
    · rename_i h
      have hh : D q s = 0 := by
        by_contra hn
        exact hs ⟨h,add_remove q s hq hn,down_legal q s hq hn⟩
      rw [hh,zero_mul]
    · rfl

/-- Two-step reduction for the actual power-sum scalar product. -/
theorem near_pieri (r n : ℕ) {p q : Rows N}
    (hp : p ∈ shapes N n) (hq : q ∈ shapes N (r+2+n))
    (hn : r+2+n+(r+2+n) ≤ N) :
    scalar α (Power.mul (near α r) (scaled n p)) (scaled (r+2+n) q) =
      (Nat.factorial r : Q) * H p * H' q *
        ((α+r+1)*two p q (r+1) - (r+2)*α*strip p q (r+2)) := by
  obtain ⟨hm,hb⟩ := mem_shapes.mp hp
  obtain ⟨ht,hd⟩ := mem_shapes.mp hq
  have hl := (represents p hm).1
  let A := lower α r
  let B := -((Nat.factorial r:Q)*(r+2)*α)
  have he : Power.mul (near α r) (scaled n p) =
      fun t => (A*H p)*encode (r+2+n) (cut 1 (cut (r+1) (cycles p))) t +
        (B*H p)*encode (r+2+n) (cut (r+2) (cycles p)) t := by
    change Power.mul (fun t => A*second Q r t + B*elem Q (r+2) t)
      (fun t => H p * encode n (cycles p) t) = _
    rw [mixed_product,second_mul,← encode_cut]
  rw [he,scalar_swap]
  conv_lhs => arg 2; unfold scaled
  rw [scalar_scale,scalar_swap,scalar_mix,
    extract _ hn q hq (.create 1 (.create (r+1) hl)),
    extract _ hn q hq (.create (r+2) hl),
    two_coeff hm ht _ (by omega),single_coeff hm ht _ (by omega),hook_norm _ ht]
  unfold A B lower
  have hx := H_ne q
  field_simp
  ring

end
end StanleyJackNearPieri.Exchange
