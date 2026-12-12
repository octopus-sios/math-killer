import Conjectures.Sheehan.Cover
import Conjectures.Sheehan.Lanes

/-!
# Parallel marked-cover check

Rows have signature indices in a list. A bit position selects a transition.
Each candidate is itself packed: the witness may vary with the transition.
No assumption of disjoint rows or unique encoding of signatures is needed.
-/

namespace Sheehan
open Finset
variable {V A : Type}

def weighted (rows : Finset A) (key : A → Sig V) (w : A → ℕ) : Profile V :=
  fun f => ∑ a ∈ rows, w a * f (key a)

private lemma cap_mul {a b c : ℕ} (h : min 6 b ≤ c) :
    min 6 (a*b) ≤ a*c := by
  by_cases z : a = 0
  · simp [z]
  by_cases lt : b ≤ c
  · exact (min_le_right ..).trans (Nat.mul_le_mul_left _ lt)
  have := Nat.mul_le_mul_right c (show 1 ≤ a by omega)
  omega

theorem weighted_stable (rows : Finset A) (key : A → Sig V) (w : A → ℕ) :
    Stable (weighted rows key w) := by
  classical
  intro f g h
  unfold weighted
  induction rows using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [sum_insert hx,sum_insert hx]
    have := cap_mul (a := w x) (h (key x))
    omega

private lemma mark {rows : Finset A} {key : A → Sig V} {w : A → ℕ} {f : Sig V → ℕ}
    (h : SmallValue (weighted rows key w f)) :
    ∃ a ∈ rows, SmallValue (w a) ∧ SmallValue (f (key a)) := by
  unfold SmallValue weighted at h
  have ex : ∃ a ∈ rows, 0 < w a * f (key a) := by
    by_contra! n
    have hz : (∑ a ∈ rows, w a * f (key a)) = 0 :=
      sum_eq_zero fun a ha => Nat.eq_zero_of_le_zero (n a ha)
    omega
  obtain ⟨a,ha,pa⟩ := ex
  have ub : w a * f (key a) ≤ ∑ j ∈ rows, w j * f (key j) :=
    single_le_sum (f := fun j => w j * f (key j)) (fun _ _ => Nat.zero_le _) ha
  have x : 0 < w a := Nat.pos_of_ne_zero (fun e => by simp [e] at pa)
  have y : 0 < f (key a) := Nat.pos_of_ne_zero (fun e => by simp [e] at pa)
  exact ⟨a,ha,⟨x,lt_of_le_of_lt (by nlinarith : w a ≤ w a * f (key a)) (ub.trans_lt h.2)⟩,
    y,lt_of_le_of_lt (by nlinarith : f (key a) ≤ w a * f (key a)) (ub.trans_lt h.2)⟩

private lemma marked_pos {rows : Finset A} {key : A → Sig V} {w : A → ℕ} {a}
    (ha : a ∈ rows) (pa : 0 < w a) (g : Sig V → ℕ) (hg : 0 < g (key a)) :
    0 < weighted rows key w g := by
  exact (Nat.mul_pos pa hg).trans_le
    (single_le_sum (f := fun j => w j * g (key j)) (fun _ _ => Nat.zero_le _) ha)

theorem weighted_atomic (rows : Finset A) (key : A → Sig V) (w : A → ℕ) :
    Atomic (weighted rows key w) := by
  intro f h
  obtain ⟨a,ha,wa,fa⟩ := mark h
  exact ⟨key a,fa,marked_pos ha wa.1⟩

namespace Lanes

def anyBits {T : Type} (f : T → ℕ) : List T → ℕ
  | [] => 0
  | t :: ts => f t ||| anyBits f ts

theorem anyBits_bit {T : Type} (f : T → ℕ) (ts : List T) (i : ℕ) :
    (anyBits f ts).testBit i = true ↔ ∃ t ∈ ts, (f t).testBit i = true := by
  induction ts with
  | nil => simp [anyBits]
  | cons t ts ih => simp [anyBits,Nat.testBit_or,ih]

/-- Mask of failing lanes. -/
def failures (rows : List A) (p : A → Lanes) (reps : List (A → Lanes)) : ℕ :=
  anyBits (fun a =>
    minus (p a).small (anyBits (fun q =>
      minus (q a).positive (anyBits (fun b => (q b).worse (p b)) rows)) reps)) rows

theorem failures_spec (rows : List A) (p : A → Lanes) (reps : List (A → Lanes))
    (ok : failures rows p reps = 0) (i : ℕ) {a} (ha : a ∈ rows) (sm : SmallValue ((p a).val i)) :
    ∃ q ∈ reps, 0 < (q a).val i ∧ ∀ b ∈ rows, (q b).val i ≤ (p b).val i := by
  by_contra! no
  have h : (failures rows p reps).testBit i = true := by
    refine (anyBits_bit ..).mpr ⟨a,ha,(minus_bit ..).mpr ⟨(small_bit ..).mpr sm,?_⟩⟩
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨q,hq,hb⟩ := (anyBits_bit ..).mp hit
    obtain ⟨pos,neg⟩ := (minus_bit ..).mp hb
    obtain ⟨b,hb,gt⟩ := no q hq ((positive_bit ..).mp pos)
    have hh := (anyBits_bit (fun b => (q b).worse (p b)) rows i).mpr
      ⟨b,hb,(worse_bit ..).mpr gt⟩
    simp [hh] at neg
  simp [ok] at h

def read [DecidableEq A] (rows : List A) (key : A → Sig V) (p : A → Lanes) (i : ℕ) :=
  weighted rows.toFinset key (fun a => (p a).val i)

theorem covered [DecidableEq A] {rows : List A} {p : A → Lanes} {reps : List (A → Lanes)}
    (ok : failures rows p reps = 0) {i : ℕ} {key : A → Sig V} {S : Profile V → Prop}
    (mem : ∀ q ∈ reps, S (read rows key q i)) : Covered S (read rows key p i) := by
  intro f h
  obtain ⟨a,ha,wa,fa⟩ := mark h
  obtain ⟨q,hq,pa,le⟩ := failures_spec rows p reps ok i (List.mem_toFinset.mp ha) wa
  refine ⟨_,mem q hq,weighted_stable _ _ _,weighted_atomic _ _ _,?_,?_⟩
  · exact marked_pos (key := key) (w := fun a => (q a).val i) ha pa f fa.1
  · intro g
    apply (min_le_right ..).trans
    unfold read weighted
    apply sum_le_sum
    intro b hb
    exact Nat.mul_le_mul_right _ (le b (List.mem_toFinset.mp hb))

/-- Transfer to exact product lists, without requiring the entries of
the represented output to have already been truncated. -/
theorem dot_covered [DecidableEq A] {rows : List A} {ps : A → List (Lanes × Lanes)}
    {reps : List (A → Lanes)} (ok : failures rows (fun a => dot (ps a)) reps = 0)
    {i : ℕ} {key : A → Sig V} {S : Profile V → Prop}
    (mem : ∀ q ∈ reps, S (read rows key q i)) :
    Covered S (weighted rows.toFinset key
      (fun a => ((ps a).map fun z => z.1.val i * z.2.val i).sum)) := by
  let w := fun a => ((ps a).map fun z => z.1.val i * z.2.val i).sum
  let r := read rows key (fun a => dot (ps a)) i
  have cmp (g : Sig V → ℕ) :
      r g ≤ weighted rows.toFinset key w g ∧ min 6 (weighted rows.toFinset key w g) ≤ r g := by
    unfold r read weighted
    simp only [dot_val]
    change (∑ a ∈ rows.toFinset, min 6 (w a) * g (key a)) ≤ _ ∧ _ ≤
      ∑ a ∈ rows.toFinset, min 6 (w a) * g (key a)
    generalize rows.toFinset = s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [sum_insert ha]
      have h := cap_mul (a := g (key a)) (le_refl (min 6 (w a)))
      rw [mul_comm (g (key a)),mul_comm (g (key a))] at h
      have hh := Nat.mul_le_mul_right (g (key a)) (min_le_right 6 (w a))
      omega
  intro f hf
  refine (covered ok mem).trans ?_ (fun g => (min_le_right ..).trans (cmp g).1) hf
  have := (cmp f).2
  change SmallValue (weighted rows.toFinset key w f) at hf
  change 0 < r f
  unfold SmallValue at hf
  omega

end Lanes
end Sheehan
