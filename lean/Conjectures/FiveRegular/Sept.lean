import Conjectures.FiveRegular.Turns
import Conjectures.FiveRegular.Pair
import Mathlib.Algebra.Field.ZMod

/-!
Projective coordinates for the seven-sheeted cubic test. Normalize
the first nonzero core voltage to 1. There are 57 possible prefixes
of length three and 343 tails per prefix. The bits below are sets
of such signatures; each set bit must trace to a coloring.
-/
namespace FiveRegular.Voltage.Sept

open Cyclic (Vert Edge)

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev F := ZMod 7
abbrev X := Six F

def pivot (a b c : F) := if a ≠ 0 then a else if b ≠ 0 then b else c

def inv (a : F) : F := [1,1,4,5,2,3,6].getD a.val 1
theorem nonzero : ∀ a, inv a ≠ 0 := by decide +kernel

def norm (x : X) := scale (inv (pivot x.a x.b x.c)) x

def ready (x : X) :=
  x.a = 1 ∨ (x.a = 0 ∧ x.b = 1) ∨ (x.a = 0 ∧ x.b = 0 ∧ x.c = 1)

instance (x : X) : Decidable (ready x) := by unfold ready; infer_instance

theorem ok (x : X) (h : ¬(x.a = 0 ∧ x.b = 0 ∧ x.c = 0)) : ready (norm x) := by
  have inv_mul : ∀ a, a ≠ 0 → inv a * a = 1 := by decide +kernel
  by_cases a : x.a = 0
  · by_cases b : x.b = 0
    · have c : x.c ≠ 0 := fun c => h ⟨a,b,c⟩
      simp [ready,norm,scale,pivot,a,b,inv_mul _ c]
    · simp [ready,norm,scale,pivot,a,b,inv_mul _ b]
  · simp [ready,norm,scale,pivot,a,inv_mul _ a]

def front (x : X) : ℕ :=
  if x.a ≠ 0 then 7*x.b.val+x.c.val else if x.b ≠ 0 then 49+x.c.val else 56

def idx (x : X) : ℕ := ((front x * 7 + x.d.val) * 7 + x.e.val) * 7 + x.f.val

theorem small (x : X) : idx x < 19551 := by
  have := x.b.val_lt
  have := x.c.val_lt
  have := x.d.val_lt
  have := x.e.val_lt
  have := x.f.val_lt
  unfold idx front
  split_ifs <;> omega

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 20000 in
private theorem inj3 : ∀ a b c : F, ready ⟨a,b,c,0,0,0⟩ →
    ∀ d e f : F, ready ⟨d,e,f,0,0,0⟩ →
    front ⟨a,b,c,0,0,0⟩ = front ⟨d,e,f,0,0,0⟩ →
    a = d ∧ b = e ∧ c = f := by decide +kernel

theorem inject {x y : X} (hx : ready x) (hy : ready y) (h : idx x = idx y) : x = y := by
  have eq {a b : ℕ} {u v : F} (h : a*7 + u.val = b*7 + v.val) : a = b ∧ u = v := by
    have := u.val_lt
    have := v.val_lt
    exact ⟨by omega,ZMod.val_injective 7 (by omega)⟩
  unfold idx at h
  obtain ⟨h,hf⟩ := eq h
  obtain ⟨h,he⟩ := eq h
  obtain ⟨h,hd⟩ := eq h
  obtain ⟨ha,hb,hc⟩ := inj3 x.a x.b x.c hx y.a y.b y.c hy h
  cases x
  cases y
  simp only [Six.mk.injEq]
  exact ⟨ha,hb,hc,hd,he,hf⟩

def one (x : X) : ℕ := if ready x then 2 ^ idx x else 0

def mask {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => f x ||| mask f xs

theorem hit {α : Type} (f : α → ℕ) (xs : List α) (i : ℕ)
    (h : (mask f xs).testBit i = true) : ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp [mask] at h
  | cons a xs ih =>
    rw [mask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with ha|h
    · exact ⟨a,by simp,ha⟩
    · obtain ⟨b,hb,hb'⟩ := ih h
      exact ⟨b,by simp [hb],hb'⟩

theorem decode {x y : X} (hx : ready x) (h : (one y).testBit (idx x) = true) : y = x := by
  unfold one at h
  split at h
  next hy =>
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
    exact inject hy hx h
  next => simp at h

abbrev Seed := X × ℕ
def light (z : Seed) : ℕ := mask (fun y => one (norm y)) (images z.1)

theorem bright {x : X} (hx : ready x) {z : Seed} (hz : Good z.1)
    (h : (light z).testBit (idx x) = true) : Good x := by
  obtain ⟨y,hy,hy'⟩ := hit (fun y => one (norm y)) (images z.1) _ h
  have e : norm y = x := decode hx hy'
  rw [← e]
  exact good_scale _ (nonzero _) _ (images_good _ hz y hy)

def paint (z : Seed) (e : Edge) (i : F) := z.2 / (3 ^ (7 * e.val + i.val)) % 3

def certified (z : Seed) := ∀ v i, ((P v).map
    (read false (expand z.1) (paint z) v i)).Perm [0,1,2]

instance (z : Seed) : Decidable (certified z) := by unfold certified; infer_instance

def Sound (b : ℕ) := ∀ x, ready x → b.testBit (idx x) = true → Good x

theorem sound (zs : List Seed) (h : ∀ z ∈ zs, certified z) : Sound (mask light zs) := by
  intro x hx hh
  obtain ⟨z,hz,hz'⟩ := hit light _ _ hh
  exact bright hx (z := z) ⟨_,h z hz⟩ hz'

theorem combine {a b : ℕ} (h : Sound a) (k : Sound b) : Sound (a ||| b) := by
  intro x hx hh
  rw [Nat.testBit_or,Bool.or_eq_true] at hh
  exact hh.elim (h x hx) (k x hx)

end FiveRegular.Voltage.Sept
