import Conjectures.FiveRegular.Sept

/-!
Projective test at five, targeted at choices on the common spoke.
A successful cubic coloring for x eliminates both x and x−D₁₀
from the possible pairs. Use the same signed moves as at seven.
-/
namespace FiveRegular.Voltage.Quinary

open Cyclic (Vert Edge)
open Sept (mask hit)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F := ZMod 5
abbrev X := Six F

def idx (x : X) : ℕ :=
  ((((x.a.val*5 + x.b.val)*5 + x.c.val)*5 + x.d.val)*5 + x.e.val)*5 + x.f.val

theorem small (x : X) : idx x < 15625 := by
  have := x.a.val_lt
  have := x.b.val_lt
  have := x.c.val_lt
  have := x.d.val_lt
  have := x.e.val_lt
  have := x.f.val_lt
  unfold idx
  omega

theorem inject {x y : X} (h : idx x = idx y) : x = y := by
  have eq {a b : ℕ} {u v : F} (h : a*5 + u.val = b*5 + v.val) : a = b ∧ u = v := by
    have := u.val_lt
    have := v.val_lt
    exact ⟨by omega,ZMod.val_injective 5 (by omega)⟩
  unfold idx at h
  obtain ⟨h,hf⟩ := eq h
  obtain ⟨h,he⟩ := eq h
  obtain ⟨h,hd⟩ := eq h
  obtain ⟨h,hc⟩ := eq h
  obtain ⟨h,hb⟩ := eq h
  have ha := ZMod.val_injective 5 h
  cases x
  cases y
  simp only [Six.mk.injEq]
  exact ⟨ha,hb,hc,hd,he,hf⟩

def inc (x : X) (k : F) : X := { x with f := x.f + k }
def mark (x : X) := 2 ^ idx x ||| 2 ^ idx (inc x (-1))
def Bad (x : X) := ¬Good x ∧ ¬Good (inc x 1)

theorem marked {x y : X} (hy : Good y) (hx : Bad x)
    (h : (mark y).testBit (idx x) = true) : False := by
  rw [mark,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,Nat.testBit_two_pow,
    decide_eq_true_eq,decide_eq_true_eq] at h
  rcases h with h|h
  · exact hx.1 (inject h ▸ hy)
  · apply hx.2
    rw [← inject h]
    simpa [inc] using hy

abbrev Seed := X × ℕ
def units : List F := [1,2,3,4]
def light (z : Seed) : ℕ :=
  mask (fun x => mask (fun k => mark (scale k x)) units) (images z.1)

def paint (z : Seed) (e : Edge) (i : F) := z.2 / (3 ^ (5 * e.val + i.val)) % 3
def certified (z : Seed) := ∀ v i, ((P v).map
    (read false (expand z.1) (paint z) v i)).Perm [0,1,2]
instance (z : Seed) : Decidable (certified z) := by unfold certified; infer_instance

structure Bound where
  val : ℕ
  ok : ∀ x, Bad x → val.testBit (idx x) = true → False

def batch (zs : List Seed) (h : ∀ z ∈ zs, certified z) : Bound where
  val := mask light zs
  ok := by
    intro x hx hh
    obtain ⟨z,hz,hz'⟩ := hit light _ _ hh
    obtain ⟨y,hy,hy'⟩ := hit (fun y => mask (fun k => mark (scale k y)) units) (images z.1) _ hz'
    obtain ⟨k,hk,hk'⟩ := hit (fun k => mark (scale k y)) units _ hy'
    have hne := (show ∀ k ∈ units, k ≠ 0 by decide +kernel) k hk
    have hgood : Good z.1 := ⟨_,h z hz⟩
    exact marked (good_scale k hne _ (images_good _ hgood y hy)) hx hk'

def join (a b : Bound) : Bound where
  val := a.val ||| b.val
  ok := by
    intro x hx hh
    rw [Nat.testBit_or,Bool.or_eq_true] at hh
    exact hh.elim (a.ok x hx) (b.ok x hx)

def packBound (b : Bound) (t : ℕ) (e : b.val = t) : Bound :=
  ⟨t,by rw [← e]; exact b.ok⟩

def fibers (xs : List ℕ) := xs.foldr (fun r b => r + b * 2^125) 0

def one (x : X) : ℕ := 2 ^ idx x

theorem mem_of_bad (ys : List X) (b : Bound) (he : b.val ||| mask one ys = 2^15625-1)
    {x : X} (hx : Bad x) : x ∈ ys := by
  have H : b.val.testBit (idx x) = true ∨ (mask one ys).testBit (idx x) = true := by
    rw [← Bool.or_eq_true,← Nat.testBit_or,he,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (small x)
  rcases H with h|h
  · exact (b.ok x hx h).elim
  obtain ⟨y,hy,hy'⟩ := hit one ys _ h
  rw [one,Nat.testBit_two_pow,decide_eq_true_eq] at hy'
  exact inject hy' ▸ hy

end FiveRegular.Voltage.Quinary
