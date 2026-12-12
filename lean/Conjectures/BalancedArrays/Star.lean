import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card

/-!
A factorial-weighted star elimination for the orientation comparison of
Kahn–Neiman (arXiv:1001.0610, Lemma 8). Instead of a sum over all partial
matchings, we contract just one opposed pair and induct.
-/
namespace BalancedArrays.Orient
open Nat (factorial)
variable {V : Type} [DecidableEq V]

def e (v : V) : V → ℤ := fun i => if i = v then 1 else 0

def walk : List (V × V) → ((V → ℤ) → ℕ) → (V → ℤ) → ℕ
  | [], f, x => f x
  | (a,b) :: G, f, x =>
    walk G f (x + e a - e b) + walk G f (x + e b - e a)

def Closer (x y : V → ℤ) : Prop :=
  ∀ i, y i ≤ x i ∧ -y i ≤ x i ∧ x i % 2 = y i % 2

/-- Count sign choices with prescribed signed excess. -/
def star : List V → ℤ → ((V → ℤ) → ℕ) → (V → ℤ) → ℕ
  | [], t, f, x => if t = 0 then f x else 0
  | a :: L, t, f, x =>
    star L (t-1) f (x + e a) + star L (t+1) f (x - e a)

theorem support {L : List V} {t : ℤ} {f : (V → ℤ) → ℕ} {x}
    (h : star L t f x ≠ 0) :
    ∃ p m : ℕ, L.length = p+m ∧ t = (p : ℤ)-m := by
  induction L generalizing x t with
  | nil =>
    simp [star] at h
    exact ⟨0, 0, by simp, by simp [h.1]⟩
  | cons a L ih =>
    rw [star] at h
    by_cases h' : star L (t-1) f (x + e a) = 0
    · rw [h', zero_add] at h
      obtain ⟨p,m,h₁,h₂⟩ := ih h
      exact ⟨p,m+1,by simp; omega,by omega⟩
    · obtain ⟨p,m,h₁,h₂⟩ := ih h'
      exact ⟨p+1,m,by simp; omega,by omega⟩

/-- Sum over a marked occurrence and the list with that occurrence removed. -/
def pick : List V → (V → List V → ℕ) → ℕ
  | [], _ => 0
  | a :: L, F => F a L + pick L (fun b R => F b (a :: R))

omit [DecidableEq V] in
theorem pick_add (L : List V) (F H : V → List V → ℕ) :
    pick L (fun a R => F a R + H a R) = pick L F + pick L H := by
  induction L generalizing F H with
  | nil => rfl
  | cons a L ih =>
    simp only [pick]
    rw [ih (fun b R => F b (a :: R)) (fun b R => H b (a :: R))]
    omega

omit [DecidableEq V] in
theorem mul_pick (L : List V) (F : V → List V → ℕ) (n : ℕ) :
    n * pick L F = pick L (fun a R => n * F a R) := by
  induction L generalizing F with
  | nil => simp [pick]
  | cons a L ih => simp only [pick, mul_add, ih]

omit [DecidableEq V] in
theorem pick_mono (L : List V) {F H : V → List V → ℕ}
    (h : ∀ a R, R.length + 1 = L.length → F a R ≤ H a R) :
    pick L F ≤ pick L H := by
  induction L generalizing F H with
  | nil => exact le_rfl
  | cons a L ih =>
    rw [pick, pick]
    refine Nat.add_le_add (h a L rfl) (ih ?_)
    exact fun b R hl => h b (a :: R) (by simp [hl])

omit [DecidableEq V] in
theorem swap (L : List V) (F : V → V → List V → ℕ) :
    pick L (fun a R => pick R (fun b T => F a b T)) =
    pick L (fun b R => pick R (fun a T => F a b T)) := by
  induction L generalizing F with
  | nil => rfl
  | cons c L ih =>
    simp only [pick]
    rw [pick_add L (fun b T => F b c T) (fun b T => pick T (fun a S => F b a (c::S))),
        pick_add L (fun b T => F c b T) (fun b T => pick T (fun a S => F a b (c::S))),
        ih (fun a b T => F a b (c::T))]
    omega

variable (f : (V → ℤ) → ℕ)

theorem mark (L : List V) (t : ℤ) (x : V → ℤ) :
    ((L.length : ℤ) + t) * (star L t f x : ℤ) =
      2 * (pick L (fun a R => star R (t-1) f (x + e a)) : ℤ) ∧
    ((L.length : ℤ) - t) * (star L t f x : ℤ) =
      2 * (pick L (fun a R => star R (t+1) f (x - e a)) : ℤ) := by
  induction L generalizing x t with
  | nil => by_cases h : t = 0 <;> simp [star, pick, h]
  | cons a L ih =>
    obtain ⟨hp,hm⟩ := ih (t-1) (x + e a)
    obtain ⟨hp',hm'⟩ := ih (t+1) (x - e a)
    simp only [List.length_cons, star, pick, Nat.cast_add, Nat.cast_one]
    constructor
    · rw [pick_add L
        (fun b R => star R (t-1-1) f (x + e b + e a))
        (fun b R => star R (t-1+1) f (x + e b - e a))]
      simp_rw [show ∀ b, x + e b + e a = x + e a + e b from fun b => by abel,
        show ∀ b, x + e b - e a = x - e a + e b from fun b => by abel,
        show t-1+1 = t+1-1 by ring, Nat.cast_add]
      linarith
    · rw [pick_add L
        (fun b R => star R (t+1-1) f (x - e b + e a))
        (fun b R => star R (t+1+1) f (x - e b - e a))]
      simp_rw [show ∀ b, x - e b + e a = x + e a - e b from fun b => by abel,
        show ∀ b, x - e b - e a = x - e a - e b from fun b => by abel,
        show t+1-1 = t-1+1 by ring, Nat.cast_add]
      linarith

theorem marked (L : List V) (p m : ℕ) (h : L.length = p + m) (x : V → ℤ) :
    p * star L ((p:ℤ)-m) f x =
      pick L (fun a R => star R ((p:ℤ)-m-1) f (x + e a)) ∧
    m * star L ((p:ℤ)-m) f x =
      pick L (fun a R => star R ((p:ℤ)-m+1) f (x - e a)) := by
  obtain ⟨hp, hm⟩ := mark f L ((p:ℤ)-m) x
  rw [h, Nat.cast_add] at hp hm
  constructor <;> apply Int.ofNat_inj.mp <;> rw [Nat.cast_mul] <;> linarith

def pairs (L : List V) (t : ℤ) (x : V → ℤ) :=
  pick L (fun a R => pick R (fun b S => star S t f (x + e a - e b)))

theorem marked₂ (L : List V) (p m : ℕ) (h : L.length = p+1+(m+1)) (x : V → ℤ) :
    (p+1)*(m+1)*star L ((p:ℤ)-m) f x = pairs f L ((p:ℤ)-m) x := by
  have hp := (marked f L (p+1) (m+1) h x).1
  rw [show ((↑(p+1):ℤ)-↑(m+1)) = (p:ℤ)-m by omega] at hp
  rw [mul_comm (p+1), mul_assoc, hp, mul_pick, pairs]
  apply le_antisymm <;> apply pick_mono <;> intro a R hr <;>
    have h' := (marked f R p (m+1) (by omega) (x+e a)).2 <;>
    rw [show (p:ℤ)-↑(m+1) = p-(m:ℤ)-1 by omega, sub_add_cancel] at h' <;>
    exact le_of_eq (by first | exact h' | exact h'.symm)

theorem shortcut (L : List V) (t : ℤ) (x : V → ℤ) (a b : V) :
    star L t (walk [(a,b)] f) x =
    star L t f (x+e a-e b) + star L t f (x+e b-e a) := by
  induction L generalizing t x with
  | nil => by_cases h : t = 0 <;> simp [star, walk, h]
  | cons c L ih =>
    simp only [star, ih]
    rw [show x+e c+e a-e b = x+e a-e b+e c by abel,
        show x+e c+e b-e a = x+e b-e a+e c by abel,
        show x-e c+e a-e b = x+e a-e b-e c by abel,
        show x-e c+e b-e a = x+e b-e a-e c by abel]
    omega

theorem twice (L : List V) (t : ℤ) (x : V → ℤ) :
    2 * pairs f L t x =
    pick L (fun a R => pick R (fun b S => star S t (walk [(a,b)] f) x)) := by
  simp_rw [shortcut, pick_add, two_mul, pairs]
  congr 1
  exact swap L (fun a b S => star S t f (x+e a-e b))

theorem walk_append (G H : List (V × V)) (x : V → ℤ) :
    walk (G ++ H) f x = walk G (walk H f) x := by
  induction G generalizing x with
  | nil => rfl
  | cons a G ih => rcases a with ⟨a,b⟩; simp [walk, ih]

theorem normalized (L : List V) (p m : ℕ) (h : L.length = p+1+(m+1)) (x : V → ℤ) :
    2 * (factorial (p+1) * factorial (m+1) *
        star L ((↑(p+1):ℤ)-↑(m+1)) f x) =
    pick L (fun a R => pick R (fun b S =>
        factorial p * factorial m * star S ((p:ℤ)-m) (walk [(a,b)] f) x)) := by
  rw [show (↑(p+1):ℤ)-↑(m+1) = p-(m:ℤ) by omega, Nat.factorial_succ, Nat.factorial_succ]
  calc
    _ = factorial p * factorial m * (2 * ((p+1)*(m+1)*star L ((p:ℤ)-m) f x)) := by ring
    _ = _ := by simp_rw [marked₂ f L p m h, twice, mul_pick]

theorem Closer.shift {x y : V → ℤ} (h : Closer x y) (a : V) :
    Closer (x + e a) (y + e a) ∧ Closer (x + e a) (y - e a) := by
  constructor <;> intro i <;> specialize h i <;>
    simp only [Pi.add_apply, Pi.sub_apply, e] <;> split <;> omega

/-- After removing a star, the remaining function must satisfy the comparison
for every graph obtained by adding up to half as many shortcut edges. -/
theorem star_factorial (L : List V) (p m r s : ℕ)
    (hlen : L.length = p+m) (hrs : L.length = r+s) (hr : r ≤ p) (hs : s ≤ p)
    (hf : ∀ G : List (V × V), 2*G.length ≤ L.length →
        ∀ x y, Closer x y → walk G f x ≤ walk G f y)
    (x y : V → ℤ) (h : Closer x y) :
    factorial p * factorial m * star L ((p:ℤ)-m) f x ≤
    factorial r * factorial s * star L ((r:ℤ)-s) f y := by
  induction L using (measure (fun L : List V => L.length)).wf.induction generalizing f p m r s x y with
  | h L ih =>
    cases m with
    | succ m =>
      obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
      rw [normalized f L p m hlen, normalized f L r s hrs]
      refine pick_mono _ fun a R hR => pick_mono _ fun b S hS => ?_
      apply ih S (show S.length < L.length by omega) (walk [(a,b)] f) p m r s (by omega) (by omega)
        (by omega) (by omega) _ x y h
      intro G hG u v huv
      simpa only [walk_append] using hf (G ++ [(a,b)]) (by simp; omega) u v huv
    | zero =>
      cases L with
      | nil =>
        have hp : p = 0 := by simpa using hlen.symm
        have hr : r = 0 := by omega
        have hs : s = 0 := by omega
        simpa [hp, hr, hs, star, walk] using hf [] (by simp) x y h
      | cons a L =>
        rw [List.length_cons] at hlen hrs
        have h0 : star L ((p:ℤ)-0+1) f (x-e a) = 0 := by
          by_contra hn
          obtain ⟨i,j,hij,ht⟩ := support hn
          omega
        have ih' := ih L (show L.length < (a::L).length by simp) f L.length 0
        have hf' : ∀ G : List (V × V), 2*G.length ≤ L.length →
            ∀ x y, Closer x y → walk G f x ≤ walk G f y :=
          fun G hg => hf G (by simp; omega)
        let B := factorial L.length * star L (L.length:ℤ) f (x+e a)
        have h₁ : r * B ≤ factorial r * factorial s * star L ((r:ℤ)-s-1) f (y+e a) := by
          cases r with
          | zero => simp
          | succ r =>
            have u := ih' r s rfl (by omega) (by omega) (by omega) hf'
              _ _ (h.shift a).1
            simp only [Nat.factorial_zero, mul_one, Nat.cast_zero, sub_zero] at u
            rw [show (↑(r+1):ℤ)-s-1 = r-(s:ℤ) by omega, Nat.factorial_succ, mul_assoc (r+1),
              mul_assoc (r+1)]
            exact Nat.mul_le_mul_left _ u
        have h₂ : s * B ≤ factorial r * factorial s * star L ((r:ℤ)-s+1) f (y-e a) := by
          cases s with
          | zero => simp
          | succ s =>
            have u := ih' r s rfl (by omega) (by omega) (by omega) hf'
              _ _ (h.shift a).2
            simp only [Nat.factorial_zero, mul_one, Nat.cast_zero, sub_zero] at u
            rw [show (r:ℤ)-↑(s+1)+1 = r-(s:ℤ) by omega, Nat.factorial_succ,
              mul_left_comm (factorial r), mul_assoc]
            exact Nat.mul_le_mul_left _ u
        rw [star, star, Nat.cast_zero, h0, add_zero, show (p:ℤ)-0-1 = L.length by omega,
          Nat.factorial_zero, mul_one, show p = L.length+1 by omega, Nat.factorial_succ,
          mul_assoc, hrs, add_mul, mul_add]
        exact Nat.add_le_add h₁ h₂

theorem fact_le {p m r s : ℕ} (ht : p+m = r+s) (hr : r ≤ p) (hs : s ≤ p) :
    factorial r * factorial s ≤ factorial p * factorial m := by
  induction p generalizing m r s with
  | zero => simp_all
  | succ p ih =>
    by_cases hr' : r = p+1
    · rw [hr', show s=m by omega]
    by_cases hs' : s = p+1
    · rw [hs', show r=m by omega, mul_comm]
    have u := ih (m:=m+1) (r:=r) (s:=s) (by omega) (by omega) (by omega)
    apply le_trans u
    rw [Nat.factorial_succ, Nat.factorial_succ, mul_left_comm, mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
end BalancedArrays.Orient
