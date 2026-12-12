import Conjectures.ManickamMiklosSinghi.TripleCredit

/-!
An integer check for strict positivity of a discontinuous piecewise
quadratic. An event (t,Q) adds Q **after** t; the test checks both
endpoint values on each piece, so there is no rounding at an atom.
-/
namespace ManickamMiklosSinghi.Triple

structure Poly where
  a : ℤ
  b : ℤ
  c : ℤ

namespace Poly

def add (p q : Poly) : Poly := ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩
def neg (p : Poly) : Poly := ⟨-p.a,-p.b,-p.c⟩
def atZ (p : Poly) (x : ℤ) := (p.a*x+p.b)*x+p.c
def slope (p : Poly) (x : ℤ) := 2*p.a*x+p.b
def allPos (p : Poly) : Bool := decide (0 < p.a) && decide (p.b*p.b < 4*p.a*p.c)
def after (p : Poly) (x : ℤ) : Bool :=
  p.allPos || (decide (0 ≤ p.a) && decide (0 ≤ p.slope x) && decide (0 < p.atZ x))
def before (p : Poly) (x : ℤ) : Bool :=
  p.allPos || (decide (0 ≤ p.a) && decide (p.slope x ≤ 0) && decide (0 < p.atZ x))
def between (p : Poly) (x y : ℤ) : Bool :=
  p.allPos || (decide (0 < p.atZ x) && decide (0 < p.atZ y) &&
    (decide (p.a ≤ 0) || decide (0 ≤ p.slope x) || decide (p.slope y ≤ 0)))

noncomputable def val (p : Poly) (x : ℝ) : ℝ := ((p.a:ℝ)*x+p.b)*x+p.c
noncomputable def deriv (p : Poly) (x : ℝ) : ℝ := 2*p.a*x+p.b

variable {p : Poly} {x y : ℤ} {z : ℝ}

theorem val_add (p q : Poly) (x : ℝ) :
    (add p q).val x = p.val x + q.val x := by simp [val,add]; ring
theorem val_neg (p : Poly) (x : ℝ) : p.neg.val x = -p.val x := by simp [val,neg]; ring

theorem of_all (h : p.allPos) : 0 < p.val z := by
  simp only [allPos,Bool.and_eq_true,decide_eq_true_eq] at h
  have ha : 0 < (p.a : ℝ) := by exact_mod_cast h.1
  have hd : (p.b:ℝ)*p.b < 4*p.a*p.c := by exact_mod_cast h.2
  by_contra! hle
  have hn := mul_nonpos_of_nonneg_of_nonpos ha.le hle
  unfold val at hn
  linarith only [hn,hd,sq_nonneg (2*(p.a:ℝ)*z+p.b)]

private theorem value (h : 0 < p.atZ x) : 0 < p.val x := by
  unfold val
  unfold atZ at h
  exact_mod_cast h

private theorem inc (h : 0 ≤ p.a) (hx : (x:ℝ) ≤ z)
    (hs : 0 ≤ p.slope x) (hv : 0 < p.atZ x) : 0 < p.val z := by
  have ha : 0 ≤ (p.a:ℝ) := by exact_mod_cast h
  have hd : 0 ≤ p.deriv x := by unfold deriv; unfold slope at hs; exact_mod_cast hs
  have eq : p.val z = p.val x + (p.a:ℝ)*(z-x)^2 + p.deriv x*(z-x) := by
    unfold val deriv; ring
  rw [eq]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (value hv)
    (mul_nonneg ha (sq_nonneg _))) (mul_nonneg hd (sub_nonneg.mpr hx))

private theorem dec (h : 0 ≤ p.a) (hx : z ≤ x)
    (hs : p.slope x ≤ 0) (hv : 0 < p.atZ x) : 0 < p.val z := by
  have ha : 0 ≤ (p.a:ℝ) := by exact_mod_cast h
  have hd : p.deriv x ≤ 0 := by unfold deriv; unfold slope at hs; exact_mod_cast hs
  have eq : p.val z = p.val x + (p.a:ℝ)*(z-x)^2 + p.deriv x*(z-x) := by
    unfold val deriv; ring
  rw [eq]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (value hv)
    (mul_nonneg ha (sq_nonneg _))) (mul_nonneg_of_nonpos_of_nonpos hd (sub_nonpos.mpr hx))

theorem of_after (h : p.after x) (hx : (x:ℝ) < z) : 0 < p.val z := by
  simp only [after,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|⟨⟨ha,hs⟩,hv⟩
  · exact of_all h
  exact inc ha hx.le hs hv

theorem of_before (h : p.before x) (hx : z ≤ x) : 0 < p.val z := by
  simp only [before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|⟨⟨ha,hs⟩,hv⟩
  · exact of_all h
  exact dec ha hx hs hv

theorem of_between (h : p.between x y) (hx : (x:ℝ) < z) (hy : z ≤ y) : 0 < p.val z := by
  simp only [between,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|⟨⟨u,v⟩,hs⟩
  · exact of_all h
  rcases le_or_gt p.a 0 with ha|ha
  · have hn : (p.a:ℝ) ≤ 0 := by exact_mod_cast ha
    have H := mul_nonpos_of_nonpos_of_nonneg hn
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hy))
        (sub_nonneg.mpr (hx.le.trans hy)))
    have V := add_pos_of_nonneg_of_pos (mul_nonneg (value u).le (sub_nonneg.mpr hy))
        (mul_pos (value v) (sub_pos.mpr hx))
    by_contra! hle
    have H' := mul_nonpos_of_nonpos_of_nonneg hle (sub_nonneg.mpr (hx.le.trans hy))
    unfold val at V H'
    linarith only [V,H,H']
  rcases hs with (hs|hs)|hs
  · exact False.elim (ha.not_ge hs)
  · exact inc ha.le hx.le hs u
  exact dec ha.le hy hs v

end Poly

abbrev Event := ℤ × Poly
def insertAt (e : Event) : List Event → List Event
  | [] => [e]
  | f :: l => if e.1 ≤ f.1 then e :: f :: l else f :: insertAt e l
def order : List Event → List Event
  | [] => []
  | f :: l => insertAt f (order l)

def sweep (p : Poly) (x : ℤ) : List Event → Bool
  | [] => p.after x
  | e :: l => decide (x ≤ e.1) && p.between x e.1 && sweep (p.add e.2) e.1 l

def check (p : Poly) (l : List Event) : Bool :=
  match order l with
  | [] => p.allPos
  | e :: s => p.before e.1 && sweep (p.add e.2) e.1 s

noncomputable def jumps (z : ℝ) : List Event → ℝ
  | [] => 0
  | e :: l => (if (e.1:ℝ) < z then e.2.val z else 0) + jumps z l

theorem jumps_append (z : ℝ) (s t : List Event) :
    jumps z (s ++ t) = jumps z s + jumps z t := by
  induction s with
  | nil => simp [jumps]
  | cons e l ih => simp only [List.cons_append,jumps,ih,add_assoc]

private theorem jumps_insertAt (z : ℝ) (e : Event) (l : List Event) :
    jumps z (insertAt e l) = jumps z (e::l) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [insertAt]
    split
    · rfl
    rw [jumps,ih,jumps,jumps,jumps]
    ring

private theorem jumps_order (z : ℝ) (l : List Event) :
    jumps z (order l) = jumps z l := by
  induction l with
  | nil => rfl
  | cons f l ih => rw [order,jumps_insertAt,jumps,jumps,ih]

private theorem sweep_zero {z : ℝ} {u : List Event} {y : ℤ} {q : Poly} (hu : sweep q y u)
    (hy : z ≤ y) : jumps z u = 0 := by
  induction u generalizing q y with
  | nil => rfl
  | cons f u hj =>
    simp only [sweep,Bool.and_eq_true,decide_eq_true_eq] at hu
    have hf := hy.trans (Int.cast_le.mpr hu.1.1)
    rw [jumps,ite_eq_right hf.not_gt,hj hu.2 hf,zero_add]

private theorem sweep_pos {p : Poly} {x : ℤ} {l : List Event} (h : sweep p x l)
    (z : ℝ) (hz : (x:ℝ) < z) : 0 < p.val z + jumps z l := by
  induction l generalizing p x with
  | nil =>
    rw [jumps,add_zero]
    exact Poly.of_after h hz
  | cons e l ih =>
    simp only [sweep,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [jumps]
    by_cases he : (e.1:ℝ) < z
    · rw [ite_eq_left he,← add_assoc,← Poly.val_add]
      exact ih h.2 he
    rw [ite_eq_right he,zero_add]
    rw [sweep_zero h.2 (le_of_not_gt he),add_zero]
    exact Poly.of_between h.1.2 hz (le_of_not_gt he)

theorem check_pos {p : Poly} {l : List Event} (h : check p l) (z : ℝ) :
    0 < p.val z + jumps z l := by
  rw [← jumps_order]
  unfold check at h
  generalize order l = u at *
  cases u with
  | nil =>
    rw [jumps,add_zero]
    exact Poly.of_all h
  | cons e u =>
    change (p.before e.1 && sweep (p.add e.2) e.1 u) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1,h2⟩ := h
    rw [jumps]
    by_cases he : (e.1:ℝ) < z
    · rw [ite_eq_left he,← add_assoc,← Poly.val_add]
      exact sweep_pos h2 z he
    rw [ite_eq_right he,zero_add]
    have hz : z ≤ e.1 := le_of_not_gt he
    rw [sweep_zero h2 hz,add_zero]
    exact Poly.of_before h1 hz

end ManickamMiklosSinghi.Triple
