import Conjectures.StanleyJackWindow
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.Convert
import Mathlib.Tactic.NormNum

/-!
# Three added corners: a cellwise Pieri computation over ℚ(α)

Tag rows and columns by which of the three additions touches them (or
'blank'). An old cell only needs its two tags, arm and leg. Keeping
these data rather than a bounding rectangle allows arbitrary extra old
cells, including along the three rows or columns outside the window.

This computes the right side of the vertical Pieri expansion with
J₂₁=(α+2)e₂e₁-3αe₃, scaled by Hμ/Hλ. It does not derive Pieri or
the normalization from the defining scalar product.
-/

namespace StanleyJackNearPieri.Window

inductive Tag where
  | top | middle | bottom | blank
  deriving DecidableEq

open Tag

structure Cell where
  row : Tag
  col : Tag
  arm : ℕ
  leg : ℕ

abbrev K := RatFunc ℚ

noncomputable section

def a : K := RatFunc.X

/-- Distance in content for d unused columns and r unused rows. -/
def gap (d r : ℕ) : K := a*(d+1)+(r+1)

def lower (c : Cell) : K := a*c.arm+c.leg+1

def upper (c : Cell) : K := lower c+a-1

/-- Row and column masks at the beginning, intermediate shape (given
the last addition), and end. A blank last tag means the one-step path. -/
def start (_ : Tag) : Bool := false
def finish (t : Tag) : Bool := if t = blank then false else true
def mid (last t : Tag) : Bool := if t = last then false else finish t

def inc (m : Tag → Bool) (c : Cell) : K :=
  (if m c.row then a else 0) + (if m c.col then 1 else 0)

def ratio (m : Tag → Bool) (c : Cell) : K :=
  (lower c + inc m c)/(upper c + inc m c)

/-- Precisely the column-but-not-row prescription. Every earlier new
cell is in a column distinct from the last, hence needs no factor. -/
def step (m n : Tag → Bool) (c : Cell) : K :=
  if m c.col = false ∧ n c.col = true ∧ m c.row = n c.row then
    ratio n c / ratio m c
  else 1

def product (f : Cell → K) (cs : List Cell) := (cs.map f).prod

def ψ (m n : Tag → Bool) (cs : List Cell) := product (step m n) cs

def twoSteps (last : Tag) (cs : List Cell) :=
  ψ start (mid last) cs * ψ (mid last) finish cs

/-- Hμ/Hλ; the three new lower hooks are 1. -/
def scale (cs : List Cell) :=
  product lower cs / product (fun c => lower c + inc finish c) cs

def pieri (cs : List Cell) :=
  scale cs * ((a+2)*(twoSteps top cs + twoSteps middle cs + twoSteps bottom cs) -
    3*a*ψ start finish cs)

def factor (c : Cell) :=
  if c.row ≠ blank then lower c/(lower c+a)
  else if c.col ≠ blank then upper c/(upper c+1)
  else 1

def outside (cs : List Cell) := product factor cs

def entry (last : Tag) (c : Cell) :=
  lower c/(lower c + inc finish c) *
    (step start (mid last) c * step (mid last) finish c)

private theorem affine (n m : ℕ) (h : 0 < n+m) :
    a*n + (m : K) ≠ 0 := by
  have hn : (Polynomial.X : Polynomial ℚ)*n + (m : Polynomial ℚ) ≠ 0 := by
    intro he
    have hc := congrArg (Polynomial.eval (1:ℚ)) he
    have hp : (0:ℚ) < n + m := by exact_mod_cast h
    exact hp.ne' (by simpa using hc)
  simpa only [map_add, map_mul, map_natCast, RatFunc.algebraMap_X, a]
    using RatFunc.algebraMap_ne_zero hn

private theorem nonzero (c : Cell) :
    lower c ≠ 0 ∧ upper c ≠ 0 ∧ lower c+1 ≠ 0 ∧ upper c+1 ≠ 0 ∧ lower c+a ≠ 0 := by
  unfold upper lower
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert affine c.arm (c.leg+1) (by omega) using 1; push_cast; ring
  · convert affine (c.arm+1) c.leg (by omega) using 1; push_cast; ring
  · convert affine c.arm (c.leg+2) (by omega) using 1; push_cast; ring
  · convert affine (c.arm+1) (c.leg+1) (by omega) using 1; push_cast; ring
  · convert affine (c.arm+1) (c.leg+1) (by omega) using 1; push_cast; ring

private theorem gap_regular (d r : ℕ) :
    Regular a (gap d r) ∧ gap d r+a-1 ≠ 0 := by
  unfold gap
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · convert affine (d+1) (r+1) (by omega) using 1; push_cast; ring
  · convert affine d (r+1) (by omega) using 1; push_cast; ring
  · convert affine (d+1) r (by omega) using 1; push_cast; ring
  · convert affine (d+1) (r+2) (by omega) using 1; push_cast; ring
  · convert affine (d+2) (r+1) (by omega) using 1; push_cast; ring
  · convert affine (d+2) r (by omega) using 1; push_cast; ring

private theorem outside_entry (last : Tag) (c : Cell)
    (hc : c.row = blank ∨ c.col = blank) : entry last c = factor c := by
  obtain ⟨hl,hu,hl',hu',_⟩ := nonzero c
  have he : mid last blank = false := by simp [mid, finish]
  rcases hc with h | h
  · by_cases h' : c.col = blank
    · simp [entry, factor, step, start, inc, h, h', he, finish, hl]
    · have h₁ : finish c.col = true := by simp [finish, h']
      have h₂ : finish blank = false := rfl
      cases ht : mid last c.col <;>
        simp [entry, factor, step, inc, ratio, h, h', he, h₁, h₂, start, ht] <;> field_simp
  · by_cases h' : c.row = blank
    · simp [entry, factor, step, start, inc, h, h', he, finish, hl]
    · have h₁ : finish c.row = true := by simp [finish, h']
      have h₂ : finish blank = false := rfl
      simp [entry, factor, step, inc, h, h', he, h₁, h₂, start]

private theorem pathProduct (last : Tag) (cs : List Cell) :
    scale cs * twoSteps last cs = product (entry last) cs := by
  induction cs with
  | nil => simp [scale, twoSteps, ψ, product]
  | cons c cs ih =>
    rw [show product (entry last) (c::cs) = entry last c * product (entry last) cs
          by simp [product], ← ih]
    simp only [scale, twoSteps, ψ, product, List.map_cons, List.prod_cons, entry,
      div_eq_mul_inv, mul_inv_rev]
    ac_rfl

private theorem oneStep (cs : List Cell) : ψ start finish cs = twoSteps blank cs := by
  have he : mid blank = finish := by funext t; cases t <;> rfl
  have h : ψ finish finish cs = 1 := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have hh : step finish finish c = 1 := by
        cases ht : finish c.col <;> simp [step, ht]
      simp only [ψ, product, List.map_cons, List.prod_cons, hh, one_mul] at ih ⊢
      exact ih
  rw [twoSteps, he, h, mul_one]

private theorem inner_entry (last : Tag) (c : Cell) (x : K)
    (hr : c.row ≠ blank) (hc : c.col ≠ blank) (hne : c.row ≠ c.col)
    (he : lower c = x-a) :
    entry last c = if c.row = last then firstCol a x
      else if c.col = last then firstRow a x else simultaneous a x := by
  have er : finish c.row = true := ite_eq_right hr
  have ec : finish c.col = true := ite_eq_right hc
  by_cases h : c.row = last
  · have h' : c.col ≠ last := by rw [← h]; exact Ne.symm hne
    have e₁ : mid last c.row = false := ite_eq_left h
    have e₂ : mid last c.col = true := (ite_eq_right h').trans ec
    rw [ite_eq_left h]
    simp only [entry, step, ratio, start, inc, upper, he, er, ec, e₁, e₂,
      firstCol, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true,
      ↓reduceIte, mul_one]
    ring
  · rw [ite_eq_right h]
    have e₁ : mid last c.row = true := (ite_eq_right h).trans er
    by_cases h' : c.col = last
    · have e₂ : mid last c.col = false := ite_eq_left h'
      rw [ite_eq_left h']
      simp only [entry, step, ratio, start, inc, upper, he, er, ec, e₁, e₂,
        firstRow, Bool.false_eq_true, and_false, and_true,
        ↓reduceIte, one_mul]
      ring
    · have e₂ : mid last c.col = true := (ite_eq_right h').trans ec
      rw [ite_eq_right h']
      simp only [entry, step, start, inc, he, er, ec, e₁, e₂, simultaneous,
        Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, ↓reduceIte, mul_one]
      ring

/-- All three old intersections, followed by any list of old cells
outside the window. d,e are counts of skipped columns, r,s skipped rows.
The long pair crosses one more column and row (the middle corner). -/
def cells (d r e s : ℕ) (cs : List Cell) :=
  ⟨top,middle,d,r⟩ :: ⟨top,bottom,d+e+1,r+s+1⟩ :: ⟨middle,bottom,e,s⟩ :: cs

private theorem outerProduct (last : Tag) (cs : List Cell)
    (hc : ∀ c ∈ cs, c.row = blank ∨ c.col = blank) :
    product (entry last) cs = outside cs := by
  unfold outside product
  rw [List.map_congr_left (fun c h => outside_entry last c (hc c h))]

private theorem expanded (last : Tag) (d r e s : ℕ) (cs : List Cell)
    (hc : ∀ c ∈ cs, c.row = blank ∨ c.col = blank) :
    let x := gap d r
    let y := gap e s
    scale (cells d r e s cs) * twoSteps last (cells d r e s cs) =
    (if top = last then firstCol a x
      else if middle = last then firstRow a x else simultaneous a x) *
    ((if top = last then firstCol a (x+y)
      else if bottom = last then firstRow a (x+y) else simultaneous a (x+y)) *
    ((if middle = last then firstCol a y
      else if bottom = last then firstRow a y else simultaneous a y) *
      outside cs)) := by
  have h₁ := inner_entry last ⟨top,middle,d,r⟩ (gap d r) (by simp)
    (by simp) (by simp) (by simp only [lower, gap]; ring)
  have h₂ := inner_entry last ⟨top,bottom,d+e+1,r+s+1⟩ (gap d r + gap e s)
    (by simp) (by simp) (by simp) (by simp only [lower, gap]; push_cast; ring)
  have h₃ := inner_entry last ⟨middle,bottom,e,s⟩ (gap e s) (by simp)
    (by simp) (by simp) (by simp only [lower, gap]; ring)
  rw [pathProduct, ← outerProduct last cs hc]
  simp only [cells, product, List.map_cons, List.prod_cons, h₁, h₂, h₃]

private theorem expandAll (d r e s : ℕ) (cs : List Cell)
    (hc : ∀ c ∈ cs, c.row = blank ∨ c.col = blank) :
    pieri (cells d r e s cs) = outside cs * paths a (gap d r) (gap e s) := by
  let t := cells d r e s cs
  calc
    _ = (a+2)*(scale t * twoSteps top t + scale t * twoSteps middle t +
        scale t * twoSteps bottom t) - 3*a*(scale t * twoSteps blank t) := by
      unfold pieri
      rw [oneStep]
      unfold t
      ring
    _ = _ := by
      unfold t
      rw [expanded top d r e s cs hc, expanded middle d r e s cs hc,
        expanded bottom d r e s cs hc, expanded blank d r e s cs hc]
      simp only [paths, reduceCtorEq, ↓reduceIte]
      ring

theorem outside_ne (cs : List Cell) : outside cs ≠ 0 := by
  induction cs with
  | nil => exact one_ne_zero
  | cons c cs ih =>
    change factor c * outside cs ≠ 0
    obtain ⟨hl,hu,_,hu',hl'⟩ := nonzero c
    apply mul_ne_zero _ ih
    unfold factor
    split
    · exact div_ne_zero hl hl'
    split
    · exact div_ne_zero hu hu'
    · exact one_ne_zero

/-- Cellwise vertical-Pieri side of Mickler 3.3, divided by the outside
hook factor. No denominator hypotheses; all four spacings are unbounded. -/
theorem fourSpacings (d r e s : ℕ) (cs : List Cell)
    (hc : ∀ c ∈ cs, c.row = blank ∨ c.col = blank) :
    pieri (cells d r e s cs) / outside cs =
      windowTable (fraction a (gap d r) (gap e s)) ∧ windowTable weight = 0 := by
  obtain ⟨hx, ux⟩ := gap_regular d r
  obtain ⟨hy, uy⟩ := gap_regular e s
  have hz := gap_regular (d+e+1) (r+s+1)
  rw [show gap (d+e+1) (r+s+1) = gap d r + gap e s by
    unfold gap; push_cast; ring] at hz
  refine ⟨?_, weight_zero⟩
  rw [expandAll d r e s cs hc, paths_eq a _ _ RatFunc.X_ne_zero hx hy hz.1 ux uy hz.2]
  exact mul_div_cancel_left₀ _ (outside_ne cs)

end

end StanleyJackNearPieri.Window
