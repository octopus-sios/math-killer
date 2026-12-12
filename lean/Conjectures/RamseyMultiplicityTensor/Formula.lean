import Conjectures.RamseyMultiplicityTensor.Whole
import Conjectures.RamseyMultiplicityTensor.Expansion
import Conjectures.RamseyMultiplicityTensor.Product

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
noncomputable section
namespace RamseyTensor
open Finset
set_option linter.unusedSectionVars false

/-- Both colours of the rooted statistic; blue is the second summand. -/
def rooted {G : Type} [Fintype G] [AddCommGroup G] (p : G → ℝ) :=
  let b := fun i => 1 - p i
  K p p p p p p + K b b b b b b

private theorem signed {G : Type} [Fintype G] [AddCommGroup G]
    (w : G → ℝ) (hw : Sym w) :
    32 * rooted (fun i => (1-w i)/2) =
    1 + 15 * (A w)^2 + 12 * A w * K w w U w U U +
    3 * K w w U U w w + K w w w w w w := by
  let r := fun i => (1 - w i)/2
  have red' : r = fun i => (1/2:ℝ) * U i + (-1/2:ℝ) * w i := by
    funext; unfold r U; ring
  have blue' : (fun i => 1 - r i) = fun i => (1/2:ℝ) * U i + (1/2:ℝ) * w i := by
    funext; unfold r U; ring
  change 32 * rooted r = _
  unfold rooted
  dsimp only
  rw [blue', red', expand us hw, expand us hw, ones, two w, matchPair w, paw w]
  ring

variable {n : ℕ}

def mix (f : Y n → ℝ) (i : V n) := 1 * ten q sig i + (-2) * ten (m f) pt i
def weight (f : Y n → ℝ) (i : V n) := (1 - mix f i)/2

theorem ws (f : Y n → ℝ) : Sym (weight f) := by
  intro i
  simp only [weight, mix, ten, Prod.fst_neg, Prod.snd_neg, ss _, ps _]
  rfl

/-- p,j,h,r,k,e,c,F are sparse statistics; c combines two square counts. -/
def value (p j h r k e c F : ℝ) :=
  let u := (-1/8+2*p)/3
  (1 + 15*u^2 + 12*u*((5/64+12*h+8*r)/9)
    + 3*((11/64-40*p/64+72*j+32*k)/27)
    + ((-13+36*p-48*p^2+32*r)/8+36*h-32*k-96*p*h+192*e+48*c+64*F)/27)/32

theorem reduction {f : Y n → ℝ} (hf : Support f) :
    rooted (weight f) =
    value (A f) (J f) (H f) (R f) (L f) (E f) (C f + B f) (K f f f f f f) := by
  have ha : Sym (ten (q (n := n)) sig) := Sym.ten (fun _ => rfl) ss
  have hb : Sym (ten (m f) pt) := Sym.ten (fun _ => rfl) ps
  have hw : Sym (mix f) := by intro i; unfold mix; rw [ha i, hb i]
  have hz := signed (mix f) hw
  change 32 * rooted (weight f) = _ at hz
  have mu : A (mix f) = (-1/8 + 2*A f)/3 := by
    unfold mix
    rw [Aadd, Amul, Amul, Aten, Aten, Aq, Asig, Apt, hf.am]
    ring
  rw [mu] at hz
  unfold mix at hz
  rw [expandT ha hb, expandC ha hb, expand ha hb] at hz
  simp only [uten (G := Y n) (D := Z), Kten,
    z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20,
    y0, y1 hf, y2 hf, y3 hf, y4, y5, y6 hf, y7 hf, y8 hf, y9 hf, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19 hf, y20 hf] at hz
  unfold value
  linarith only [hz]

end RamseyTensor
