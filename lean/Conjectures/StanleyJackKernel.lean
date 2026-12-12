import Conjectures.StanleyJackThreePositive
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.FieldSimp

/-! The three-column kernel as a rational function. No divisibility or
coefficientwise sign argument is inferred from dividing polynomials. -/

namespace StanleyJackNearPieri.Three

variable {R : Type*} [Field R]

/-- Difference from the chosen last group to the other group.
The sign of d determines which of the two kinds of interactions occurs. -/
def interaction (b k v d : R) := (d-k)*(d-b)/(d*(d-v))

def term (b h k l u v w x z : R) :=
  h/u * interaction b k v x * interaction b l w (-z)

/-- D ((b+m)Σ Tᵢ − m) from (3), x and y the successive differences. -/
def kernel (b h k l x y : R) :=
  let u := b+h
  let v := b+k
  let w := b+l
  let z := -(x+y)
  bulk u v w (crossPair x u v) (crossPair y v w) (crossPair z w u) *
    ((b+h+k+l)*(term b h k l u v w x z +
      term b k l h v w u y x + term b l h k w u v z y) - (h+k+l))

private theorem path_eq (b h k l u v w x y z Q : R)
    (hu : u ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) (hv : x-v ≠ 0) (hw : z+w ≠ 0) :
    x*y*z*bulk u v w (crossPair x u v) Q (crossPair z w u) *
      term b h k l u v w x z = path b h k l u v w x y z Q := by
  have he : interaction b l w (-z) = (z+l)*(z+b)/(z*(z+w)) := by
    unfold interaction
    rw [show -z-l = -(z+l) by ring, show -z-b = -(z+b) by ring,
      show -z-w = -(z+w) by ring, neg_mul_neg, neg_mul_neg]
  unfold term
  rw [he]
  unfold interaction bulk crossPair path
  field_simp

private theorem scaleRows (M m V D t s r A B C : R)
    (h₁ : V*D*t = A) (h₂ : V*D*s = B) (h₃ : V*D*r = C) :
    V*(D*(M*(t+s+r)-m)) = M*(A+B+C)-m*V*D := by
  rw [← h₁, ← h₂, ← h₃]; ring

theorem kernel_cleared (b h k l x y : R)
    (hu : b+h ≠ 0) (hv : b+k ≠ 0) (hw : b+l ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : -(x+y) ≠ 0)
    (h₁ : x+(b+h) ≠ 0) (h₂ : x-(b+k) ≠ 0)
    (h₃ : y+(b+k) ≠ 0) (h₄ : y-(b+l) ≠ 0)
    (h₅ : -(x+y)+(b+l) ≠ 0) (h₆ : -(x+y)-(b+h) ≠ 0) :
    x*y*(-(x+y))*kernel b h k l x y = cleared b h k l x y := by
  let u := b+h
  let v := b+k
  let w := b+l
  let z := -(x+y)
  let P := crossPair x u v
  let Q := crossPair y v w
  let T := crossPair z w u
  unfold kernel cleared
  dsimp only
  rw [show (h+k+l)*x*y*z = (h+k+l)*(x*y*z) by ring]
  apply scaleRows
  · exact path_eq b h k l u v w x y z Q hu hx hz h₂ h₅
  · rw [show x*y*z = y*z*x by ring,
        show bulk u v w P Q T = bulk v w u Q T P by unfold bulk; ring]
    exact path_eq b k l h v w u y z x T hv hy hx h₄ h₁
  · rw [show x*y*z = z*x*y by ring,
        show bulk u v w P Q T = bulk w u v T P Q by unfold bulk; ring]
    exact path_eq b l h k w u v z x y P hw hz hy h₆ h₃

noncomputable section

abbrev K := RatFunc ℚ

def natPoly : Subsemiring K where
  carrier := {x | ∃ f : Polynomial ℕ,
    Polynomial.eval₂RingHom (Nat.castRingHom K) (RatFunc.X : K) f = x}
  zero_mem' := ⟨0,map_zero _⟩
  one_mem' := ⟨1,map_one _⟩
  add_mem' := by
    rintro x y ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f+g,map_add ..⟩
  mul_mem' := by
    rintro x y ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f*g,map_mul ..⟩

def alpha : K := RatFunc.X

theorem alpha_mem : alpha ∈ natPoly := ⟨Polynomial.X, by simp [alpha]⟩

/-- Linear form with nonnegative integral coefficients and positive
value at one. -/
def Good (x : K) := ∃ i j : ℕ, x = alpha*i + j ∧ 0 < i+j

theorem Good.ne {x : K} (h : Good x) : x ≠ 0 := by
  obtain ⟨i,j,rfl,hij⟩ := h
  have ht : (Polynomial.X : Polynomial ℚ)*i + (j : Polynomial ℚ) ≠ 0 := by
    intro he
    have hc := congrArg (Polynomial.eval (1:ℚ)) he
    have hp : (0:ℚ) < i + j := by exact_mod_cast hij
    exact hp.ne' (by simpa using hc)
  simpa only [map_add, map_mul, map_natCast, RatFunc.algebraMap_X, alpha]
    using RatFunc.algebraMap_ne_zero ht

theorem Good.add {x y : K} (hx : Good x) (hy : Good y) : Good (x+y) := by
  obtain ⟨i,j,rfl,hij⟩ := hx
  obtain ⟨r,s,rfl,hrs⟩ := hy
  exact ⟨i+r,j+s,by push_cast; ring,by omega⟩

def spacing (c d : ℕ) := alpha*c+d

theorem natural (n : ℕ) : (n : K) ∈ natPoly :=
  ⟨(n : Polynomial ℕ), map_natCast _ _⟩

theorem space_mem (c d : ℕ) : spacing c d ∈ natPoly :=
  natPoly.add_mem (natPoly.mul_mem alpha_mem (natural c))
    (natural d)

private theorem good_space (c d : ℕ) : Good (1+spacing c d) :=
  ⟨c,d+1,by unfold spacing; push_cast; ring,by omega⟩

private theorem good_height (i : ℕ) : Good (alpha-1+((i:K)+1)) :=
  ⟨1,i,by push_cast; ring,by omega⟩

/-- Positions differ by 1+v plus excess gap αc+d. Here i,j,k are
excess heights and c,d,e,f are arbitrary excess spacings. -/
theorem kernel_positive (i j k c d e f : ℕ) :
    let x := 1+spacing c d+(alpha-1+((j:K)+1))
    let y := 1+spacing e f+(alpha-1+((k:K)+1))
    kernel (alpha-1) (i+1) (j+1) (k+1) x y ∈ natPoly := by
  let b := alpha-1
  let u := b+((i:K)+1)
  let v := b+((j:K)+1)
  let w := b+((k:K)+1)
  let x := 1+spacing c d+v
  let y := 1+spacing e f+w
  have hu := good_height i
  have hv := good_height j
  have hw := good_height k
  have hr := good_space c d
  have hs := good_space e f
  have hx : Good x := hr.add hv
  have hy : Good y := hs.add hw
  have hz : -(x+y) ≠ 0 := neg_ne_zero.mpr (hx.add hy).ne
  have h₁ : x-v ≠ 0 := by unfold x; rw [add_sub_cancel_right]; exact hr.ne
  have h₂ : y-w ≠ 0 := by unfold y; rw [add_sub_cancel_right]; exact hs.ne
  have h₃ : -(x+y)+w ≠ 0 := by
    rw [show -(x+y)+w = -(x+(1+spacing e f)) by unfold y; ring]
    exact neg_ne_zero.mpr (hx.add hs).ne
  have h₄ : -(x+y)-u ≠ 0 := by
    rw [show -(x+y)-u = -(x+y+u) by ring]
    exact neg_ne_zero.mpr ((hx.add hy).add hu).ne
  obtain ⟨L,hL,hE⟩ := threeColumnIdentity natPoly alpha i j k (spacing c d) (spacing e f)
    alpha_mem (natural _) (natural _) (natural _)
    (space_mem ..) (space_mem ..)
  have he := kernel_cleared b (i+1) (j+1) (k+1) x y hu.ne hv.ne hw.ne
    hx.ne hy.ne hz (hx.add hu).ne h₁ (hy.add hv).ne h₂ h₃ h₄
  have heq := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hx.ne hy.ne) hz) (he.trans hE)
  change kernel b (i+1) (j+1) (k+1) x y ∈ natPoly
  rw [heq]
  exact hL

end
end StanleyJackNearPieri.Three
