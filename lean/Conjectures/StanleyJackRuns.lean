import Conjectures.StanleyJackKernel

/-!
# From column products to the three-group kernel

Keep the cell factors of §3 as quotients of b-hooks. The first
products run up the chosen column; a group earlier in row order
contributes a whole run, a group later contributes just the one cell.
This file starts *after* locating those intersections and setting
aside the other bulk hooks.
-/

namespace StanleyJackNearPieri.Three

noncomputable section

open Finset

/-- Ratio of lower to upper hook, parametrized by the lower hook. -/
def ratio (x : K) := x/(x+(alpha-1))

def run (x : K) (n : ℕ) :=
  ∏ i ∈ range n, ratio (x+i+1) / ratio (x+i)

private theorem addNat {x : K} (hx : Good x) (n : ℕ) : Good (x+n) := by
  obtain ⟨i,j,rfl,h⟩ := hx
  exact ⟨i,j+n,by push_cast; ring,by omega⟩

theorem telescope (x : K) (n : ℕ) (hx : Good x) (hb : Good (x+(alpha-1))) :
    run x n = ratio (x+n) / ratio x := by
  have hn (k : ℕ) : ratio (x+k) ≠ 0 := by
    unfold ratio
    rw [add_right_comm x (k : K)]
    exact div_ne_zero (addNat hx k).ne (addNat hb k).ne
  induction n with
  | zero =>
    have h : ratio x ≠ 0 := by simpa using hn 0
    simp [run, div_self h]
  | succ n ih =>
    unfold run at *
    rw [prod_range_succ, ih, Nat.cast_succ, ← add_assoc x]
    have h := hn n
    rw [div_mul_div_comm, mul_comm (ratio (x+n)), mul_div_mul_right _ _ h]

theorem sameColumn (i : ℕ) :
    run 1 i = alpha * (((i : K)+1)/(alpha-1+(i+1))) := by
  have h₁ : Good 1 := ⟨0,1,by simp,by decide⟩
  have h₂ : Good (1+(alpha-1)) := ⟨1,0,by simp,by decide⟩
  rw [telescope _ _ h₁ h₂]
  unfold ratio
  rw [show (1:K)+i+(alpha-1)=alpha-1+(i+1) by ring,
    show 1+(alpha-1)=alpha by ring, div_div_eq_mul_div]
  ring

/-- A group of i+1 rows above the chosen last box. -/
theorem earlier (x : K) (i : ℕ) (hx : Good x) (hb : Good (x+(alpha-1))) :
    run x (i+1) = interaction (alpha-1) (i+1) (alpha-1+(i+1)) (-x) := by
  rw [telescope _ _ hx hb]
  unfold ratio interaction
  rw [div_div_eq_mul_div]
  push_cast
  rw [show -x-(alpha-1+((i:K)+1)) = -(x+(i+1)+(alpha-1)) by ring,
      neg_mul_neg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- At the one intersection below the chosen group the leg changes
by the full height at once. -/
def laterFactor (x : K) (i : ℕ) :=
  let L := x-(alpha-1+(i+1))
  ratio (L+(i+1)) / ratio L

theorem later (x : K) (i : ℕ) :
    laterFactor x i = interaction (alpha-1) (i+1) (alpha-1+(i+1)) x := by
  unfold laterFactor ratio interaction
  rw [div_div_eq_mul_div]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The three actual runs of §3, before telescoping, with the D hooks
of §2; excludes the remaining bulk hooks and the factorial. -/
def runs (i j k : ℕ) (x y : K) :=
  let h := (i:K)+1
  let l := (j:K)+1
  let m := (k:K)+1
  let b := alpha-1
  let u := b+h
  let v := b+l
  let w := b+m
  let Z := x+y
  let D := u*v*w*crossPair x u v*crossPair y v w*crossPair Z u w
  D*((b+h+l+m)*
    (run 1 i * laterFactor x j * laterFactor Z k +
     run 1 j * laterFactor y k * run x (i+1) +
     run 1 k * run Z (i+1) * run y (j+1)) - (h+l+m)*alpha)

private theorem collect (b h l m u v w x y : K) :
    let Z := x+y
    let D := u*v*w*crossPair x u v*crossPair y v w*crossPair Z u w
    D*((b+h+l+m)*
     (alpha*(h/u)*interaction b l v x*interaction b m w Z +
      alpha*(l/v)*interaction b m w y*interaction b h u (-x) +
      alpha*(m/w)*interaction b h u (-Z)*interaction b l v (-y)) - (h+l+m)*alpha) =
    alpha*(bulk u v w (crossPair x u v) (crossPair y v w) (crossPair (-Z) w u) *
     ((b+h+l+m)*(term b h l m u v w x (-Z) + term b l m h v w u y x +
      term b m h l w u v (-Z) y) - (h+l+m))) := by
  dsimp only [term, bulk]
  rw [neg_neg, show crossPair (-(x+y)) w u = crossPair (x+y) u w by
    unfold crossPair; ring]
  ring

theorem runs_eq (i j k : ℕ) (x y : K) (hx : Good x) (hy : Good y)
    (hu : Good (x+(alpha-1))) (hv : Good (y+(alpha-1))) :
    runs i j k x y = alpha * kernel (alpha-1) (i+1) (j+1) (k+1) x y := by
  have hw : Good (x+y+(alpha-1)) := by rw [add_assoc]; exact hx.add hv
  unfold runs
  dsimp only
  rw [sameColumn i, sameColumn j, sameColumn k, later, later, later,
    earlier x _ hx hu, earlier y _ hy hv, earlier (x+y) _ (hx.add hy) hw]
  exact collect (alpha-1) (i+1) (j+1) (k+1)
    (alpha-1+(i+1)) (alpha-1+(j+1)) (alpha-1+(k+1)) x y

private theorem adjacent (c d j : ℕ) :
    let x := 1+spacing c d+(alpha-1+((j:K)+1))
    Good x ∧ Good (x+(alpha-1)) := by
  unfold spacing
  exact ⟨⟨c+1,d+j+1,by push_cast; ring, by omega⟩,
    ⟨c+2,d+j,by push_cast; ring, by omega⟩⟩

theorem runs_positive (i j k c d e f : ℕ) :
    let x := 1+spacing c d+(alpha-1+((j:K)+1))
    let y := 1+spacing e f+(alpha-1+((k:K)+1))
    runs i j k x y ∈ natPoly := by
  obtain ⟨hx,hu⟩ := adjacent c d j
  obtain ⟨hy,hv⟩ := adjacent e f k
  dsimp only
  rw [runs_eq i j k _ _ hx hy hu hv]
  exact natPoly.mul_mem alpha_mem (kernel_positive i j k c d e f)

end
end StanleyJackNearPieri.Three
