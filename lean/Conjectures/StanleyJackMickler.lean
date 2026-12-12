import Conjectures.StanleyJackOutside
import Conjectures.StanleyJackWindow

/-!
# The four-spacing window identity for the power-sum scalar product

Any three added corners in distinct rows and columns are allowed.
The two content gaps encode the four positive differences of row
and column positions, without bounds. No Pieri or norm hypotheses.
-/

namespace StanleyJackNearPieri.Exchange
open Finset Power
open scoped Classical
noncomputable section

variable {N : ℕ}

private theorem regular {p : Rows N} {s : Finset (Fin N)} (h : Rooks p s)
    {i j : Fin N} (hi : i ∈ s) (hij : i < j) :
    Window.Regular α (pos p j-pos p i) ∧ pos p j-pos p i+α-1 ≠ 0 := by
  rw [pos_diff p h.old i j hij.le]
  let d := p j - p i
  let r := j.val - i.val
  have hd : 0 < d := Nat.sub_pos_of_lt (h.strict hi hij)
  have hr : 0 < r := Nat.sub_pos_of_lt hij
  change Window.Regular α (lin d r) ∧ lin d r+α-1 ≠ 0
  refine ⟨⟨lin_ne _ _ (by omega),?_,?_,?_,?_⟩,?_⟩
  · rw [show lin d r-α = lin (d-1) r by unfold lin; rw [Nat.cast_sub (show 1 ≤ d from hd)]; push_cast; ring]
    exact lin_ne _ _ (by omega)
  · rw [show lin d r-1 = lin d (r-1) by unfold lin; rw [Nat.cast_sub (show 1 ≤ r from hr)]; push_cast; ring]
    exact lin_ne _ _ (by omega)
  · rw [show lin d r+1 = lin d (r+1) by unfold lin; push_cast; ring]
    exact lin_ne _ _ (by omega)
  · rw [show lin d r+α = lin (d+1) r by unfold lin; push_cast; ring]
    exact lin_ne _ _ (by omega)
  · rw [show lin d r+α-1 = lin (d+1) (r-1) by
        unfold lin; rw [Nat.cast_sub (show 1 ≤ r from hr)]; push_cast; ring]
    exact lin_ne _ _ (by omega)

private theorem local_hooks (x : Q) (hx : Window.Regular α x) (_hu : x+α-1 ≠ 0) :
    Window.firstCol α x = middleFactor x * f α (α-1) x ∧
    Window.firstRow α x = middleFactor x * f α (α-1) (-x) := by
  obtain ⟨hx,hL,hU,hL',hU'⟩ := hx
  unfold Window.firstCol Window.firstRow middleFactor f
  rw [show -x-α = -(x+α) by ring,neg_mul_neg]
  constructor <;> field_simp <;> ring

def choices (x y : Q) :=
  f α (α-1) x * f α (α-1) (x+y) +
  f α (α-1) (-x) * f α (α-1) y +
  f α (α-1) (-y) * f α (α-1) (-(x+y))

private theorem table (x y : Q)
    (hx : Window.Regular α x ∧ x+α-1 ≠ 0)
    (hy : Window.Regular α y ∧ y+α-1 ≠ 0)
    (hz : Window.Regular α (x+y) ∧ x+y+α-1 ≠ 0) :
    middleFactor x * middleFactor y * middleFactor (x+y) *
        ((α+2)*choices x y - 3*α) =
      windowTable (Window.fraction α x y) := by
  obtain ⟨e₁,e₂⟩ := local_hooks x hx.1 hx.2
  obtain ⟨e₃,e₄⟩ := local_hooks y hy.1 hy.2
  obtain ⟨e₅,e₆⟩ := local_hooks _ hz.1 hz.2
  rw [← Window.paths_eq α x y alpha_generic.nonzero hx.1 hy.1 hz.1 hx.2 hy.2 hz.2,
    Window.paths,e₁,e₂,e₃,e₄,e₅,e₆]
  change _ = (α+2) *
    (middleFactor x*f α (α-1) x*(middleFactor (x+y)*f α (α-1) (x+y))*middleFactor y +
     middleFactor x*f α (α-1) (-x)*(middleFactor y*f α (α-1) y)*middleFactor (x+y) +
     middleFactor y*f α (α-1) (-y)*(middleFactor (x+y)*f α (α-1) (-(x+y)))*middleFactor x) -
    3*α*middleFactor x*middleFactor y*middleFactor (x+y)
  unfold choices
  ring

private theorem three (u v w : Fin N) (hu : u < v) (hv : v < w) :
    ({u,v,w} : Finset (Fin N)).card = 3 := by
  simp [hu.ne,hv.ne,(hu.trans hv).ne]

private theorem triple_terms (x : Point N) (u v w : Fin N) (hu : u < v) (hv : v < w) :
    ∑ t ∈ ({u,v,w} : Finset (Fin N)), ratioTerm x {u,v,w} t =
      choices (x w-x v) (x v-x u) := by
  have hw := hu.trans hv
  have e₁ : ({u,v,w} : Finset (Fin N)).erase u = {v,w} := by
    rw [erase_insert (by simp [hu.ne,hw.ne])]
  have e₂ : ({u,v,w} : Finset (Fin N)).erase v = {u,w} := by
    rw [erase_insert_of_ne hu.ne,erase_insert (by simp [hv.ne])]
  have e₃ : ({u,v,w} : Finset (Fin N)).erase w = {u,v} := by
    rw [erase_insert_of_ne hw.ne,erase_insert_of_ne hv.ne]; simp
  rw [sum_insert (by simp [hu.ne,hw.ne]),sum_insert (by simp [hv.ne]),sum_singleton]
  unfold ratioTerm choices
  rw [e₁,e₂,e₃]
  simp only [interact,prod_insert (show u ∉ ({w} : Finset _) by simp [hw.ne]),
    prod_insert (show u ∉ ({v} : Finset _) by simp [hu.ne]),
    prod_insert (show v ∉ ({w} : Finset _) by simp [hv.ne]),prod_singleton]
  rw [show x w-x v+(x v-x u) = x w-x u by ring,
      neg_sub,neg_sub,neg_sub]
  ring

private theorem inside_three (p : Rows N) (u v w : Fin N) (hu : u < v) (hv : v < w) :
    (∏ j ∈ ({u,v,w} : Finset (Fin N)), insideRow p {u,v,w} j) =
      middleFactor (pos p w-pos p v) * middleFactor (pos p v-pos p u) *
        middleFactor (pos p w-pos p v + (pos p v-pos p u)) := by
  have hw := hu.trans hv
  rw [show pos p w-pos p v+(pos p v-pos p u) = pos p w-pos p u by ring]
  simp [insideRow,hu.ne,hv.ne,hw.ne,hu,hv,hw,not_lt_of_ge hu.le,
    not_lt_of_ge hv.le,not_lt_of_ge hw.le]
  ring

private theorem reduce_three (n : ℕ) {p : Rows N} (hp : p ∈ shapes N n)
    (s : Finset (Fin N)) (hs : s.card = 3) (h : Rooks p s)
    (hn : 1+2+n+(1+2+n) ≤ N) :
    let q := addBoxes p s
    let J := scaled (1+2+n) q
    scalar α (Power.mul (near α 1) (scaled n p)) J /
        (scalar α J J * outsideHooks p s) =
      (∏ j ∈ s, insideRow p s j) *
        ((α+2)*(∑ t ∈ s, ratioTerm (pos p) s t) - 3*α) := by
  let q := addBoxes p s
  have hq : q ∈ shapes N (1+2+n) := mem_shapes.mpr ⟨h.new,by
    unfold q; rw [boxes_add,hs,(mem_shapes.mp hp).2]; omega⟩
  have he := strip_window h
  have hh : H p * U p s = outsideHooks p s * (∏ j ∈ s, insideRow p s j) * H q := by
    rw [← he]
    unfold q
    have hu := H_ne (addBoxes p s)
    field_simp
  dsimp only
  rw [near_pieri 1 n hp hq hn,scaled_norm _ hn hq,strip_formula p h.old s (1+1) hs,
    strip_add _ _ _ hs]
  have h₁ := H_ne (addBoxes p s)
  have h₂ := H'_ne (addBoxes p s)
  have h₃ := outside_ne p s
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)).mpr
  norm_num
  unfold q at hh
  linear_combination H' (addBoxes p s) *
    ((α+2)*(∑ t ∈ s, ratioTerm (pos p) s t) - 3*α) * hh

/-- All shapes with three corners in different rows and columns,
over ℚ(α). u is the bottom row; w is the top row. -/
theorem mickler (n : ℕ) {p : Rows N} (hp : p ∈ shapes N n)
    (u v w : Fin N) (hu : u < v) (hv : v < w)
    (h : Rooks p {u,v,w}) (hn : 1+2+n+(1+2+n) ≤ N) :
    let q := addBoxes p {u,v,w}
    let J := scaled (1+2+n) q
    scalar α (Power.mul (near α 1) (scaled n p)) J /
        (scalar α J J * outsideHooks p {u,v,w}) =
      windowTable (Window.fraction α (pos p w-pos p v) (pos p v-pos p u)) ∧
        windowTable Window.weight = 0 := by
  have hx := regular h (by simp : v ∈ ({u,v,w} : Finset _)) hv
  have hy := regular h (by simp : u ∈ ({u,v,w} : Finset _)) hu
  have hz := regular h (by simp : u ∈ ({u,v,w} : Finset _)) (hu.trans hv)
  rw [show pos p w-pos p u = pos p w-pos p v+(pos p v-pos p u) by ring] at hz
  refine ⟨?_,Window.weight_zero⟩
  rw [reduce_three n hp _ (three u v w hu hv) h hn,inside_three _ _ _ _ hu hv,
    triple_terms _ _ _ _ hu hv,table _ _ hx hy hz]

end
end StanleyJackNearPieri.Exchange
