import Conjectures.StanleyJackFour
import Conjectures.StanleyJackRookCheck

/-! A subtraction-free result from the packed identity for four corners. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Three (natPoly)
open Packed

namespace Four

private theorem eqSpec (r s t : Q) :
    let x := 1+r+α
    let y := 1+s+α
    let z := 1+t+α
    cleared x y z (x+y) (y+z) (x+y+z) = spec α r s t := by
  let X (g : Q) := 1+g+α
  have he (g : Q) : E (X g) = (X g+1)*(g+2*α) := by unfold E X; ring
  have hl (g : Q) : L (X g) = (g+α)*(g+2) := by unfold L X; ring
  have hd (g : Q) : X g - α = 1+g := add_sub_cancel_right ..
  change cleared (X r) (X s) (X t) (X r+X s) (X s+X t) (X r+X s+X t) = _
  rw [show X r+X s+X t = X (2+r+s+t+2*α) by unfold X; ring,
    show X r+X s = X (1+r+s+α) by unfold X; ring,
    show X s+X t = X (1+s+t+α) by unfold X; ring]
  simp only [cleared,he,hl,hd]
  rfl

private theorem checked (a r s t : Q)
    (ha : a ∈ natPoly) (hr : r ∈ natPoly) (hs : s ∈ natPoly) (ht : t ∈ natPoly) :
    ∃ k ∈ natPoly, (spec a r s t).1 = (spec a r s t).2.1 + (spec a r s t).2.2 * k := by
  let x := mono a r s t
  have h (i : Vec) : x i ∈ natPoly :=
    natPoly.mul_mem (natPoly.mul_mem (natPoly.mul_mem
      (natPoly.pow_mem ha _) (natPoly.pow_mem hr _)) (natPoly.pow_mem hs _))
        (natPoly.pow_mem ht _)
  have he := certificate natPoly x (mono_zero ..) (mono_mul a r s t) h rook_safe
  have hval : (Circuit.value x table.1,Circuit.value x table.2.1,
      Circuit.value x table.2.2) = spec a r s t := by
    have h₁ : x (1,0,0,0) = a := by simp [x,mono]
    have h₂ : x (0,1,0,0) = r := by simp [x,mono]
    have h₃ : x (0,0,1,0) = s := by simp [x,mono]
    have h₄ : x (0,0,0,1) = t := by simp [x,mono]
    have hadd (u v : Circuit) : Circuit.value x (u+v) = Circuit.value x u + Circuit.value x v := rfl
    have hmul (u v : Circuit) : Circuit.value x (u*v) = Circuit.value x u * Circuit.value x v := rfl
    have hc (i : Vec) : Circuit.value x (.atom i) = x i := rfl
    have he1 : Circuit.value x 1 = 1 := by change (↑(1:ℕ):Q) = 1; simp
    have he2 : Circuit.value x 2 = 2 := by change (↑(2:ℕ):Q) = 2; simp
    have he3 : Circuit.value x 3 = 3 := by change (↑(3:ℕ):Q) = 3; simp
    have he4 : Circuit.value x 4 = 4 := by change (↑(4:ℕ):Q) = 4; simp
    simp only [table,spec,hadd,hmul,hc,h₁,h₂,h₃,h₄,he1,he2,he3,he4]
  rw [← hval]
  exact he

theorem positive (r s t : Q)
    (hr : r ∈ natPoly) (hs : s ∈ natPoly) (ht : t ∈ natPoly)
    (hx : OK (1+r+α)) (hy : OK (1+s+α)) (hz : OK (1+t+α)) :
    let x := 1+r+α
    let y := 1+s+α
    let z := 1+t+α
    raw x y z (x+y) (y+z) (x+y+z) ∈ natPoly := by
  have hadd {x y : Q} (h : OK x) (k : OK y) : OK (x+y) := by
    unfold OK
    rw [add_sub_assoc,add_assoc x y α]
    exact ⟨h.2.1.add k.1,h.2.1.add k.2.1,h.2.1.add k.2.2⟩
  have hu := hadd hx hy
  have hv := hadd hy hz
  have hw := hadd hu hz
  obtain ⟨k,hk,h⟩ := checked α r s t Three.alpha_mem hr hs ht
  rw [← eqSpec r s t] at h
  have he := clear hx hy hz hu hv hw
  rw [h,add_sub_cancel_left,mul_left_comm (α^3)] at he
  have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero hx.2.1.ne hy.2.1.ne) hz.2.1.ne) hu.2.1.ne) hv.2.1.ne) hw.2.1.ne
  have heq := mul_left_cancel₀ hn he
  dsimp only
  rw [heq]
  exact natPoly.mul_mem (natPoly.pow_mem Three.alpha_mem 3) hk

end Four

end
end StanleyJackNearPieri.Exchange
