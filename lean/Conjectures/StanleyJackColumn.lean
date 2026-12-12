import Conjectures.StanleyJackGroups
import Conjectures.StanleyJackBulk
import Conjectures.StanleyJackNearPieri

/-! The reduction to K for arbitrary height and group count, and the first three kernels. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Three (natPoly natural)

def groupKernel (C : Finset ℕ) (h : ℕ → ℕ) (x : ℕ → Q) :=
  let m := (∑ c ∈ C, (h c:Q))
  tags C h x * ((α-1+m) * (∑ c ∈ C, pathT C h x c) - m)

/-- The quotient left over from the kernel is a product of actual
hooks, the factorial and one α. -/
theorem kernel_reduction (r n : ℕ) {p : Rows N} (s : Finset (Fin N))
    (hp : p ∈ shapes N n) (hq : addBoxes p s ∈ shapes N (r+2+n))
    (hn : r+2+n+(r+2+n) ≤ N) :
    Leaves (Power.scalar α (Power.mul (Power.near α r) (scaled n p))
        (scaled (r+2+n) (addBoxes p s)))
      (groupKernel (s.image p) (height p s) (anchor p s)) := by
  have B : Band p s := ⟨(mem_shapes.mp hp).1,(mem_shapes.mp hq).1⟩
  have hs : s.card = r+2 := by
    have := boxes_add p s
    have := (mem_shapes.mp hp).2
    have := (mem_shapes.mp hq).2
    omega
  obtain ⟨a,ha,he⟩ := B.bulk
  refine ⟨(Nat.factorial r:Q)*a*α,natPoly.mul_mem (natPoly.mul_mem
    (natural _) ha) Three.alpha_mem,?_⟩
  rw [near_pieri _ _ hp hq hn,strip_formula p B.old s (r+1) hs,strip_add p s _ hs,
    B.grouped,groupKernel,← Nat.cast_sum,B.mass,hs]
  push_cast
  let T := ∑ c ∈ s.image p, pathT (s.image p) (height p s) (anchor p s) c
  calc
    _ = (Nat.factorial r:Q) * (H p * H' (addBoxes p s) * U p s) * α *
        ((α-1+(r+2))*T-(r+2)) := by unfold T; ring
    _ = _ := by rw [he]; unfold T; ring

variable {h : ℕ → ℕ} {x : ℕ → Q}

theorem one_group (c : ℕ) : groupKernel {c} h x ∈ natPoly := by
  simp [groupKernel,tags,leftTags,rightTags,pathT,spanQ]
  have hn : α-1+(h c:Q) ≠ 0 := by
    intro he
    apply alpha_generic 1 (h c)
    push_cast
    exact eq_of_sub_eq_zero (by rw [show 1-((h c:Q)+α) = -(α-1+h c) by ring,he,neg_zero])
  rw [mul_div_cancel₀ _ hn,sub_self,mul_zero]
  exact natPoly.zero_mem

private theorem kpair (b i j u v y : Q) (hu : u ≠ 0) (hv : v ≠ 0)
    (hy : y ≠ 0) (h₁ : y-v ≠ 0) (h₂ : y+u ≠ 0) :
    (y-v)*((y+u)*u)*v * ((b+(i+j)) *
      (i/u * Three.interaction b j v y +
       j/v * Three.interaction b i u (-y)) - (i+j)) =
    ((b+i+j)*(i*v*(y+u)*(y-j)*(y-b) + j*u*(y-v)*(y+i)*(y+b)) -
      (i+j)*y*u*v*(y-v)*(y+u))/y := by
  unfold Three.interaction
  rw [show -y-u = -(y+u) by ring,neg_mul_neg]
  field_simp
  ring

theorem two_groups {c d : ℕ} (hcd : d<c) (hs : Separated {c,d} h x) :
    groupKernel {c,d} h x ∈ natPoly := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (hs.1 c (by simp)).ne'
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (hs.1 d (by simp)).ne'
  obtain ⟨a,b,he⟩ := hs.2 c (by simp) d (by simp) hcd
  let y := x c-x d
  have hu : spanQ h c = α+i := by unfold spanQ; rw [hi]; push_cast; ring
  have hv : spanQ h d = α+j := by unfold spanQ; rw [hj]; push_cast; ring
  have hl : y-spanQ h d = lin a (b+1) := by unfold y; rw [he]; unfold lin; push_cast; ring
  have h₁ : y - spanQ h d ≠ 0 := by rw [hl]; exact lin_ne _ _ (by omega)
  have hy : y ≠ 0 := by
    rw [show y = lin (a+1) (b+1+j) by unfold y; rw [he,hv]; unfold lin; push_cast; ring]
    exact lin_ne _ _ (by omega)
  have h₂ : y + spanQ h c ≠ 0 := by
    rw [show y+spanQ h c = lin (a+2) (b+1+j+i) by
      unfold y; rw [he,hv,hu]; unfold lin; push_cast; ring]
    exact lin_ne _ _ (by omega)
  have hk := kpair (α-1) (h c) (h d) (spanQ h c) (spanQ h d) y
    (by rw [hu]; exact alpha_generic.ne_neg i)
    (by rw [hv]; exact alpha_generic.ne_neg j) hy h₁ h₂
  have ha : groupKernel {c,d} h x = twoCore α i j (lin a b) := by
    simp [groupKernel,tags,leftTags,rightTags,pathT,hcd.ne.symm,
      hcd,hcd.not_ge,hcd.not_gt,hcd.le,erase_insert_of_ne]
    rw [show x d-x c = -y by unfold y; ring]
    change (y-spanQ h d)*(spanQ h c*(y+spanQ h c))*spanQ h d * _ = _
    rw [mul_comm (spanQ h c),hk,div_eq_iff hy]
    have hw : y = α+j+1+lin a b := by unfold y; rw [he,hv]; ring
    rw [hw,hu,hv,hi,hj]
    push_cast
    convert twoColumnIdentity α (i:Q) j (lin a b) using 1 <;> ring
  rw [ha]
  have hα : α ∈ natPoly := Three.alpha_mem
  have ht := lin_mem a b
  have hh : (2:Q) ∈ natPoly := by simp
  unfold twoCore
  repeat' first | assumption | apply natPoly.mul_mem | apply natPoly.add_mem |
    apply natPoly.one_mem | apply natural

set_option maxHeartbeats 850000 in
theorem three_groups {c d e : ℕ} (hcd : d<c) (hde : e<d)
    (hs : Separated {c,d,e} h x) :
    groupKernel {c,d,e} h x ∈ natPoly := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (hs.1 c (by simp)).ne'
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (hs.1 d (by simp)).ne'
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (hs.1 e (by simp)).ne'
  obtain ⟨a,b,hx⟩ := hs.2 c (by simp) d (by simp) hcd
  obtain ⟨f,g,hy⟩ := hs.2 d (by simp) e (by simp) hde
  have hce := hde.trans hcd
  have hw : groupKernel {c,d,e} h x = Three.kernel (α-1) (h c) (h d) (h e)
      (x c-x d) (x d-x e) := by
    simp [groupKernel,tags,leftTags,rightTags,pathT,hcd.ne.symm,hde.ne.symm,
      hce.ne.symm,hcd,hcd.not_ge,hcd.not_gt,hcd.le,
      hce,hce.not_ge,hce.not_gt,hce.le,hde,hde.not_ge,hde.not_gt,hde.le,
      erase_insert_of_ne]
    unfold Three.kernel
    dsimp only [Three.term,Three.bulk,Three.crossPair,spanQ]
    rw [show x c-x e = (x c-x d)+(x d-x e) by ring,
      show x d-x c = -(x c-x d) by ring,show x e-x d = -(x d-x e) by ring,
      show x e-x c = -((x c-x d)+(x d-x e)) by ring]
    simp only [neg_neg]
    rw [show -((x c-x d)+(x d-x e))+(α-1+(h e:Q)) =
      -((x c-x d)+(x d-x e)-(α-1+(h e:Q))) by ring,
      show -((x c-x d)+(x d-x e))-(α-1+(h c:Q)) =
      -((x c-x d)+(x d-x e)+(α-1+(h c:Q))) by ring,neg_mul_neg]
    congr 1
    · simp only [mul_assoc,mul_left_comm,mul_comm]
    · ring
  rw [hw,hx,hy]
  unfold spanQ
  rw [hi,hj,hk]
  push_cast
  exact Three.kernel_positive i j k a b f g

end
end StanleyJackNearPieri.Exchange
