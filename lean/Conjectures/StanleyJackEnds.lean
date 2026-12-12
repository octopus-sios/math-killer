import Conjectures.StanleyJackJoin

/-! Matching the two-pair calculation with the actual four-group kernel. -/

namespace StanleyJackNearPieri.Exchange.Twin
open Three (Good natPoly interaction)
noncomputable section


private theorem shift (h t : Q) :
    interaction (α-1) h (α-1+h) (-t) = interaction (α-1) h (α-1+h) (t+(α-1+h)) := by
  unfold interaction
  congr 1 <;> ring

def raw (i j k l u v w z x y s t r m : Q) :=
  let f := interaction (α-1)
  let d := u*v*w*z*(x-u)*(x+v)*(y-v)*(y+w)*(s-w)*(s+z)*
    (t-u)*(t+w)*(r-v)*(r+z)*(m-u)*(m+z)
  let T := i/u*f j v (-x)*f k w (-t)*f l z (-m) +
    j/v*f i u x*f k w (-y)*f l z (-r) +
    k/w*f i u t*f j v y*f l z (-s) +
    l/z*f i u m*f j v r*f k w s
  d * ((α-1+(i+j+k+l))*T-(i+j+k+l))

set_option maxHeartbeats 1300000 in
theorem raw_eq (A B : Pair) {c : Q} (hc : Good c) :
    raw A.h A.k B.k B.h A.u A.v B.v B.u A.l (c+A.v) B.r
      (c+A.w) (c+A.v+B.r) (c+A.w+B.r) =
    meet α c A.info B.info := by
  rw [← join A B hc]
  dsimp only [raw,Pair.info]
  congr 1
  · dsimp only [crossIn,crossOut]
    rw [show A.l-A.u=A.g by unfold Pair.l; ring,
        show A.l+A.v=A.w by rfl, add_sub_cancel_right,
        show B.r-B.v=B.g by unfold Pair.r; ring,
        show B.r+B.u=B.w by unfold Pair.r Pair.w; ring,
        show c+A.w-A.u=c+A.r by unfold Pair.w Pair.r; ring,
        show c+A.v+B.r-A.v=c+B.r by ring,
        show c+A.v+B.r+B.u=c+A.v+B.w by unfold Pair.r Pair.w; ring,
        show c+A.w+B.r-A.u=c+A.r+B.r by unfold Pair.r Pair.w; ring,
        show c+A.w+B.r+B.u=c+A.w+B.w by unfold Pair.r Pair.w; ring]
    simp only [mul_assoc,mul_left_comm,mul_comm]
  · have hi (t : Q) : interaction (α-1) B.k B.v (-t) = interaction (α-1) B.k B.v (t+B.v) :=
      shift _ _
    have ho (t : Q) : interaction (α-1) B.h B.u (-(t+B.r)) =
        interaction (α-1) B.h B.u (t+B.w) := by
      unfold Pair.u
      rw [shift,show t+B.r+(α-1+B.h) = t+B.w by unfold Pair.r Pair.w Pair.u; ring]
    rw [hi (c+A.w),hi (c+A.v),ho (c+A.w),ho (c+A.v),
      show c+A.w+B.r=c+B.r+A.w by ring, show c+A.v+B.r=c+B.r+A.v by ring]
    dsimp only [pathSum,Pair.outer,Pair.inner,Pair.close,Pair.far,Pair.ray]
    rw [show A.h+A.k+B.k+B.h = A.h+A.k+(B.h+B.k) by ring]
    congr 2
    ring

open Finset
open scoped Classical

variable {h : ℕ → ℕ} {x : ℕ → Q} {a b c d : ℕ}

set_option maxHeartbeats 1500000 in
theorem unroll (hba : b<a) (hcb : c<b) (hdc : d<c) :
    groupKernel {a,b,c,d} h x =
    raw (h d) (h c) (h b) (h a) (spanQ h d) (spanQ h c) (spanQ h b) (spanQ h a)
      (x c-x d) (x b-x c) (x a-x b) (x b-x d) (x a-x c) (x a-x d) := by
  have hca := hcb.trans hba
  have hdb := hdc.trans hcb
  have hda := hdc.trans hca
  simp [groupKernel,tags,leftTags,rightTags,pathT,
    hba.ne.symm,hba,hba.le,hba.not_ge,hba.not_gt,
    hcb.ne.symm,hcb,hcb.le,hcb.not_ge,hcb.not_gt,
    hdc.ne.symm,hdc,hdc.le,hdc.not_ge,hdc.not_gt,
    hca.ne.symm,hca,hca.le,hca.not_ge,hca.not_gt,
    hdb.ne.symm,hdb,hdb.le,hdb.not_ge,hdb.not_gt,
    hda.ne.symm,hda,hda.le,hda.not_ge,hda.not_gt,erase_insert_of_ne]
  rw [show x b-x a = -(x a-x b) by ring,
    show x c-x b = -(x b-x c) by ring,
    show x d-x c = -(x c-x d) by ring,
    show x c-x a = -(x a-x c) by ring,
    show x d-x b = -(x b-x d) by ring,
    show x d-x a = -(x a-x d) by ring]
  dsimp only [raw]
  congr 1
  · simp only [mul_assoc,mul_left_comm,mul_comm]
  · ring

private theorem ht {i : ℕ} (hi : 1 ≤ i) : Good (α-1+i) :=
  ⟨1,i-1,by rw [Nat.cast_sub hi]; push_cast; unfold α Three.alpha; ring,by omega⟩

private theorem gap (i j : ℕ) : Good (1+lin i j) :=
  ⟨i,j+1,by unfold lin α Three.alpha; push_cast; ring,by omega⟩

theorem reduction (hba : b<a) (hcb : c<b) (hdc : d<c)
    (hs : Separated {a,b,c,d} h x) :
    ∃ (i j k l f g m : Q), i ∈ natPoly ∧ j ∈ natPoly ∧ k ∈ natPoly ∧ l ∈ natPoly ∧
      f ∈ natPoly ∧ g ∈ natPoly ∧ m ∈ natPoly ∧
      groupKernel {a,b,c,d} h x = meet α (m+1) (side α i j f) (side α k l g) := by
  have ha := hs.1 a (by simp)
  have hb := hs.1 b (by simp)
  have hh := hs.1 c (by simp)
  have hd := hs.1 d (by simp)
  obtain ⟨i,j,e₁⟩ := hs.2 a (by simp) b (by simp) hba
  obtain ⟨k,l,e₂⟩ := hs.2 b (by simp) c (by simp) hcb
  obtain ⟨m,n,e₃⟩ := hs.2 c (by simp) d (by simp) hdc
  let A : Pair := ⟨h d,h c,1+lin m n,ht hd,ht hh,gap m n⟩
  let B : Pair := ⟨h a,h b,1+lin i j,ht ha,ht hb,gap i j⟩
  let t := 1+lin k l
  have he : groupKernel {a,b,c,d} h x = meet α t A.info B.info := by
    rw [unroll hba hcb hdc,
      show x a-x d=(x b-x c)+(x c-x d)+(x a-x b) by ring,
      show x b-x d=(x b-x c)+(x c-x d) by ring,
      show x a-x c=(x b-x c)+(x a-x b) by ring,e₁,e₂,e₃]
    rw [show 1+lin m n+spanQ h d = A.l by exact add_comm ..,
      show 1+lin k l+spanQ h c=t+A.v by rfl,
      show t+A.v+A.l=t+A.w by unfold Pair.l Pair.w; ring]
    exact raw_eq A B (gap k l)
  have shiftH (a : ℕ) (h : 1 ≤ a) : ((a-1:ℕ):Q)+1 = a := by
    rw [Nat.cast_sub h]; push_cast; ring
  have heq (r s u v : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
      Pair.info ⟨r,s,1+lin u v,ht hr,ht hs,gap u v⟩ =
      side α ((r-1:ℕ):Q) ((s-1:ℕ):Q) (lin u v) := by
    have hu : α-1+r = ((r-1:ℕ):Q)+α := by rw [Nat.cast_sub hr]; push_cast; ring
    have hv : α-1+s = ((s-1:ℕ):Q)+α := by rw [Nat.cast_sub hs]; push_cast; ring
    dsimp only [Pair.info,Pair.u,Pair.v,Pair.w,Pair.l,Pair.r,side]
    rw [hu,hv,shiftH r hr,shiftH s hs,add_comm 1 (lin u v),
      show lin u v + 1 + (α-1) = lin u v + α by ring]
  refine ⟨_,_,_,_,_,_,_,Three.natural (h d-1),Three.natural (h c-1),
    Three.natural (h a-1),Three.natural (h b-1),lin_mem m n,lin_mem i j,lin_mem k l,?_⟩
  rw [he,show A.info = _ from heq _ _ _ _ hd hh,show B.info = _ from heq _ _ _ _ ha hb,
    show t = lin k l + 1 by exact add_comm ..]

end
end StanleyJackNearPieri.Exchange.Twin
