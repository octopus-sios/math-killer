import Conjectures.YiboGaoWeylConvexBalance.Cartan

namespace YiboGaoWeylConvexBalance.Gaps.System

/-! Along a reduced extension the gap being fired is positive.
Only the rank-two defining relations are used. -/

open CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B}
  (A : System M) (cs : CoxeterSystem M W) {b : B → ℤ}
local prefix:100 "s " => cs.simple
local prefix:100 "ℓ " => cs.length

private lemma le_step (x : W) (i : B) : ℓ (x * s i) ≤ ℓ x + 1 := by
  rcases cs.length_mul_simple x i with e|e <;> omega

private lemma shorter2 (w : W) {i j : B} (h : M i j = 2) :
    ℓ (w * s i) ≤ ℓ (w * s j * s i) + 1 := by
  have g : w * s j * s i * s j = w * s i := by
    rw [mul_assoc w (s j),← Cuts.commute_simple cs h,← mul_assoc,cs.simple_mul_simple_cancel_right]
  exact g ▸ le_step cs (w * s j * s i) j

private lemma shorter3 (w : W) {i j : B} (h : M i j = 3) :
    ℓ (w * s i) ≤ ℓ (w * s j * s i * s j) + 2 := by
  have u := cs.simple_mul_simple_pow' i j
  rw [h,pow_succ,pow_two] at u
  have g : w * s j * s i * s j * s i * s j = w * s i := by
    apply (show ∀ {x y : W}, x * s i = y * s i → x = y from fun {_ _} a => mul_right_cancel a)
    simp only [← mul_assoc] at u
    rw [cs.simple_mul_simple_cancel_right]
    simpa only [← mul_assoc,mul_one] using congrArg (w * ·) u
  rw [← g]
  have := le_step cs (w * s j * s i * s j) i
  have := le_step cs (w * s j * s i * s j * s i) j
  omega

private lemma shorter4 (w : W) {i j : B} (h : M i j = 4) :
    ℓ (w * s i) ≤ ℓ (w * s j * s i * s j * s i) + 3 := by
  have u := cs.simple_mul_simple_pow' i j
  rw [h,pow_succ,pow_succ,pow_two] at u
  have g : w * s j * s i * s j * s i * s j * s i * s j = w * s i := by
    apply (show ∀ {x y : W}, x * s i = y * s i → x = y from fun {_ _} a => mul_right_cancel a)
    simp only [← mul_assoc] at u
    rw [cs.simple_mul_simple_cancel_right]
    simpa only [← mul_assoc,mul_one] using congrArg (w * ·) u
  rw [← g]
  have := le_step cs (w * s j * s i * s j * s i) j
  have := le_step cs (w * s j * s i * s j * s i * s j) i
  have := le_step cs (w * s j * s i * s j * s i * s j * s i) j
  omega

set_option maxHeartbeats 600000 in
theorem positive (hb : ∀ i, 1 ≤ b i) (w : W) (i : B)
    (h : ℓ (w * s i) = ℓ w + 1) : 1 ≤ A.gap cs b w i := by
  induction n : cs.length w using Nat.strong_induction_on generalizing w i with
  | h k ih =>
    by_cases hw : w = 1
    · simpa [hw] using hb i
    obtain ⟨j,hj⟩ := cs.exists_rightDescent_of_ne_one hw
    have d := cs.isRightDescent_iff.mp hj
    have e : i ≠ j := by rintro rfl; omega
    let u := w * s j
    have du : ℓ u + 1 = ℓ w := d
    have gj := ih (ℓ u) (by omega) u j (by rw [show u * s j = w from
      cs.simple_mul_simple_cancel_right j,du]) rfl
    have wi : A.gap cs b w i = A.gap cs b u i + A.t j i * A.gap cs b u j := by
      simpa only [u,cs.simple_mul_simple_cancel_right] using A.update cs b u j i
    rcases cs.length_mul_simple u i with up|down
    · have gi := ih (ℓ u) (by omega) u i up rfl
      rcases A.bonds i j e with ⟨_,_,g⟩|⟨_,_,g⟩|⟨_,⟨_,g⟩|⟨_,g⟩⟩ <;> rw [wi,g] <;> omega
    let v := u * s i
    have dv : ℓ v + 1 = ℓ u := down
    have gi := ih (ℓ v) (by omega) v i (by rw [show v * s i = u from
      cs.simple_mul_simple_cancel_right i,dv]) rfl
    have ui : A.gap cs b u i = -A.gap cs b v i := by
      simpa only [v,cs.simple_mul_simple_cancel_right] using A.neg cs b v i
    have uj : A.gap cs b u j = A.gap cs b v j + A.t i j * A.gap cs b v i := by
      simpa only [v,cs.simple_mul_simple_cancel_right] using A.update cs b v i j
    rcases A.bonds i j e with ⟨m,_,_⟩|⟨m,f,g⟩|⟨m,z⟩
    · have l : ℓ (w * s i) ≤ ℓ v + 1 := shorter2 cs w m
      omega
    · have l : ℓ (w * s i) ≤ ℓ (v * s j) + 2 := shorter3 cs w m
      have g' := ih (ℓ v) (by omega) v j
        (by rcases cs.length_mul_simple v j with a|a <;> omega) rfl
      rw [wi,ui,uj,f,g]
      omega
    rcases cs.length_mul_simple v j with up2|down2
    · have g' := ih (ℓ v) (by omega) v j up2 rfl
      rcases z with ⟨f,g⟩|⟨f,g⟩ <;> rw [wi,ui,uj,f,g] <;> omega
    let t := v * s j
    have dt : ℓ t + 1 = ℓ v := down2
    have l : ℓ (w * s i) ≤ ℓ (t * s i) + 3 := shorter4 cs w m
    have ti := ih (ℓ t) (by omega) t i
      (by rcases cs.length_mul_simple t i with a|a <;> omega) rfl
    have vi : A.gap cs b v i = A.gap cs b t i + A.t j i * A.gap cs b t j := by
      simpa only [t,cs.simple_mul_simple_cancel_right] using A.update cs b t j i
    have vj : A.gap cs b v j = -A.gap cs b t j := by
      simpa only [t,cs.simple_mul_simple_cancel_right] using A.neg cs b t j
    rcases z with ⟨f,g⟩|⟨f,g⟩ <;> rw [wi,ui,uj,vi,vj,f,g] <;> omega

theorem sign (hb : ∀ i, 1 ≤ b i) (w : W) (i : B) :
    cs.IsRightDescent w i ↔ A.gap cs b w i < 0 := by
  rcases cs.length_mul_simple w i with e|e
  · have := A.positive cs hb w i e
    unfold IsRightDescent
    omega
  · have g := A.positive cs hb (w * s i) i (by rw [cs.simple_mul_simple_cancel_right,e])
    rw [A.neg] at g
    unfold IsRightDescent
    omega

end YiboGaoWeylConvexBalance.Gaps.System
