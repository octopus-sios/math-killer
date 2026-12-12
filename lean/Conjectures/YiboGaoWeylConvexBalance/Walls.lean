import Mathlib.Tactic.Tauto
import Conjectures.YiboGaoWeylConvexBalance.Rank

/-! # Geodesics and right inversion cuts

Weak order is exactly inclusion of right inversion sets. In particular
the interval-to-ideals map is an order isomorphism as well as a cut
bijection. A closest-point argument then proves the wall description
of nonempty finite geodesically convex sets.
-/

namespace YiboGaoWeylConvexBalance.Cuts

open CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

lemma simple_cut (i : B) (t : W) : cs.IsRightInversion (s i) t ↔ t = s i := by
  have r : cs.IsReduced [i] := by simp [CoxeterSystem.IsReduced]
  simpa using (rightInvSeq_iff cs r t).symm

lemma shift_inversions {x y : W} (h : ∀ t, cs.IsRightInversion x t → cs.IsRightInversion y t)
    {i : B} (d : cs.IsRightDescent x i) :
    ∀ t, cs.IsRightInversion (x*s i) t → cs.IsRightInversion (y*s i) t := by
  intro t
  have aux (w : W) : cs.IsRightInversion (w*s i) t ↔
      ¬ (cs.IsRightInversion w (s i * t * s i) ↔ cs.IsRightInversion (s i) (s i * t * s i)) := by
    simpa [← mul_assoc] using translate_iff cs w (s i) (s i*t*s i)
  rw [aux,aux]
  have hi := (cs.isRightInversion_simple_iff_isRightDescent x i).mpr d
  by_cases ht : s i * t * s i = s i
  · simp [ht,hi,h _ hi]
  · have no := (simple_cut cs i _).not.mpr ht
    simpa only [no,iff_false,not_not] using h (s i*t*s i)

theorem below_iff {x y : W} :
    Below cs y x ↔ ∀ t, cs.IsRightInversion x t → cs.IsRightInversion y t := by
  refine ⟨fun h _ => below_inversions cs h,?_⟩
  induction n : cs.length x using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    intro h
    by_cases one : x = 1
    · simp [Below,one]
    obtain ⟨i,d⟩ := cs.exists_rightDescent_of_ne_one one
    have e := (cs.isRightInversion_simple_iff_isRightDescent y i).mp
      (h _ ((cs.isRightInversion_simple_iff_isRightDescent x i).mpr d))
    have dx := cs.isRightDescent_iff.mp d
    have dy := cs.isRightDescent_iff.mp e
    have b := ih (cs.length (x*s i)) (by omega) (x := x*s i) (y := y*s i) rfl
      (shift_inversions cs h d)
    simp only [Below,mul_inv_rev,inv_simple,← mul_assoc,simple_mul_simple_cancel_right] at b
    unfold Below
    omega

theorem intervalIdeals_order {a : List B} (ra : cs.IsReduced a)
    (fc : FullyCommutative cs (cs.wordProd a)) (x y : Interval cs (cs.wordProd a)) :
    Below cs y.val x.val ↔ ∀ i, (intervalIdeals cs ra fc x).val i = true →
      (intervalIdeals cs ra fc y).val i = true := by
  simp only [intervalIdeals_apply,below_iff]
  constructor
  · exact fun h i => h _
  · intro h t hit
    obtain ⟨i,rfl⟩ := exists_wall cs ((rightInvSeq_iff cs ra t).mpr
      (below_inversions cs x.property hit))
    exact h i hit

theorem between {x y z : W} (geo : dist cs x z + dist cs z y = dist cs x y)
    (t : W) (h : cs.IsRightInversion x t ↔ cs.IsRightInversion y t) :
    cs.IsRightInversion x t ↔ cs.IsRightInversion z t := by
  have b : Below cs (y*x⁻¹) (z*x⁻¹) := by
    unfold dist at geo
    unfold Below
    rw [mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right,Nat.add_comm]
    exact geo
  by_contra ne
  exact (translate_iff cs y x t).mp (below_inversions cs b
    ((translate_iff cs z x t).mpr fun e => ne e.symm)) h.symm

/-- Membership is determined by the reflection signs constant on C. -/
def WallClosed (C : Finset W) :=
  ∀ y, (∀ t, cs.IsReflection t → ∃ z ∈ C,
      cs.IsRightInversion z t ↔ cs.IsRightInversion y t) → y ∈ C

theorem convex_iff_wallClosed {C : Finset W} (hn : C.Nonempty) :
    Convex cs C ↔ WallClosed cs C := by
  classical
  constructor
  · intro cv y matchOne
    obtain ⟨x,hx,near⟩ := C.exists_min_image (fun w => dist cs w y) hn
    by_contra out
    obtain ⟨i,hi⟩ := covers cs (show y ≠ x by intro e; exact out (e.symm ▸ hx))
    let t := x⁻¹*s i*x
    have tr (z : W) : away cs x i z ↔
        ¬ (cs.IsRightInversion z t ↔ cs.IsRightInversion x t) := by
      simpa [t,← mul_assoc,away] using translate_iff cs z x t
    obtain ⟨z,hz,eq⟩ := matchOne t ⟨x⁻¹,i,by simp [t]⟩
    have hit := (tr z).mpr fun h => (tr y).mp hi (eq.symm.trans h)
    have le := near _ (sector_neighbour cs cv hx i ⟨z,Finset.mem_filter.mpr ⟨hz,hit⟩⟩)
    rw [shift] at le
    exact (not_lt_of_ge le) hi
  · intro walls x hx y hy z geo
    apply walls
    intro t _
    by_cases e : cs.IsRightInversion x t ↔ cs.IsRightInversion z t
    · exact ⟨x,hx,e⟩
    · have diff : ¬ (cs.IsRightInversion x t ↔ cs.IsRightInversion y t) :=
        fun h => e (between cs geo t h)
      exact ⟨y,hy,by tauto⟩

end YiboGaoWeylConvexBalance.Cuts
