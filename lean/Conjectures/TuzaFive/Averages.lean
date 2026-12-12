import Conjectures.TuzaFive.Energy

/-! ## Opposed threshold averaging -/
open Finset TuzaBound
open scoped Classical
noncomputable section
namespace TuzaFive
namespace Smooth
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : Ed V} {w : Ed V → ℝ}
  {l d : ℝ} {a b e : Sym2 V} {T : Ed V}

def clip (x : ℝ) := max 0 (min 1 x)

theorem clip_le (x : ℝ) : clip x ≤ 1 := by unfold clip; exact max_le zero_le_one (min_le_left _ _)
theorem clip_nn (x : ℝ) : 0 ≤ clip x := le_max_left _ _

/-- Integrate a pair of opposed threshold counts without introducing
a measure space. Between consecutive breakpoints the counts are constant. -/
theorem step_avg {E : Type*} (D : Finset E) (u v : E → ℝ) (a : ℝ)
    (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      a ≤ (#{i ∈ D | t ≤ u i} : ℝ) + #{i ∈ D | 1-t ≤ v i}) :
    a ≤ ∑ i ∈ D, (u i + v i) := by
  classical
  let S := insert (0:ℝ) (insert 1 (D.image u ∪ D.image (fun i => 1-v i)))
  let A (t : ℝ) := ∑ i ∈ D, (min t (u i) + max 0 (t-(1-v i)))
  let good := S.filter fun t => t ∈ Set.Icc (0:ℝ) 1 ∧ a*t ≤ A t
  have zero : A 0 = 0 := by
    exact sum_eq_zero fun i _ => by rw [min_eq_left (hu i).1,max_eq_left (by linarith [(hv i).2])];ring
  obtain ⟨s,hs,maxS⟩ := exists_max_image good id ⟨0,by simp [good,S,zero]⟩
  obtain ⟨m,⟨p,q⟩,k⟩ := mem_filter.mp hs
  by_cases one : s = 1
  · have eq : A 1 = ∑ i ∈ D, (u i + v i) := by
      exact sum_congr rfl fun i _ => by
        rw [min_eq_right (hu i).2,max_eq_right (by linarith [(hv i).1])];ring
    rwa [one,mul_one,eq] at k
  have lt := lt_of_le_of_ne q one
  obtain ⟨t,mt,lo⟩ := exists_min_image (S.filter (s < ·)) id
    ⟨1,by simp [S,lt]⟩
  obtain ⟨mem,st⟩ := mem_filter.mp mt
  have t1 : t ≤ 1 := lo 1 (by simp [S,lt])
  let r := (s+t)/2
  have sr : s < r := by unfold r;linarith
  have rt : r < t := by unfold r;linarith
  have inc (i) (hi : i ∈ D) :
      (if r ≤ u i then t-s else 0) + (if 1-r ≤ v i then t-s else 0) ≤
        (min t (u i) + max 0 (t-(1-v i))) - (min s (u i) + max 0 (s-(1-v i))) := by
    have le (z) (hz : z ∈ S) (sz : s < z) : t ≤ z := lo z (mem_filter.mpr ⟨hz,sz⟩)
    have su : u i ≤ s ∨ t ≤ u i := or_iff_not_imp_left.mpr fun n => le _
      (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem u hi)))) (lt_of_not_ge n)
    have sv : 1-v i ≤ s ∨ t ≤ 1-v i := or_iff_not_imp_left.mpr fun n => le _
      (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem (fun j => 1-v j) hi))))
      (lt_of_not_ge n)
    have left : (if r ≤ u i then t-s else 0) ≤ min t (u i) - min s (u i) := by
      rcases su with su|su
      · rw [min_eq_right (by linarith : u i ≤ t),min_eq_right su,ite_eq_right (not_le.mpr (by linarith : u i < r))]
        linarith
      rw [min_eq_left su,min_eq_left (by linarith : s ≤ u i),ite_eq_left (rt.le.trans su)]
    have right : (if 1-r ≤ v i then t-s else 0) ≤ max 0 (t-(1-v i)) - max 0 (s-(1-v i)) := by
      rcases sv with sv|sv
      · rw [max_eq_right (by linarith : 0 ≤ t-(1-v i)),max_eq_right (by linarith : 0 ≤ s-(1-v i)),
          ite_eq_left (by linarith : 1-r ≤ v i)]
        linarith
      rw [max_eq_left (by linarith : t-(1-v i) ≤ 0),max_eq_left (by linarith : s-(1-v i) ≤ 0),
        ite_eq_right (by linarith : ¬1-r ≤ v i)]
      linarith
    linarith
  have a1 := sum_le_sum inc
  rw [sum_add_distrib,sum_sub_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,← add_mul] at a1
  have b := h r (by linarith) (by linarith)
  have f : a*(t-s) ≤ A t - A s := (mul_le_mul_of_nonneg_right b (sub_nonneg.mpr st.le)).trans a1
  have nt : t ∈ good := mem_filter.mpr ⟨mem,⟨by linarith,t1⟩,by linarith⟩
  exact (st.not_ge (maxS t nt)).elim

end Smooth
end TuzaFive
end
