import Conjectures.YiboGaoWeylConvexBalance.Mass
import Conjectures.YiboGaoWeylConvexBalance.Residual

namespace YiboGaoWeylConvexBalance.Caps

/-! Concrete remaining target for volume comparison. -/

open MeasureTheory Set Gaps

def CapLaw (ι : Type) [Fintype ι] : Prop :=
  ∀ (Q : Set (ι → ℝ)) (i : ι), IsCompact Q → Convex ℝ Q → 0 < volume.real Q →
    (∃ x ∈ Q, x i = -1) → (∃ x ∈ Q, x i = 1) →
    Nonempty (Slice (Fintype.card ι)
      (volume.real (Q ∩ {x | x i ≤ 0}) / volume.real Q)
      ((∫ x in Q, x i) / volume.real Q))

variable {ι W : Type} [Group W] [Fintype ι] {M : CoxeterMatrix ι}
    {e : ℤ} (m : Gaps.Model M e) (cs : CoxeterSystem M W)
    {c : ℝ} {a b : ℤ} {C : Finset W}

lemma reduce [Finite W] (hp : 0 < c) (scale : ∀ i, (m.d i : ℝ) * m.start i = c)
    (cv : Cuts.Convex cs C) (miss : Cuts.Missing cs m C a b) : ¬CapLaw ι := by
  intro law
  obtain ⟨o,i,⟨ho,act,_⟩,fail⟩ := miss
  let Q := m.body cs c o C
  have nh : C.Nonempty := ⟨o,ho⟩
  have base : 0 < volume.real (m.base c) := by
    have pos := (m.interior_base hp)
    exact ENNReal.toReal_pos (ne_of_gt ((isOpen_interior.measure_pos volume pos).trans_le (measure_mono interior_subset)))
      (m.compact_base c).measure_lt_top.ne
  have card : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr nh
  have total : 0 < volume.real Q := by
    unfold Q
    rw [m.volume_body cs]
    exact mul_pos card base
  have le : (m.d i : ℝ) ≤ c := by
    rw [← scale i]
    exact le_mul_of_one_le_right (m.positive_d i).le (by exact_mod_cast m.unit i)
  obtain ⟨l,r⟩ := m.extent cs ho i act le
  have h := law Q i (m.compact_body cs c o C) (m.convex_body cs cv nh _ _) total l r
  let _ : Nonempty ι := ⟨i⟩
  have mean : (∫ x in Q, x i) / volume.real Q =
      (m.moment cs C o i : ℝ) / (C.card * ((Fintype.card ι:ℝ)+1)) := by
    unfold Q
    rw [m.volume_body cs]
    have eq := m.volume_mean cs scale o C i
    field_simp
    linarith
  rw [mean] at h
  unfold Q at h
  rw [m.negative cs,m.volume_body cs,mul_div_mul_right _ _ base.ne'] at h
  exact (fail _ Fintype.card_pos).false h.some

variable {n : ℕ}

lemma reductionD [Finite W] (sys : CoxeterSystem (Peaks.forkD n) W)
    {U : Finset W} (cv : Cuts.Convex sys U) (hn : 1 < U.card)
    (bad : ¬Cuts.RealCut sys U) : ¬CapLaw (Fin (n+1)) := by
  refine reduce (modelD n) sys (c := 2) (by norm_num) ?_ cv
    (Cuts.typeD_residual sys cv hn bad)
  intro i
  change (weight n i : ℝ) * (height n i : ℝ) = 2
  unfold weight height
  split_ifs <;> norm_num

omit [Fintype ι] in
theorem reduction [Finite W] (cv : Cuts.Convex cs C) (hn : 1 < C.card)
    (bad : ¬Cuts.AtLeast cs C 8) : ∃ n : ℕ, 9 ≤ n ∧ ¬CapLaw (Fin n) := by
  rcases Cuts.uniform_residual cs cv hn bad with
    ⟨k,big,fin,U,u,r,f,m0⟩|⟨k,big,fin,U,u,r,f,m0⟩|⟨k,big,fin,U,u,r,f,m0⟩
  · exact ⟨k,big,reduce (modelA k) _ (c := 1) (by norm_num)
      (by intro i; change ((1:ℤ):ℝ) * ((1:ℤ):ℝ) = 1; norm_num) u m0⟩
  · exact ⟨k,big,reduce (modelB k) _ (c := 1) (by norm_num)
      (by intro i; change ((1:ℤ):ℝ) * ((1:ℤ):ℝ) = 1; norm_num) u m0⟩
  · exact ⟨k+1,by omega,reductionD _ u r (fun h => f (Cuts.real_eight _ h))⟩

end YiboGaoWeylConvexBalance.Caps
