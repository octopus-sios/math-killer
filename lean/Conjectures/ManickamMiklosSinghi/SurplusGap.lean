import Conjectures.ManickamMiklosSinghi.Sampling
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

/-! Compactness at bounded support. Freeze the strict winning patterns.
For each fixed family, exclude victories outside that family by *closed*
constraints and minimize a continuous polynomial on the resulting compact set. -/

namespace ManickamMiklosSinghi.Sampling
open Finset Bernoulli
noncomputable section

def winSet {m : ℕ} (p : ℝ) (w : Fin m → ℝ) : Finset (Cube m) :=
  univ.filter fun v => p < ∑ i ∈ support v, w i

def Surplus (m : ℕ) (q : ℝ) : Prop :=
  ∀ (p : ℝ) (w : Fin m → ℝ), 1/7 ≤ p → p ≤ q →
    (∀ i, 0 ≤ w i) → ∑ i,w i = 1 → (∀ i,w i ≤ p) →
    p < strictExceedance w p

variable {m : ℕ} {q : ℝ}

def pr (F : Finset (Cube m)) (p : ℝ) := E p (fun v => ind (v ∈ F))

theorem pr_eq (p : ℝ) (w : Fin m → ℝ) :
    pr (winSet p w) p = strictExceedance w p := by
  unfold pr E strictExceedance
  apply sum_congr rfl
  intro v _
  have hm : mass p v = p ^ (support v).card * (1-p) ^ (m - (support v).card) := by
    have h : univ.filter (fun i => ¬ v i = true) = (support v)ᶜ := by ext; simp [support]
    simp only [mass,prod_ite,prod_const,h,card_compl,Fintype.card_fin,support]
  by_cases h : p < ∑ i ∈ support v,w i <;> simp [hm,ind,winSet,h]

abbrev Params (m : ℕ) := ℝ × (Fin m → ℝ)

def region (q : ℝ) (F : Finset (Cube m)) : Set (Params m) :=
  {z | 1/7 ≤ z.1 ∧ z.1 ≤ q ∧ (∀ i, 0 ≤ z.2 i) ∧ (∑ i,z.2 i) = 1 ∧
    (∀ i,z.2 i ≤ z.1) ∧ ∀ v, v ∉ F → (∑ i ∈ support v,z.2 i) ≤ z.1}

theorem close_all {X : Type} [TopologicalSpace X] {ι : Type} {P : X → ι → Prop}
    (h : ∀ i, IsClosed {z | P z i}) : IsClosed {z | ∀ i,P z i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem compact_region (q : ℝ) (F : Finset (Cube m)) : IsCompact (region q F) := by
  have hc : IsClosed (region q F) := by
    unfold region
    simp only [Set.ofPred_and]
    refine (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
      ((close_all fun i => isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
      ((close_all fun i => isClosed_le (by fun_prop) continuous_fst).inter ?_))))
    apply close_all
    intro v
    by_cases h : v ∈ F
    · simp [h]
    · simp only [h,not_false_eq_true,true_implies]
      exact isClosed_le (by fun_prop) continuous_fst
  refine (isCompact_Icc (a := ((1/7,0) : Params m)) (b := (q,fun _ => q))).of_isClosed_subset hc ?_
  intro z hz
  exact ⟨⟨hz.1,hz.2.2.1⟩,hz.2.1,fun i => (hz.2.2.2.2.1 i).trans hz.2.1⟩

theorem gap_family (hq : q ≤ 1) (h : Surplus m q) (F : Finset (Cube m)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ region q F, z.1 + δ ≤ pr F z.1 := by
  by_cases hn : (region q F).Nonempty
  · have hc : Continuous (fun z : Params m => pr F z.1 - z.1) := by
      unfold pr E mass
      apply Continuous.sub _ continuous_fst
      apply continuous_finsetSum
      intro v _
      apply Continuous.mul _ continuous_const
      apply continuous_finsetProd
      intro i _
      by_cases hi : v i = true <;> simp only [hi,ite_true,ite_false,Bool.false_eq_true] <;> fun_prop
    obtain ⟨z,hz,hmin⟩ := (compact_region q F).exists_isMinOn hn hc.continuousOn
    refine ⟨pr F z.1 - z.1,sub_pos.mpr ?_,fun y hy => ?_⟩
    · obtain ⟨hl,hu,hw,ht,hcap,hlose⟩ := hz
      have hwins := h z.1 z.2 hl hu hw ht hcap
      rw [← pr_eq] at hwins
      apply hwins.trans_le
      apply E_mono (by linarith : 0 ≤ z.1) (hu.trans hq)
      intro v
      by_cases hv : v ∈ F
      · exact (ind_bounds _).2.trans_eq (by simp [ind,hv])
      · simp [ind,hv,winSet,(hlose v hv).not_gt]
    · have h' : pr F z.1 - z.1 ≤ pr F y.1 - y.1 := hmin hy
      linarith
  · exact ⟨1,one_pos,fun y hy => (hn ⟨y,hy⟩).elim⟩

theorem uniform_gap (hq : q ≤ 1) (h : Surplus m q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p : ℝ) (w : Fin m → ℝ), 1/7 ≤ p → p ≤ q →
      (∀ i,0 ≤ w i) → ∑ i,w i = 1 → (∀ i,w i ≤ p) → p + δ ≤ pr (winSet p w) p := by
  have aux (S : Finset (Finset (Cube m))) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ F ∈ S, ∀ z ∈ region q F, z.1 + δ ≤ pr F z.1 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert F S _ ih =>
      obtain ⟨d,hd,h1⟩ := ih
      obtain ⟨c,hc,h2⟩ := gap_family hq h F
      refine ⟨min d c,lt_min hd hc,?_⟩
      intro G hG z hz
      rcases mem_insert.mp hG with rfl|hG
      · exact le_trans (by gcongr; exact min_le_right d c) (h2 z hz)
      · exact le_trans (by gcongr; exact min_le_left d c) (h1 G hG z hz)
  obtain ⟨δ,hδ,hu⟩ := aux univ
  refine ⟨δ,hδ,?_⟩
  intro p w hp hp' hw hs hcap
  apply hu (winSet p w) (mem_univ _) (p,w)
  exact ⟨hp,hp',hw,hs,hcap,fun v hv => le_of_not_gt fun h' =>
    hv (mem_filter.mpr ⟨mem_univ _,h'⟩)⟩

end
end ManickamMiklosSinghi.Sampling
