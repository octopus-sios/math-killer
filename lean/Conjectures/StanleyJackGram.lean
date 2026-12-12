import Conjectures.StanleyJackAdjoint

/-! Vacuum isometry, without any spectral hypothesis. -/

namespace StanleyJackNearPieri.Exchange
open Finset Power
open scoped Classical
noncomputable section

variable {N : ℕ}

theorem norm_empty : monicNorm (0 : Rows N) = 1 := by
  simp [monicNorm, tri, rowPart, twoPart]

theorem emptyPair (n : ℕ) (f : Rows N → Q) :
    rowPair n emptyRow f = if n=0 then f 0 else 0 := by
  unfold rowPair
  have hm : (0 : Rows N) ∈ shapes N n ↔ n=0 := by
    rw [mem_shapes]
    have h : Monotone (0 : Rows N) := fun _ _ _ => le_rfl
    simp [h,boxes,eq_comm]
  by_cases hz : n=0
  · rw [sum_eq_single_of_mem 0 (hm.mpr hz)]
    · simp [emptyRow,norm_empty,hz]
    · intro p _ h; simp [emptyRow,h]
  rw [ite_eq_right hz]
  refine sum_eq_zero fun p hp => ?_
  have h : p ≠ 0 := by rintro rfl; exact hz (hm.mp hp)
  simp [emptyRow,h]

theorem vacuum_pair (n : ℕ) (g : Cycles → Q) :
    cyclePair n emptyCycle g = if n=0 then g 0 else 0 := by
  by_cases hn : n=0
  · subst n; simp [cyclePair,avg,massAt,emptyCycle,z]
  rw [ite_eq_right hn]
  unfold cyclePair avg
  refine sum_eq_zero fun p _ => ?_
  have h : p.parts ≠ 0 := fun he => hn (by rw [← p.parts_sum,he,Multiset.sum_zero])
  simp [emptyCycle,h]

private theorem large_step (n i : ℕ) (hi : n < i)
    (f f' : Rows N → Q) (g g' : Cycles → Q) :
    rowPair n (dn i f) f' = cyclePair n (cut i g) g' := by
  trans 0
  · refine sum_eq_zero fun p hp => ?_
    obtain ⟨hm,hb⟩ := mem_shapes.mp hp
    have hz : dn i f p = 0 := by
      refine sum_eq_zero fun s _ => ?_
      by_cases hd : D p s = 0
      · simp [hd]
      have he := boxes_remove p s hm hd
      simp [show s.card ≠ i by omega]
    simp [hz]
  · symm
    unfold cyclePair avg
    refine sum_eq_zero fun p _ => ?_
    have hz : cut i g p.parts = splits p.parts (fun _ _ => (0:Q)) := by
      refine splits_congr _ fun u v he => ?_
      have hh := p.parts_sum
      rw [← he,Multiset.sum_add] at hh
      simp [select,show u.sum ≠ i by omega]
    simp [hz,splits]

theorem gram {f f' : Rows N → Q} {g g' : Cycles → Q} (h : Link N f g)
    (h' : Link N f' g') (n : ℕ) (hn : n+n ≤ N) :
    rowPair n f f' = cyclePair n g g' := by
  induction h generalizing f' g' n with
  | start => rw [emptyPair, vacuum_pair, link_vac h']
  | zero => simp [rowPair,cyclePair,avg]
  | @add a b c d _ _ ih₁ ih₂ =>
    rw [show rowPair n (fun p => a p+b p) f' = rowPair n a f'+rowPair n b f' by
      simp [rowPair,add_mul,add_div,sum_add_distrib], ih₁ h' n hn, ih₂ h' n hn]
    simp [cyclePair,avg,add_mul,mul_add,sum_add_distrib]
  | @scale a f g _ ih =>
    rw [show rowPair n (fun p => a*f p) f' = a * rowPair n f f' by
      simp [rowPair,mul_sum,mul_div_assoc,mul_assoc], ih h' n hn]
    unfold cyclePair avg
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by ring
  | @create i f g _ ih =>
    by_cases hi : i ≤ n
    · obtain ⟨t,ht,he⟩ := contract_link h' i
      rw [row_adjoint i n hi, cycle_adjoint i n hi, ← ih ht (n-i) (by omega)]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hm,hb⟩ := mem_shapes.mp hp
      rw [he p hm (by omega)]
    · exact large_step n i (by omega) _ _ _ _

end
end StanleyJackNearPieri.Exchange
