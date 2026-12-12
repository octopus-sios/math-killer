import Conjectures.StanleyJackBands

/-! Signed exchange. At −1 the contraction vanishes above degree one.
For a word of elementary generators of degrees i, track Σ min(i,k).
Across a contraction of j the budget either stays put, or we lower k
by one and subtract j. Negative budgets force the zero vector. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Power

inductive Budget (k : ℕ) : ℤ → (Cycles → Q) → Prop
  | start : Budget k 0 emptyCycle
  | zero (b : ℤ) : Budget k b (fun _ => 0)
  | scale {b g} (a : Q) : Budget k b g → Budget k b (fun s => a*g s)
  | add {b f g} : Budget k b f → Budget k b g → Budget k b (fun s => f s+g s)
  | column {b g} (i : ℕ) : Budget k b g → Budget k (b+(min k i:ℕ)) (cut i g)
  | relax {a b g} : a ≤ b → Budget k a g → Budget k b g

theorem Budget.nonneg {k b g} (h : Budget k b g) (hh : g ≠ fun _ => 0) : 0 ≤ b := by
  induction h with
  | start => exact le_rfl
  | zero => exact (hh rfl).elim
  | scale a _ ih => exact ih fun he => hh (by simp [he])
  | @add _ f _ _ _ ih ik =>
    by_cases hz : f = fun _ => 0
    · exact ik fun he => hh (by simp [hz,he])
    · exact ih hz
  | column i _ ih =>
    have := ih fun he => hh (by funext s; simp [he,cut,part,splits,select])
    omega
  | relax h _ ih => exact (ih hh).trans h

theorem Budget.sum {ι : Type*} (k b) (t : Finset ι) (G : ι → Cycles → Q)
    (h : ∀ i ∈ t, Budget k b (G i)) :
    Budget k b (fun s => ∑ i ∈ t, G i s) := by
  induction t using Finset.induction_on with
  | empty => simpa using Budget.zero (k := k) b
  | insert x t hx ih =>
    simp only [sum_insert hx]
    exact .add (h x (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem signed_mass (i : ℕ) (h : 2 ≤ i) : mass (-1:Q) i = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
  clear h
  induction j with
  | zero =>
    have he := mass_succ (-1:Q) 1
    norm_num at he
    exact he
  | succ j ih =>
    have he := mass_succ (-1:Q) (j+2)
    rw [ih,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast Nat.succ_ne_zero (j+2))

theorem signed_vacuum (i : ℕ) (s : Cycles) :
    addCycles (-1) i emptyCycle s = if i=0 then emptyCycle s else 0 := by
  by_cases hi : i=0
  · subst i; simp [addCycles,avg,massAt,z]
  rw [ite_eq_right hi]
  unfold addCycles avg
  refine sum_eq_zero fun p _ => ?_
  have he : p.parts+s ≠ 0 := by
    intro hh
    have ht := congrArg Multiset.sum hh
    rw [Multiset.sum_add,p.parts_sum,Multiset.sum_zero] at ht
    omega
  simp [emptyCycle,he]

theorem Budget.contract {k b g} (h : Budget k b g) (j k' : ℕ)
    (hk : k=k' ∨ k=k'+1) :
    Budget k' (b - if k=k' then 0 else (j:ℤ)) (addCycles (-1) j g) := by
  induction h generalizing j with
  | start =>
    rw [funext (signed_vacuum j)]
    by_cases hj : j = 0
    · simpa [hj] using Budget.start (k := k')
    · simp only [hj,↓reduceIte]; exact .zero _
  | zero =>
    rw [show addCycles (-1:Q) j (fun _ => 0) = fun _ => 0 by funext s; simp [addCycles,avg]]
    exact .zero _
  | @scale b g a _ ih =>
    rw [show addCycles (-1:Q) j (fun s => a*g s) = fun s => a*addCycles (-1) j g s by
      funext s; unfold addCycles avg; rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring]
    exact .scale _ (ih _)
  | @add b f g _ _ ih ih' =>
    rw [show addCycles (-1:Q) j (fun s => f s + g s) =
        fun s => addCycles (-1) j f s + addCycles (-1) j g s by
      funext s; simp [addCycles,avg,mul_add,sum_add_distrib]]
    exact .add (ih _) (ih' _)
  | relax h _ ih => exact .relax (sub_le_sub_right h _) (ih _)
  | @column b g i _ ih =>
    rw [funext (cycle_exchange (-1:Q) j i g)]
    apply Budget.sum _ _ _ (fun r s => mass (-1) r * cut (i-r) (addCycles (-1) (j-r) g) s)
    intro r hr
    by_cases hw : 2 ≤ r
    · simp only [signed_mass r hw,zero_mul]; exact .zero _
    have := mem_range.mp hr
    apply Budget.relax _ (.scale _ (.column (i-r) (ih (j-r))))
    split <;> omega

private theorem swap_cut (φ : Q →+* Q) (i : ℕ) (f : Cycles → Q) :
    (fun s => φ (cut i f s)) = cut i (fun s => φ (f s)) := by
  funext s
  simp only [cut,part,splits,map_multiset_sum,Multiset.map_map]
  congr 2
  funext p
  simp [Function.comp,select,apply_ite φ]

theorem budget_tri {p : Rows N} {g} (h : Triangular p g) (φ : Q →+* Q)
    (t : Finset (Fin N)) (ht : Top t) :
    Budget t.card ((∑ i ∈ t, p i : ℕ):ℤ) (fun s => φ (g s)) := by
  induction h with
  | start =>
    have he : (fun s => φ (emptyCycle s)) = emptyCycle := by
      funext s; simp [emptyCycle,apply_ite φ]
    rw [he]; simpa using Budget.start (k := t.card)
  | zero => simp only [map_zero]; exact .zero _
  | add _ _ h k => simp only [map_add]; exact .add h k
  | scale a _ ih => simp only [map_mul]; exact .scale _ ih
  | lower he hd _ ih => apply Budget.relax _ ih; exact_mod_cast hd t ht
  | @column p g s hs _ ih =>
    have he : (t ∩ s).card = min t.card s.card := by
      rcases nested ht hs with h|h
      · rw [inter_eq_left.mpr h,min_eq_left (card_le_card h)]
      · rw [inter_eq_right.mpr h,min_eq_right (card_le_card h)]
    rw [swap_cut,top_add,he,Nat.cast_add]
    exact .column _ ih

end
end StanleyJackNearPieri.Exchange
