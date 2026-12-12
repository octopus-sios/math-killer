import Conjectures.StanleyJackConjugate
import Conjectures.StanleyJackSmall

/-! Identification of the two extremal Gram vectors with the general
integral basis, including the case r = 0. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Power

/-- Precisely r+1 nonempty rows and one extra cell in their top row. -/
def NearShape (r : ℕ) (p : Rows N) :=
  ∃ (s : Finset (Fin N)) (t : Fin N), Top s ∧ Top {t} ∧ s.card = r+1 ∧ t ∈ s ∧
    addBoxes (addBoxes 0 s) {t} = p

theorem NearShape.unique {r : ℕ} {p q : Rows N}
    (h : NearShape r p) (k : NearShape r q) : p=q := by
  obtain ⟨s,t,hs,ht,hc,_,rfl⟩ := h
  obtain ⟨u,v,hu,hv,hd,_,rfl⟩ := k
  have he : s = u := by ext i; rw [top_card hs,top_card hu,hc,hd]
  have hw : ({t}:Finset (Fin N)) = {v} := by
    ext i
    rw [top_card ht,top_card hv,card_singleton,card_singleton]
  rw [he,hw]

private theorem vacuum_input (m : ℕ) (F : Power.Sym Q m) :
    Power.mul F (scaled 0 (0:Rows N)) = F := by
  have hp : (0:Rows N) ∈ shapes N 0 :=
    mem_shapes.mpr ⟨fun _ _ _ => le_rfl,by simp [boxes]⟩
  have hw (p : Nat.Partition m) : join p (ones 0) = p := by
    apply Nat.Partition.ext
    simp [join,ones]
  funext t
  change Nat.Partition m at t
  unfold Power.mul
  have h₀ (p : Nat.Partition 0) : p = ones 0 := Subsingleton.elim _ _
  rw [sum_eq_single t]
  · rw [sum_eq_single_of_mem (ones 0) (mem_univ _) (fun q _ h => (h (h₀ q)).elim),
        hw,ite_eq_left rfl,integral_normalization 0 (by omega) hp,mul_one]
  · intro p _ h
    exact sum_eq_zero fun q _ => by rw [h₀ q,hw,ite_eq_right h]
  · simp

theorem near_support (r : ℕ) (hn : r+2+(r+2) ≤ N) {q : Rows N}
    (hq : q ∈ shapes N (r+2))
    (hne : scalar α (near α r) (scaled (r+2) q) ≠ 0) : NearShape r q := by
  have hp : (0:Rows N) ∈ shapes N 0 :=
    mem_shapes.mpr ⟨fun _ _ _ => le_rfl,by simp [boxes]⟩
  have hv : ∀ s, addBoxes (0:Rows N) s ≠ q := by
    rintro s rfl
    obtain ⟨a,_,he⟩ := kernel_reduction r 0 s hp hq hn
    rw [vacuum_input] at he
    have hc : s.Nonempty := by
      have hh := boxes_add (0:Rows N) s
      rw [(mem_shapes.mp hq).2,(mem_shapes.mp hp).2] at hh
      exact card_pos.mp (by omega)
    have ht : s.image (0:Rows N) = {0} := by
      ext c
      simp only [mem_image,mem_singleton,Pi.zero_apply]
      exact ⟨fun ⟨_,_,h⟩ => h.symm,fun h => ⟨hc.choose,hc.choose_spec,h.symm⟩⟩
    have hz (x : ℕ → Q) (h : ℕ → ℕ) : groupKernel {0} h x = 0 := by
      have ha : α-1+(h 0:Q) ≠ 0 := by
        intro h'
        apply alpha_generic 1 (h 0)
        push_cast
        exact eq_of_sub_eq_zero (by rw [show 1-((h 0:Q)+α) = -(α-1+h 0) by ring,h',neg_zero])
      simp [groupKernel,tags,leftTags,rightTags,pathT,spanQ,mul_div_cancel₀ _ ha]
    rw [ht,hz,mul_zero] at he
    exact hne he
  have he := near_pieri r 0 hp hq hn
  rw [vacuum_input,show strip (0:Rows N) q (r+2) = 0 by simp [strip,hv]] at he
  have ht : two (0:Rows N) q (r+1) ≠ 0 := fun h => hne (by rw [he,h]; ring)
  rw [two_sum] at ht
  by_contra hb
  apply ht
  refine sum_eq_zero fun t _ => ?_
  split
  · rename_i h
    suffices strip (0:Rows N) (removeBoxes q {t}) (r+1) = 0 by rw [this,zero_mul]
    refine sum_eq_zero fun s _ => ?_
    split
    · rename_i hs
      have hh : addBoxes (addBoxes (0:Rows N) s) {t} = q := by rw [hs.2,h.1]
      have hm : Monotone (addBoxes (0:Rows N) s) := by rw [hs.2]; exact h.2
      have hi : t ∈ s := by
        by_contra hu
        apply hv (insert t s)
        rw [← hh]
        funext i
        by_cases hit : i=t <;> simp [addBoxes,hit,hu]
      have htop : Top s := by
        intro i hw j hj
        have := hm hj
        by_contra hu
        simp [addBoxes,hw,hu] at this
      have ht' : Top {t} := by
        intro i hw j hj
        have hie := mem_singleton.mp hw
        subst i
        have hq' := (mem_shapes.mp hq).1
        rw [← hh] at hq'
        have hh' := hq' hj
        have hj' := htop t hi j hj
        by_contra hu
        simp only [addBoxes,hi,hj',hu,mem_singleton_self,↓reduceIte,Pi.zero_apply] at hh'
        omega
      exact (hb ⟨s,t,htop,ht',hs.1,hi,hh⟩).elim
    · rfl
  · rfl

theorem jack_near (r : ℕ) (hn : r+2+(r+2) ≤ N) {p : Rows N}
    (hp : p ∈ shapes N (r+2)) (h : NearShape r p) :
    near α r = scaled (r+2) p := by
  refine pin hn hp _ (near_ones ..) ?_
  intro q hq hne
  rw [scalar_swap]
  by_contra hh
  exact hne ((near_support _ hn hq hh).unique h)

theorem jack_near_row (r : ℕ) (hn : r+2+(r+2) ≤ N) {p : Rows N}
    (hp : p ∈ shapes N (r+2)) (h : NearShape r p) :
    nearRow α r = scaled (r+2) (flipRows p) := by
  rw [← inverted_near,jack_near _ hn hp h,jack_dual _ hn hp]

end
end StanleyJackNearPieri.Exchange
