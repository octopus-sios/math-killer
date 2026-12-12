import Conjectures.StanleyJackCap
import Conjectures.StanleyJackBudget

/-! Nonvanishing of the signed pairing forces dominance by the conjugate.
A single surviving word on the left works simultaneously for every
budget on the right, even when intermediate triangular bounds in the
construction are not monotone. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Power

def signed (n : ℕ) (f g : Cycles → Q) := avg (-1) n (fun s => f s * g s)

theorem signed_adj (i n : ℕ) (f g : Cycles → Q) :
    signed (n+i) (cut i f) g = signed n f (addCycles (-1) i g) := by
  let F (u v : Cycles) := f v * g (u+v)
  calc
    _ = avg (-1) (n+i) (part i F) := by
      refine avg_congr _ _ fun p => ?_
      unfold cut part
      rw [mul_comm, ← splits_mul]
      refine splits_congr _ fun u v he => ?_
      by_cases h : u.sum = i <;> simp [select,F,h,he,mul_comm]
    _ = _ := by
      rw [mass_split _ _ _ (by omega),Nat.add_sub_cancel]
      unfold signed addCycles avg F
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

def Covered (p : Rows N) (g : Cycles → Q) :=
  ∀ k b, Budget k b g → (cap p k:ℤ) ≤ b

private theorem cover_step (p : Rows N) (hp : Monotone p) (s : Finset (Fin N)) (hs : Top s)
    (g : Cycles → Q) (hc : Covered p (addCycles (-1) s.card g)) :
    Covered (addBoxes p s) g := by
  intro k b h
  have he := hc _ _ (h.contract s.card k (Or.inl rfl))
  simp only [ite_true,sub_zero] at he
  cases k with
  | zero => simpa [cap] using he
  | succ k =>
    have ht := hc _ _ (h.contract s.card k (Or.inr rfl))
    rw [ite_eq_right (Nat.succ_ne_self k)] at ht
    rw [cap_step p hp s hs k]
    omega

private theorem top_grow {p : Rows N} (hp : Monotone p) {s} (hs : Top s) :
    Monotone (addBoxes p s) := by
  intro i j h
  have := hp h
  have he : i ∈ s → j ∈ s := fun hi => hs i hi j h
  by_cases hi : i ∈ s
  · simp [addBoxes,hi,he hi,this]
  · by_cases hj : j ∈ s <;> simp [addBoxes,hi,hj] <;> omega

theorem surviving_word {p : Rows N} {f} (h : Triangular p f)
    (g : Cycles → Q) (hfg : signed (boxes p) f g ≠ 0) :
    ∃ r : Rows N, Monotone r ∧ boxes r = boxes p ∧ Dominated r p ∧ Covered r g := by
  induction h generalizing g with
  | start =>
    refine ⟨0,fun _ _ _ => le_rfl,rfl,fun _ _ => le_rfl,?_⟩
    intro k b hb
    have hg : g ≠ fun _ => 0 := by
      rintro rfl
      exact hfg (by simp [signed,avg])
    simpa [cap] using hb.nonneg hg
  | zero => exact (hfg (by simp [signed,avg])).elim
  | @add p f F _ _ hf hF =>
    by_cases hz : signed (boxes p) f g = 0
    · apply hF g
      intro he
      apply hfg
      unfold signed avg at hz he ⊢
      simp only [add_mul,mul_add,sum_add_distrib,hz,he,add_zero]
    · exact hf g hz
  | @scale p f a _ ih =>
    apply ih g
    intro he
    apply hfg
    calc
      _ = a * signed (boxes p) f g := by
        unfold signed avg
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [he,mul_zero]
  | @column p f s hs _ ih =>
    rw [boxes_add,signed_adj] at hfg
    obtain ⟨r,hr,he,hd,hc⟩ := ih _ hfg
    refine ⟨addBoxes r s,top_grow hr hs,by rw [boxes_add,boxes_add,he],?_,
      cover_step _ hr s hs g hc⟩
    intro t ht
    rw [top_add,top_add]
    exact Nat.add_le_add_right (hd t ht) _
  | @lower p q f he hd _ ih =>
    rw [← he] at hfg
    obtain ⟨r,hr,hb,hl,hc⟩ := ih g hfg
    exact ⟨r,hr,hb.trans he,fun t ht => (hl t ht).trans (hd t ht),hc⟩

theorem signed_dominance {p q : Rows N} {f g} (hf : Triangular p f)
    (hg : Triangular q g) (φ : Q →+* Q)
    (hne : signed (boxes p) f (fun s => φ (g s)) ≠ 0) :
    Dominated (flipRows p) q := by
  obtain ⟨r,hr,he,hd,hc⟩ := surviving_word hf _ hne
  intro t ht
  rw [flip_prefix p ht]
  apply (cap_anti hr he hd _).trans
  exact_mod_cast hc _ _ (budget_tri hg φ t ht)

theorem score_lt_of_dom {p q : Rows N} (hd : Dominated p q) (hne : p ≠ q) :
    score p < score q := by
  by_contra hn
  have hx (s : Finset (Fin N)) (hs : Top s) :
      ∑ i ∈ s, p i = ∑ i ∈ s, q i :=
    (hd s hs).eq_or_lt.resolve_right fun he => hn (strict_score p q hd s hs he)
  apply hne
  funext i
  let s := univ.filter (fun j => i < j)
  have hs : Top s := fun j hj k hk =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 hk⟩
  have ht : Top (insert i s) := by
    intro j hj k hk
    rcases mem_insert.mp hj with rfl|hh
    · rcases hk.eq_or_lt with rfl|hl
      · exact mem_insert_self ..
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hl⟩)
    · exact mem_insert_of_mem (hs _ hh _ hk)
  have he := hx _ ht
  have hu : i ∉ s := by simp [s]
  rw [sum_insert hu,sum_insert hu,hx _ hs] at he
  exact Nat.add_right_cancel he

end
end StanleyJackNearPieri.Exchange
