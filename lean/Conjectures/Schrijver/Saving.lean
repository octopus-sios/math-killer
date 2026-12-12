import Conjectures.Schrijver.Deletion
import Conjectures.Schrijver.Independent

/-! Delete a large independent set of maximum-degree vertices first.
The accounting uses one credit at each remaining unpinned maximum:
(number of repeats) + (credits lost) = d+1 per deletion. -/
namespace SchrijverEulerianOrientations
open Finset
noncomputable section

variable {V C U : Type*} [LinearOrder V] [Fintype V] [Fintype C] [Nonempty C]

namespace Graph
def high (G : Graph V) (s : Finset V) (d : ℕ) := s.filter fun i => G.deg s i = d
def repeats (G : Graph V) (s : Finset V) (w : V) (d : ℕ) :=
  (G.N s w).filter fun i => G.deg s i ≠ d

omit [Fintype V] [Nonempty C] in
theorem credit {G : Graph V} {s : Finset V} {w : V} {d : ℕ} (hm : G.Small s d)
    (hw : w ∈ s) (hd : G.deg s w = d) (hp : 0 < d) :
    (G.repeats s w d).card + (G.high s d).card = d+1 + (G.high (s.erase w) d).card := by
  let h := G.high s d
  let N := G.N s w
  have he : G.high (s.erase w) d = (h.erase w) \ N := by
    ext i
    simp only [h,N,high,mem_filter,mem_N,mem_sdiff,mem_erase,G.deg_erase hw]
    by_cases hi : i ∈ s
    · have := hm i hi
      split <;> simp_all <;> omega
    simp [hi]
  have hr : G.repeats s w d = N \ h.erase w := by
    ext i
    by_cases hi : i=w
    · subst i; simp [N,repeats,G.irr]
    simp [N,repeats,h,high,hi]; tauto
  have hc : (h.erase w).card + 1 = h.card :=
    card_erase_add_one (mem_filter.mpr ⟨hw,hd⟩)
  have hc' : N.card = d := hd
  rw [hr,he,card_sdiff,card_sdiff,inter_comm N]
  change _ + h.card = _
  have := card_le_card (inter_subset_left (s₁ := h.erase w) (s₂ := N))
  have := card_le_card (inter_subset_right (s₁ := h.erase w) (s₂ := N))
  omega

end Graph

namespace System
variable {S : System C U} {G : Graph V} {s : Finset V} {w : V} {d : ℕ}
    {u : V → U} {r : ℝ}

structure Saving (S : System C U) (d : ℕ) (r : ℝ) where
  pos : 0 < r
  le : r ≤ 1
  live : ℕ → U → Prop
  down : ∀ {k z}, live k z → 0 < k → ∀ x, live (k-1) (S.fixAt z x)
  pay : ∀ {b z t}, live d z → live b t → 0 < b → b < d →
    ∑ x, S.val z x * S.price (b-1) (S.fixAt t x) ^ d ≤ S.price d z * (r * S.price b t) ^ d

variable (R : S.Saving d r)

omit [Fintype V] [Nonempty C] in
theorem save_step (hu : S.Valid G s u) (hl : ∀ i ∈ s, R.live (G.deg s i) (u i))
    (hm : G.Small s d) (hw : w ∈ s) (hd : G.deg s w = d) (hp : 0 < d)
    (hpos : ∀ i ∈ s, 0 < S.cost G s u i) :
    (∑ x, S.val (u w) x * S.budget G (s.erase w) (S.next G u w x)) ≤
      S.budget G s u * r^(G.repeats s w d).card := by
  let t := (s.erase w).filter fun i => ¬G.adj w i
  let k := S.cost G s u
  let f (x : C) (i : V) := S.price (G.deg s i - 1) (S.fixAt (u i) x)
  let q (i) := (if G.deg s i ≠ d then r else 1) * k i
  have he (v : V → ℝ) : (∏ i ∈ s.erase w, v i) =
      (∏ i ∈ G.N s w, v i) * ∏ i ∈ t, v i := by
    rw [← G.N_erase, Graph.N]
    exact (prod_filter_mul_prod_filter_not _ _ _).symm
  have ht : 0 < ∏ i ∈ t, k i :=
    prod_pos fun i hi => hpos i (mem_of_mem_erase (mem_filter.mp hi).1)
  have hx (x) : S.budget G (s.erase w) (S.next G u w x) =
      (∏ i ∈ G.N s w, f x i) * ∏ i ∈ t, k i := by
    rw [budget, he]
    congr 1
    · apply prod_congr rfl
      intro i hi
      simp only [cost, G.deg_erase hw, next, (G.mem_N.mp hi).2, ite_true, f]
    · apply prod_congr rfl
      intro i hi
      simp [cost, G.deg_erase hw, next, (mem_filter.mp hi).2, k]
  have hq (i) (hi : i ∈ G.N s w) : 0 < q i := by
    apply mul_pos _ (hpos _ (G.mem_N.mp hi).1)
    split; exact R.pos; exact one_pos
  have hn : (G.N s w).card = d := hd
  have hb : S.budget G s u * r^(G.repeats s w d).card =
      k w * (∏ i ∈ G.N s w, q i) * ∏ i ∈ t, k i := by
    rw [budget, ← mul_prod_erase _ _ hw, he, Graph.repeats,← prod_const, prod_filter (s := G.N s w)]
    unfold q k
    rw [prod_mul_distrib]
    ring
  simp only [hx,hb,← mul_assoc,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ ht.le
  apply (star (G.N s w) (hn.symm ▸ hp) (S.val (u w)) f (k w) q (S.nonneg _)
    (fun _ _ _ => S.nn _ _) hq ?_).1
  intro i hi
  obtain ⟨hi',ha⟩ := G.mem_N.mp hi
  have hw' := hl w hw
  rw [hd] at hw'
  rw [hn]
  unfold q k cost
  rw [hd]
  split
  · next h => exact R.pay hw' (hl _ hi') (adj_pos hw ha) ((hm _ hi').lt_of_ne h)
  · rw [one_mul,← hd]
    exact S.pair (hu _ hw) (hu _ hi') (adj_pos hw ha) (by rw [hd]; exact hm _ hi')

theorem saving (hu : S.Valid G s u) (hl : ∀ i ∈ s, R.live (G.deg s i) (u i))
    (hm : G.Small s d) (hp : 0 < d)
    {I : Finset V} (hi : I ⊆ G.high s d) (hn : G.Indep I) :
    S.Z G s u * r^(G.high s d).card ≤ S.budget G s u * r^((d+1)*I.card) := by
  induction I using Finset.induction_on generalizing s u with
  | empty =>
    -- For empty I it is enough that r ≤ 1.
    simp only [card_empty,Nat.mul_zero,pow_zero,mul_one]
    exact (mul_le_mul_of_nonneg_right (bound hu) (pow_nonneg R.pos.le _)).trans
      (mul_le_of_le_one_right (prod_nonneg fun _ _ => S.nn _ _)
        (pow_le_one₀ R.pos.le R.le))
  | @insert w I hw ih =>
    obtain ⟨hw',hd⟩ := mem_filter.mp (hi (mem_insert_self _ _))
    by_cases hpos : ∀ i ∈ s, 0 < S.cost G s u i
    · have hl' (x : C) (i) (h : i ∈ s.erase w) :
          R.live (G.deg (s.erase w) i) (S.next G u w x i) := by
        specialize hl i (mem_of_mem_erase h)
        rw [G.deg_erase hw', next]
        split
        · next ha => exact R.down hl (adj_pos hw' ha) _
        exact hl
      have hm' := hm.sub (erase_subset w s)
      have hi' : I ⊆ G.high (s.erase w) d := by
        intro i h
        obtain ⟨hs,ha⟩ := mem_filter.mp (hi (mem_insert_of_mem h))
        refine mem_filter.mpr ⟨mem_erase.mpr ⟨by rintro rfl; contradiction,hs⟩,?_⟩
        rw [G.deg_erase hw',ite_eq_right (hn w (mem_insert_self _ _) i (mem_insert_of_mem h)),ha]
      have hn' : G.Indep I := fun i h j k => hn i (mem_insert_of_mem h) j (mem_insert_of_mem k)
      have hz := save_step R hu hl hm hw' hd hp hpos
      have hx := sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_left
        (ih (hu.next hw' x) (hl' x) hm' hi' hn') (S.nonneg (u w) x))
      simp only [← mul_assoc,← sum_mul,← recur hw'] at hx
      have he := (mul_le_mul_of_nonneg_right hx (pow_nonneg R.pos.le (G.high s d).card)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz
          (pow_nonneg R.pos.le _)) (pow_nonneg R.pos.le _))
      rw [card_insert_of_notMem hw,Nat.mul_add,Nat.mul_one]
      apply le_of_mul_le_mul_right _ (pow_pos R.pos (G.high (s.erase w) d).card)
      convert he using 1
      · ring
      rw [mul_assoc, ← pow_add, mul_assoc (S.budget G s u), ← pow_add, mul_assoc,
        ← pow_add, show (d+1)*I.card+(d+1)+(G.high (s.erase w) d).card =
        (G.repeats s w d).card + ((d+1)*I.card + (G.high s d).card) by
          have := Graph.credit hm hw' hd hp; omega, Nat.add_assoc]
    · push Not at hpos
      obtain ⟨i,hi,h0⟩ := hpos
      have hz := le_antisymm h0 (S.nn _ _)
      rw [recur hi,budget,prod_eq_zero hi hz]
      simp [S.vanishes (hu i hi) hz]

end System
end
end SchrijverEulerianOrientations
