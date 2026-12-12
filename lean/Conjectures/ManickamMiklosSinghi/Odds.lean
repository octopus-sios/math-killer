import Conjectures.ManickamMiklosSinghi.BiasDescent
import Conjectures.ManickamMiklosSinghi.BoxCount

/-! Winning patterns by size, as a polynomial in the odds p/(1-p).
Initial ideals with free trailing coordinates count wins on larger slices. -/

namespace ManickamMiklosSinghi.Small
open Finset Bernoulli Ideals
noncomputable section

def winners (n : ℕ) (x : ℕ → ℝ) (p : ℝ) (j : ℕ) :=
  ((range n).powersetCard j).filter (fun S => p < ∑ i ∈ S,x i)

def poly (n : ℕ) (c : ℕ → ℕ) (r : ℝ) :=
  ∑ j ∈ range (n+1),(c j:ℝ)*r^j

theorem poly_identity {n} (x : ℕ → ℝ) (p : ℝ) (hp : p < 1) :
    strictExceedance (fun i : Fin n => x i.val) p =
    poly n (fun j => (winners n x p j).card) (p/(1-p)) * (1-p)^n := by
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  let f := fun v : Cube n => (support v).map e
  have he : univ.map e = range n := by
    ext i
    simp only [mem_map,mem_univ,true_and,mem_range]
    exact ⟨by rintro ⟨j,rfl⟩; exact j.isLt,fun hi => ⟨⟨i,hi⟩,rfl⟩⟩
  have hf (v : Cube n) : f v ⊆ range n := by
    rw [← he]
    exact map_subset_map.mpr (subset_univ _)
  have hc : ∀ v ∈ (univ : Finset (Cube n)), (support v).card ∈ range (n+1) :=
    fun v _ => mem_range.mpr (Nat.lt_succ_iff.mpr (by simpa using card_le_univ (support v)))
  unfold strictExceedance poly
  rw [← sum_fiberwise_of_maps_to (g:=fun v : Cube n => (support v).card) hc, sum_mul]
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hmass : (p/(1-p))^j * (1-p)^n = p^j*(1-p)^(n-j) := by
    rw [div_pow,show (1-p)^n = (1-p)^j*(1-p)^(n-j) by
      rw [← pow_add,Nat.add_sub_of_le hj'],← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (sub_pos.mpr hp).ne')]
  rw [mul_assoc,hmass,← nsmul_eq_mul,← sum_const]
  rw [← sum_filter]
  apply sum_bij (fun v _ => f v)
  · intro v hv
    obtain ⟨h,h'⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hf v,by unfold f; rw [card_map]; exact (mem_filter.mp h).2⟩,?_⟩
    unfold f
    rw [sum_map]
    exact h'
  · intro v _ w _ h
    have hh : support v = support w := (map_injective e) h
    funext i
    have hu : i ∈ support v ↔ i ∈ support w := by rw [hh]
    simpa [support] using hu
  · intro S hS
    obtain ⟨h1,h2⟩ := mem_filter.mp hS
    obtain ⟨hu,hs⟩ := mem_powersetCard.mp h1
    let v : Cube n := fun i => decide (i.val ∈ S)
    have h : f v = S := by
      ext i
      simp only [f,support,mem_map,mem_filter,mem_univ,true_and,v,decide_eq_true_eq]
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact hq
      · intro hi
        exact ⟨⟨i,mem_range.mp (hu hi)⟩,hi,rfl⟩
    rw [← h] at hs h2
    unfold f at hs h2
    rw [card_map] at hs
    rw [sum_map] at h2
    exact ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hs⟩,h2⟩,h⟩
  · intro v hv
    rw [(mem_filter.mp (mem_filter.mp hv).1).2]

theorem odds {n} (x : ℕ → ℝ) (p : ℝ) (hp : p < 1)
    (h : strictExceedance (fun i : Fin (n+1) => x i.val) p ≤ p) :
    let r := p/(1-p)
    poly (n+1) (fun j => (winners (n+1) x p j).card) r ≤ r*(1+r)^n := by
  rw [poly_identity x p hp] at h
  have h1 : (1+p/(1-p))*(1-p)=1 := by
    rw [add_mul,div_mul_cancel₀ _ (sub_pos.mpr hp).ne']
    ring
  apply le_of_mul_le_mul_right _ (pow_pos (sub_pos.mpr hp) (n+1))
  apply h.trans_eq
  rw [pow_succ,← mul_assoc,mul_assoc (p/(1-p)),← mul_pow,h1,one_pow,mul_one,
    div_mul_cancel₀ _ (sub_pos.mpr hp).ne']

def pad (n j : ℕ) (l : List ℕ) : List ℕ :=
  if l.length ≤ j then List.replicate (j-l.length) n ++ l else List.replicate j 0

def count (n j : ℕ) (l : List ℕ) : ℕ :=
  if l.length ≤ j then ways n (pad n j l) else 0

def unionCount (n : ℕ) (l r : List ℕ) (j : ℕ) : ℕ :=
  if l.length ≤ j ∧ r.length ≤ j then
    count n j l + count n j r - ways n (meet (pad n j l) (pad n j r))
  else count n j l + count n j r

structure Ordered (n : ℕ) (x : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ x i
  mono : ∀ i j, i ≤ j → j < n → x j ≤ x i

variable {n : ℕ} {x : ℕ → ℝ} {p : ℝ}

theorem one (h : Ordered n x) (l : List ℕ) (hl : ∀ i ∈ l,i ≤ n)
    (hw : p < value x l) (j : ℕ) (hj : l.length ≤ j) :
    boxes n (pad n j l) ⊆ winners n x p j := by
  intro S hs
  obtain ⟨hh,hc⟩ := bounds hs
  have hm : (pad n j l).length=j := by
    simp [pad,hj]
  have hu : ∀ i ∈ pad n j l,i ≤ n := by
    simp only [pad,ite_eq_left hj,List.mem_append,List.mem_replicate]
    rintro i (⟨_,rfl⟩|hi)
    · exact le_rfl
    · exact hl i hi
  have hle (d : ℕ) : value x l ≤ value x (List.replicate d n ++ l) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [List.replicate_succ,List.cons_append,value]
      exact ih.trans (le_add_of_nonneg_left (h.nn _))
  have hz : value x l ≤ value x (pad n j l) := by
    rw [pad,ite_eq_left hj]
    exact hle _
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hh,hc.trans hm⟩,
    hw.trans_le (hz.trans (lower x h.mono _ hu hs))⟩

theorem two (h : Ordered n x) (l r : List ℕ) (hl : ∀ i ∈ l,i ≤ n) (hr : ∀ i ∈ r,i ≤ n)
    (hw : p < value x l) (hv : p < value x r) (j : ℕ) :
    unionCount n l r j ≤ (winners n x p j).card := by
  by_cases h1 : l.length ≤ j
  · by_cases h2 : r.length ≤ j
    · have he := card_union_add_card_inter (boxes n (pad n j l)) (boxes n (pad n j r))
      have hc := card_le_card (union_subset (one h l hl hw j h1) (one h r hr hv j h2))
      have hi := card_le_card (inter_boxes n (pad n j l) (pad n j r))
      simp only [card_boxes] at he hi
      simp only [unionCount,count,h1,h2,and_self,ite_true]
      omega
    · simpa [unionCount,count,h1,h2,card_boxes] using card_le_card (one h l hl hw j h1)
  · by_cases h2 : r.length ≤ j
    · simpa [unionCount,count,h1,h2,card_boxes] using card_le_card (one h r hr hv j h2)
    · simp [unionCount,count,h1,h2]

theorem poly_bound (h : Ordered n x) (l r : List ℕ) (hl : ∀ i ∈ l,i ≤ n)
    (hr : ∀ i ∈ r,i ≤ n) (hw : p < value x l) (hv : p < value x r)
    {t : ℝ} (ht : 0 ≤ t) :
    poly n (unionCount n l r) t ≤ poly n (fun j => (winners n x p j).card) t :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast two h l r hl hr hw hv j) (pow_nonneg ht _)

end
end ManickamMiklosSinghi.Small
