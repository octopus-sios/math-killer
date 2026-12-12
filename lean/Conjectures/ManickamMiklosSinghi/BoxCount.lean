import Conjectures.ManickamMiklosSinghi.Foundation

/-!
# Counting the union of two initial ideals
Subsets of the naturals, with the largest coordinate exposed first.
A cap is an *exclusive* bound. Neither counting nor intersecting
requires enumerating the subsets in Lean.
-/
namespace ManickamMiklosSinghi.Ideals
open Finset

def boxes (u : ℕ) : List ℕ → Finset (Finset ℕ)
  | [] => {∅}
  | c::cs => (range (min u c)).biUnion fun i => (boxes i cs).image (insert i)

def subtotal (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => subtotal f n + f n

theorem subtotal_eq (f : ℕ → ℕ) (n : ℕ) : subtotal f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [subtotal]
  | succ n ih => rw [subtotal,ih,sum_range_succ]

def ways (u : ℕ) : List ℕ → ℕ
  | [] => 1
  | c::cs => subtotal (fun i => ways i cs) (min u c)

theorem mem_boxes {u c : ℕ} {l : List ℕ} {S : Finset ℕ} :
    S ∈ boxes u (c::l) ↔ ∃ i < min u c, ∃ T ∈ boxes i l, insert i T = S := by
  simp [boxes]

theorem bounds {u : ℕ} {l : List ℕ} {S : Finset ℕ} (h : S ∈ boxes u l) :
    S ⊆ range u ∧ S.card = l.length := by
  induction l generalizing u S with
  | nil =>
    simp [boxes] at h
    simp [h]
  | cons c cs ih =>
    obtain ⟨i,hi,T,hT,rfl⟩ := mem_boxes.mp h
    obtain ⟨ht,hc⟩ := ih hT
    have hu := (lt_min_iff.mp hi).1
    have hn : i ∉ T := fun h => (Nat.lt_irrefl i) (mem_range.mp (ht h))
    exact ⟨insert_subset (mem_range.mpr hu) (ht.trans (range_mono hu.le)),
      by rw [card_insert_of_notMem hn,hc,List.length_cons]⟩

theorem unique {i j : ℕ} {l r : List ℕ} {S T : Finset ℕ}
    (hs : S ∈ boxes i l) (ht : T ∈ boxes j r) (he : insert i S = insert j T) :
    i=j ∧ S=T := by
  have hl (a) (ha : a ∈ S) := mem_range.mp ((bounds hs).1 ha)
  have hr (a) (ha : a ∈ T) := mem_range.mp ((bounds ht).1 ha)
  have hij : i ≤ j := by
    rcases mem_insert.mp (he ▸ mem_insert_self i S : i ∈ insert j T) with h|h
    · exact h.le
    · exact (hr i h).le
  have hji : j ≤ i := by
    rcases mem_insert.mp (he.symm ▸ mem_insert_self j T : j ∈ insert i S) with h|h
    · exact h.le
    · exact (hl j h).le
  have h := le_antisymm hij hji
  subst j
  have hS : i ∉ S := fun h => (Nat.lt_irrefl i) (hl i h)
  have hT : i ∉ T := fun h => (Nat.lt_irrefl i) (hr i h)
  exact ⟨rfl,by simpa [hS,hT] using congrArg (fun U : Finset ℕ => U.erase i) he⟩

theorem card_boxes (u : ℕ) (l : List ℕ) : (boxes u l).card = ways u l := by
  induction l generalizing u with
  | nil => simp [boxes,ways]
  | cons c cs ih =>
    rw [boxes,ways,subtotal_eq,card_biUnion]
    · apply sum_congr rfl
      intro i _
      rw [card_image_of_injOn,ih]
      exact fun _ hs _ ht he => (unique hs ht he).2
    · intro i _ j _ hij
      apply disjoint_left.mpr
      intro U hi hj
      obtain ⟨S,hs,rfl⟩ := mem_image.mp hi
      obtain ⟨T,ht,he⟩ := mem_image.mp hj
      exact hij (unique hs ht he.symm).1

def meet : List ℕ → List ℕ → List ℕ
  | c::cs, d::ds => min c d :: meet cs ds
  | _, _ => []

theorem inter_boxes (u : ℕ) (l r : List ℕ) :
    boxes u l ∩ boxes u r ⊆ boxes u (meet l r) := by
  induction l generalizing u r with
  | nil => cases r <;> simp [meet]
  | cons c cs ih =>
    cases r with
    | nil => simp [meet]
    | cons d ds =>
      intro S h
      obtain ⟨hl,hr⟩ := mem_inter.mp h
      obtain ⟨i,hi,T,ht,rfl⟩ := mem_boxes.mp hl
      obtain ⟨j,hj,V,hv,he⟩ := mem_boxes.mp hr
      obtain ⟨rfl,rfl⟩ := unique ht hv he.symm
      rw [meet]
      exact mem_boxes.mpr ⟨i,by omega,T,ih _ _ (mem_inter.mpr ⟨ht,hv⟩),rfl⟩

def value (x : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | c::cs => x (c-1) + value x cs

theorem lower {n : ℕ} (x : ℕ → ℝ) (hx : ∀ i j, i ≤ j → j < n → x j ≤ x i)
    (l : List ℕ) (hl : ∀ i ∈ l, i ≤ n) {u : ℕ} {S : Finset ℕ} (h : S ∈ boxes u l) :
    value x l ≤ ∑ i ∈ S,x i := by
  induction l generalizing u S with
  | nil =>
    simp [boxes] at h
    simp [h,value]
  | cons c cs ih =>
    obtain ⟨i,hi,T,ht,rfl⟩ := mem_boxes.mp h
    have hn : i ∉ T := fun h => (Nat.lt_irrefl i) (mem_range.mp ((bounds ht).1 h))
    have hc := hl c (by simp)
    rw [value,sum_insert hn]
    exact add_le_add (hx _ _ (by omega) (by omega)) (ih (fun j hj => hl j (by simp [hj])) ht)

structure Bad (n k t : ℕ) (x : ℕ → ℝ) : Prop where
  sorted : ∀ i j, i ≤ j → j < n → x j ≤ x i
  total : ∑ i ∈ range n,x i = 0
  few : (good (range n) k x).card < t

variable {n k t : ℕ} {x : ℕ → ℝ}

theorem included (h : Bad n k t x) {l : List ℕ}
    (hl : l.length=k ∧ ∀ i ∈ l,i ≤ n) (hp : 0 ≤ value x l) :
    boxes n l ⊆ good (range n) k x := by
  intro S hs
  obtain ⟨hu,hc⟩ := bounds hs
  exact mem_good.mpr ⟨⟨hu,hc.trans hl.1⟩,hp.trans (lower x h.sorted l hl.2 hs)⟩

theorem pair (h : Bad n k t x) (l r : List ℕ)
    (hl : l.length=k ∧ ∀ i ∈ l,i ≤ n) (hr : r.length=k ∧ ∀ i ∈ r,i ≤ n)
    (hv : t + ways n (meet l r) ≤ ways n l + ways n r)
    (hp : 0 ≤ value x l) : value x r < 0 := by
  by_contra! hq
  have hu := (card_le_card (union_subset (included h hl hp) (included h hr hq))).trans_lt h.few
  have hi := card_le_card (inter_boxes n l r)
  have he := card_union_add_card_inter (boxes n l) (boxes n r)
  simp only [card_boxes] at hi he
  omega

theorem single (h : Bad n k t x) (l : List ℕ)
    (hl : l.length=k ∧ ∀ i ∈ l,i ≤ n) (hv : t ≤ ways n l) : value x l < 0 := by
  by_contra! hp
  have hc := (card_le_card (included h hl hp)).trans_lt h.few
  rw [card_boxes] at hc
  exact hc.not_ge hv

theorem mms (hn : 0 < n) (he : (n-1).choose (k-1) = t)
    (h : ∀ y, Bad n k t y → False) : MMSHolds n k := by
  apply (mms_iff_sorted_zero hn).mpr
  intro x hs hx
  by_contra! hcnt
  let y := fun i : ℕ => if hi : i < n then x ⟨i,hi⟩ else 0
  let e : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have hE : univ.map e = range n := by
    ext i
    simp only [mem_map,mem_univ,true_and,mem_range]
    exact ⟨by rintro ⟨j,rfl⟩; exact j.isLt,fun hi => ⟨⟨i,hi⟩,rfl⟩⟩
  have hy : y ∘ e = x := by
    funext i
    exact dif_pos i.isLt
  apply h y
  constructor
  · intro i j hij hj
    simp only [y,dif_pos hj,dif_pos (hij.trans_lt hj)]
    exact hs hij
  · rw [← hE,sum_map]
    exact (congrArg (fun f : Fin n → ℝ => ∑ i,f i) hy).trans hx
  · have H := good_map e univ k y
    rw [hE,hy] at H
    rw [← H,card_map,← he]
    exact hcnt

end ManickamMiklosSinghi.Ideals
