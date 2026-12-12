import Conjectures.StanleyJackBands

/-! Tagged hook extraction. Keeps an actual positive complement at every step. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Three (natPoly natural)

def Leaves (v u : Q) := ∃ w ∈ natPoly, v = w*u

theorem Leaves.one {v : Q} (hv : v ∈ natPoly) : Leaves v 1 := ⟨v,hv,(mul_one _).symm⟩
theorem Leaves.same (v : Q) : Leaves v v := ⟨1,natPoly.one_mem,(one_mul _).symm⟩

theorem Leaves.mul {v u y z : Q} (h : Leaves v u) (k : Leaves y z) :
    Leaves (v*y) (u*z) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := k
  exact ⟨w*t,natPoly.mul_mem hw ht,by ring⟩

theorem Leaves.prod {ι : Type*} {s : Finset ι} {v u : ι → Q}
    (h : ∀ i ∈ s, Leaves (v i) (u i)) : Leaves (∏ i ∈ s, v i) (∏ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact same _
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact (h a (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Leaves.pick {ι : Type*} {s : Finset ι} {v : ι → Q}
    (h : ∀ i ∈ s, v i ∈ natPoly) {i : ι} (hi : i ∈ s) :
    Leaves (∏ j ∈ s, v j) (v i) := by
  refine ⟨∏ j ∈ s.erase i, v j,natPoly.prod_mem ?_,(prod_erase_mul _ _ hi).symm⟩
  exact fun j hj => h j (mem_erase.mp hj).2

theorem lin_mem (i j : ℕ) : lin i j ∈ natPoly := Three.space_mem i j

def highHook (p : Rows N) (j : Fin N) (c : ℕ) :=
  lin (p j-1-c+1) (leg p j c)

theorem highs_col (p : Rows N) (j : Fin N) :
    highs p j = ∏ c ∈ range (p j), highHook p j c := by
  unfold highs
  rw [← prod_range_reflect]
  refine prod_congr rfl fun c hc => ?_
  have h := mem_range.mp hc
  unfold highHook
  rw [show p j - 1 - (p j - 1 - c) = c by omega]

theorem lows_mem (p : Rows N) (i : Fin N) : lows p i ∈ natPoly :=
  natPoly.prod_mem fun _ _ => lin_mem _ _
theorem highs_mem (p : Rows N) (i : Fin N) : highs p i ∈ natPoly :=
  natPoly.prod_mem fun _ _ => lin_mem _ _

theorem Leaves.cells {n : ℕ} {C : Finset ℕ} {F G : ℕ → Q}
    (hf : ∀ c, F c ∈ natPoly) (he : ∀ c ∈ C, c < n → F c = G c) :
    Leaves (∏ c ∈ range n, F c) (∏ c ∈ C, if c < n then G c else 1) := by
  let S := C.filter fun c => c < n
  have hs : S ⊆ range n := fun _ hc => mem_range.mpr (mem_filter.mp hc).2
  have hx : (∏ c ∈ S, F c) = ∏ c ∈ S, G c :=
    prod_congr rfl fun c hc => he c (mem_filter.mp hc).1 (mem_filter.mp hc).2
  rw [← prod_filter,← hx]
  exact ⟨∏ c ∈ range n \ S, F c,natPoly.prod_mem (fun c _ => hf c),
    (prod_sdiff hs).symm⟩

def leftTags (C : Finset ℕ) (h : ℕ → ℕ) (x : ℕ → Q) (c : ℕ) :=
  ∏ d ∈ C, if d < c then x c - x d - spanQ h d else 1

def rightTags (C : Finset ℕ) (h : ℕ → ℕ) (x : ℕ → Q) (c : ℕ) :=
  ∏ d ∈ C, if d < c+1 then x c - x d + spanQ h c else 1

def tags (C : Finset ℕ) (h : ℕ → ℕ) (x : ℕ → Q) :=
  ∏ c ∈ C, leftTags C h x c * rightTags C h x c

variable {p : Rows N} {s : Finset (Fin N)} (B : Band p s)
include B

theorem Band.left {c : ℕ} {i : Fin N} (he : p i = c) (hi : i.val = start p s c) :
    Leaves (lows p i) (leftTags (s.image p) (height p s) (anchor p s) c) := by
  unfold lows leftTags
  rw [he]
  refine Leaves.cells (fun _ => lin_mem _ _) ?_
  intro d hd h
  have ht := leg_cut B.old (show d < p i by omega)
  unfold lowHook anchor spanQ height lin
  rw [he,Nat.cast_sub (B.nonempty hd).le,Nat.cast_sub (show d ≤ c-1 by omega),
    Nat.cast_sub (show 1 ≤ c by omega),Nat.cast_one,← hi,← ht]
  push_cast
  ring

theorem Band.right {c : ℕ} {i : Fin N} (hs : i ∈ s) (he : p i = c)
    (hi : i.val+1 = cutoff p c) :
    Leaves (highs (addBoxes p s) i)
      (rightTags (s.image p) (height p s) (anchor p s) c) := by
  have hw : addBoxes p s i = c+1 := by simp [addBoxes,hs,he]
  rw [highs_col,hw]
  unfold rightTags
  refine Leaves.cells (fun _ => lin_mem _ _) ?_
  intro d _ h
  have ht : start p s d + leg (addBoxes p s) i d = i.val :=
    leg_cut B.new (show d < addBoxes p s i by omega)
  have hc : c ∈ s.image p := mem_image.mpr ⟨i,hs,he⟩
  unfold highHook anchor spanQ height lin
  rw [hw,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_sub (show d ≤ c by omega),
    Nat.cast_sub (B.nonempty hc).le,← hi,← ht]
  push_cast
  ring

theorem Band.tagged {c : ℕ} (hc : c ∈ s.image p) :
    Leaves (∏ i ∈ s.filter (fun i => p i=c), lows p i * highs (addBoxes p s) i)
      (leftTags (s.image p) (height p s) (anchor p s) c *
       rightTags (s.image p) (height p s) (anchor p s) c) := by
  have ht := B.nonempty hc
  obtain ⟨i,hi,he,hv⟩ := B.index hc 0 (by unfold height; omega)
  obtain ⟨j,hj,hf,hw⟩ := B.index hc (height p s c - 1) (by unfold height; omega)
  unfold height at hw
  rw [prod_mul_distrib]
  have subtag {F : Fin N → Q} {u : Q} {k : Fin N} (hf : ∀ i, F i ∈ natPoly)
      (hk : k ∈ s) (hc' : p k = c) (hh : Leaves (F k) u) :
      Leaves (∏ i ∈ s.filter (fun i => p i=c), F i) u := by
    obtain ⟨a,ha,hm⟩ := Leaves.pick (s := s.filter fun i => p i=c)
      (v := F) (fun i _ => hf i) (mem_filter.mpr ⟨hk,hc'⟩)
    obtain ⟨b,hb,hn⟩ := hh
    exact ⟨a*b,natPoly.mul_mem ha hb,by rw [hm,hn,mul_assoc]⟩
  exact (subtag (lows_mem p) hi he (B.left he hv)).mul
    (subtag (highs_mem _) hj hf (B.right hj hf (by omega)))

theorem Band.bulk :
    Leaves (H p * H' (addBoxes p s) * U p s)
      (tags (s.image p) (height p s) (anchor p s)) := by
  unfold tags
  have ht := Leaves.prod (fun _ hc => B.tagged hc)
  rw [prod_fiberwise_of_maps_to (fun i hi => mem_image_of_mem p hi)] at ht
  let G (i : Fin N) := lows p i * highs (addBoxes p s) i
  have he : (∏ i ∈ s, G i) = ∏ i, if i ∈ s then G i else 1 := by
    rw [← prod_filter, filter_mem_eq_inter,univ_inter]
  change Leaves (∏ i ∈ s, G i) _ at ht
  rw [he] at ht
  rw [H_lows,show H' (addBoxes p s) = ∏ i, highs (addBoxes p s) i from rfl,
    up_hooks p s B.old B.new,hookPieri,← prod_mul_distrib,← prod_mul_distrib]
  obtain ⟨a,ha,heq⟩ := ht
  have aux : Leaves (∏ i, lows p i * highs (addBoxes p s) i *
        (if i ∈ s then 1 else rowHooks p i / rowHooks (addBoxes p s) i))
      (∏ i, if i ∈ s then G i else 1) := by
    refine Leaves.prod fun i _ => ?_
    by_cases hi : i ∈ s
    · simp only [hi,↓reduceIte,mul_one]; exact Leaves.same _
    · simp only [hi,↓reduceIte,row_ratio]
      apply Leaves.one
      have h₁ := lows_ne p i
      have h₂ := lows_ne (addBoxes p s) i
      have h₃ := highs_ne (addBoxes p s) i
      convert natPoly.mul_mem (highs_mem p i) (lows_mem (addBoxes p s) i) using 1
      field_simp
  obtain ⟨b,hb,hb'⟩ := aux
  exact ⟨b*a,natPoly.mul_mem hb ha,by rw [hb',heq,mul_assoc]⟩

end
end StanleyJackNearPieri.Exchange
