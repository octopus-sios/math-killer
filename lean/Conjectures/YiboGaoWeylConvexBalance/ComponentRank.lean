import Conjectures.YiboGaoWeylConvexBalance.Transport

/-! # A rank bound per diagram component, not per ambient group -/

namespace YiboGaoWeylConvexBalance.Cuts

open CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

noncomputable section
open Classical Finset

omit [Group W] in
private lemma excess {U D : Finset W} (f : B → Finset W) (S : Finset B)
    {i j : B} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
    (hd : D.card ≤ (f i ∩ f j).card) (hu : U ⊆ D ∪ S.biUnion f) :
    U.card ≤ ∑ a ∈ S, (f a).card := by
  let R := (S.erase i).biUnion f
  have eq : S.biUnion f = f i ∪ R := by
    conv_lhs => rw [← insert_erase hi]
    rw [biUnion_insert]
  have sub : f j ⊆ R := fun x hx => mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,hj⟩,hx⟩
  have subset : f i ∩ f j ⊆ f i ∩ R := fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).1,sub (mem_inter.mp hx).2⟩
  have le := (card_le_card hu).trans (card_union_le _ _)
  rw [eq] at le
  have := card_union_add_card_inter (f i) R
  have := card_le_card subset
  have sum : R.card ≤ ∑ a ∈ S.erase i, (f a).card := card_biUnion_le
  rw [← sum_erase_add _ _ hi]
  omega

/-- A rank bound on one detached factor with an active direction.
No assertion that C is a Cartesian product is needed. -/
theorem detached_bound_at {C : Finset W} (cv : Convex cs C) {x : W} (hx : x ∈ C)
    (small : ∀ i, 2 * (sector cs C x i).card ≤ C.card)
    (S : Finset B) (sep : Detached M S)
    (active : ∃ i ∈ S, (sector cs C x i).Nonempty)
    {k : ℕ} (rank : S.card ≤ k)
    (pair : S.card = k → ∃ i ∈ S, ∃ j ∈ S, M i j = 2) :
    AtLeast cs C k := by
  let f := sector cs C x
  let T := S.filter fun i => (f i).Nonempty
  let D := C.filter fun y => ∀ i ∈ S, ¬away cs x i y
  have sub : T ⊆ S := filter_subset _ _
  have union : C ⊆ D ∪ T.biUnion f := by
    intro y hy
    by_cases h : ∀ i ∈ S, ¬away cs x i y
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
    push Not at h
    obtain ⟨i,hi,hit⟩ := h
    have mem : y ∈ f i := mem_filter.mpr ⟨hy,hit⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,⟨y,mem⟩⟩,mem⟩)
  have neigh (i) (hi : i ∈ T) := sector_neighbour cs cv hx i (mem_filter.mp hi).2
  obtain ⟨b,hb,hb'⟩ := active
  have hbT : b ∈ T := mem_filter.mpr ⟨hb,hb'⟩
  have leT := (card_le_card sub).trans rank
  have kp : 0 < k := (card_pos.mpr (show T.Nonempty from ⟨b,hbT⟩)).trans_le leT
  by_contra bad
  have bound (i : B) : k * (f i).card < C.card := by
    obtain ⟨t,ht,eq⟩ := sector_wall cs C x i
    have le := small i
    rw [min_eq_left (by omega)] at eq
    exact lt_of_not_ge (fun h => bad ⟨t,ht,by rwa [eq]⟩)
  have total : k * (∑ i ∈ T, (f i).card) < T.card * C.card := by
    rw [Finset.mul_sum]
    simpa using sum_lt_sum_of_nonempty (show T.Nonempty from ⟨b,hbT⟩) (fun i _ => bound i)
  rcases leT.eq_or_lt with eq|lt
  · have eqS : T = S := eq_of_subset_of_card_le sub (by omega)
    obtain ⟨i,hi,j,hj,hij⟩ := pair (by rw [← eqS,eq])
    have it : i ∈ T := eqS.symm ▸ hi
    have jt : j ∈ T := eqS.symm ▸ hj
    obtain ⟨g,good⟩ := copy_pair cs cv hij (neigh i it) (neigh j jt)
    have d : D.card ≤ (f i ∩ f j).card := by
      apply card_le_card_of_injOn (fun y => g*y)
      · intro y hy
        obtain ⟨m,miss⟩ := mem_filter.mp hy
        have comm := orthogonal cs sep (v := y*x⁻¹) miss
        exact good y m (miss i hi) (miss j hj) (comm i hi) (comm j hj)
      · exact fun y _ z _ h => mul_left_cancel h
    have ne : i ≠ j := by intro e; subst j; simp at hij
    have le := Nat.mul_le_mul_left k (excess f T it jt ne d union)
    rw [eq] at total
    omega
  · have d : D.card ≤ (f b).card := by
      apply card_le_card_of_injOn (fun y => cs.simple b*y)
      · intro y hy
        obtain ⟨m,miss⟩ := mem_filter.mp hy
        have comm := orthogonal cs sep (v := y*x⁻¹) miss
        exact copy_neighbour cs cv m (neigh b hbT) (miss b hb) (comm b hb)
      · exact fun y _ z _ h => mul_left_cancel h
    have le := ((card_le_card union).trans (card_union_le _ _)).trans
      (Nat.add_le_add d (card_biUnion_le (t := f)))
    have mul := Nat.mul_le_mul_left k le
    rw [Nat.mul_add] at mul
    have cap := Nat.mul_le_mul_right C.card (show T.card + 1 ≤ k from lt)
    rw [Nat.add_mul,one_mul] at cap
    have := bound b
    omega

/-- In particular, products of arbitrarily many diagrams of rank ≤ 8
have the 1/8 bound if each rank-eight factor has an exponent-two pair.
The factors can be given simply as detached sets covering the labels. -/
theorem component_bound {C : Finset W} (cv : Convex cs C) (hn : 1 < C.card)
    (k : ℕ) (parts : ∀ i : B, ∃ S : Finset B, i ∈ S ∧ Detached M S ∧ S.card ≤ k ∧
      (S.card = k → ∃ a ∈ S, ∃ b ∈ S, M a b = 2)) : AtLeast cs C k := by
  obtain ⟨x,hx,best⟩ := C.exists_min_image (cost cs C) (card_pos.mp (by omega))
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (C.erase x).card by
    have := card_erase_add_one hx; omega)
  obtain ⟨ne,mem⟩ := mem_erase.mp hy
  obtain ⟨i,hi⟩ := covers cs ne
  obtain ⟨S,si,sep,r,p⟩ := parts i
  exact detached_bound_at cs cv hx (sector_minority cs cv hx best) S sep
    ⟨i,si,y,mem_filter.mpr ⟨mem,hi⟩⟩ r p

end

end YiboGaoWeylConvexBalance.Cuts
