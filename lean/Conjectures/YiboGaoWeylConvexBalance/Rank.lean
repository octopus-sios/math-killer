import Conjectures.YiboGaoWeylConvexBalance.HeapInterval

/-! # A minimizing chamber in a geodesically convex set

Counting first steps with multiplicity gives (N-1)/r even without
diagram information. At equality all directions occur and there is no
overlap. A single exponent-two pair rules this out. -/

namespace YiboGaoWeylConvexBalance.Cuts

open CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

noncomputable section
open Classical Finset

/-- Left Cayley graph distance: k edges multiply on the left by a word
of length k, and conversely every word gives a walk. -/
def dist (x y : W) := ℓ (y*x⁻¹)

def Convex (C : Finset W) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z, dist cs x z + dist cs z y = dist cs x y → z ∈ C

/-- At least 1/k in the reflection definition of Gaetz–Gao. -/
def AtLeast (C : Finset W) (k : ℕ) : Prop :=
  ∃ t, cs.IsReflection t ∧ C.card ≤ k * minority cs (· ∈ C) t

def away (x : W) (i : B) (y : W) := cs.IsRightDescent (y*x⁻¹) i

def sector (C : Finset W) (x : W) (i : B) : Finset W := C.filter (away cs x i)

def cost (C : Finset W) (x : W) := ∑ y ∈ C, dist cs x y

lemma shift (x y : W) (i : B) : dist cs (cs.simple i * x) y = ℓ (y*x⁻¹*cs.simple i) := by
  simp [dist,mul_assoc]

lemma adjacent (x : W) (i : B) : dist cs x (cs.simple i * x) = 1 := by simp [dist]

lemma sector_neighbour {C : Finset W} (cv : Convex cs C) {x : W} (hx : x ∈ C) (i : B)
    (h : (sector cs C x i).Nonempty) : cs.simple i * x ∈ C := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨hy,hdes⟩ := Finset.mem_filter.mp hy
  apply cv x hx y hy
  rw [adjacent,shift,Nat.add_comm]
  exact cs.isRightDescent_iff.mp hdes

lemma cost_eq (C : Finset W) (x : W) (i : B) :
    cost cs C (cs.simple i * x) + 2 * (sector cs C x i).card = cost cs C x + C.card := by
  have h (y : W) :
      dist cs (cs.simple i*x) y + 2 * (if away cs x i y then 1 else 0) = dist cs x y + 1 := by
    rw [shift,dist,away,IsRightDescent]
    rcases cs.length_mul_simple (y*x⁻¹) i with h|h <;> split <;> omega
  have eq := Finset.sum_congr (s₁ := C) rfl (fun y _ => h y)
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
    Finset.sum_const,smul_eq_mul,mul_one,cost,sector] using eq

lemma sector_minority {C : Finset W} (cv : Convex cs C) {x : W} (hx : x ∈ C)
    (best : ∀ y ∈ C, cost cs C x ≤ cost cs C y) (i : B) :
    2 * (sector cs C x i).card ≤ C.card := by
  by_cases h : (sector cs C x i).Nonempty
  · have := best _ (sector_neighbour cs cv hx i h)
    have := cost_eq cs C x i
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp

lemma sector_wall (C : Finset W) (x : W) (i : B) :
    ∃ t, cs.IsReflection t ∧
      minority cs (· ∈ C) t = min (sector cs C x i).card (C.card - (sector cs C x i).card) := by
  let t := x⁻¹ * cs.simple i * x
  have ht : cs.IsReflection t := by exact ⟨x⁻¹,i,by simp [t]⟩
  have tr (y : W) :
      away cs x i y ↔ ¬ (cs.IsRightInversion y t ↔ cs.IsRightInversion x t) := by
    simpa [t,← mul_assoc,away] using translate_iff cs y x t
  have count (b : Bool) :
      cutCount cs (· ∈ C) t b =
        (C.filter (fun y => decide (cs.IsRightInversion y t) = b)).card := by
    let D := C.filter fun y => decide (cs.IsRightInversion y t) = b
    let e : {v : {y // y ∈ C} // decide (cs.IsRightInversion v.val t) = b} ≃ ↥D :=
      { toFun := fun v => ⟨v.val.val, Finset.mem_filter.mpr ⟨v.val.property,v.property⟩⟩
        invFun := fun v => ⟨⟨v.val,(Finset.mem_filter.mp v.property).1⟩,
          (Finset.mem_filter.mp v.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card,Fintype.card_coe])
  refine ⟨t,ht,?_⟩
  have comp : (C.filter (fun y => ¬away cs x i y)).card = C.card - (sector cs C x i).card := by
    unfold sector
    have := Finset.card_filter_add_card_filter_not (s := C) (away cs x i)
    omega
  rw [minority,count,count,← comp,sector]
  by_cases h : cs.IsRightInversion x t
  · rw [min_comm]
    simp [tr,h]
  · simp [tr,h]

lemma covers {x y : W} (ne : y ≠ x) : ∃ i, away cs x i y := by
  apply cs.exists_rightDescent_of_ne_one
  intro eq
  exact ne (by simpa using congrArg (· * x) eq)

lemma overlap {C : Finset W} (cv : Convex cs C) {x : W} (hx : x ∈ C)
    {i j : B} (hij : M i j = 2)
    (hi : (sector cs C x i).Nonempty) (hj : (sector cs C x j).Nonempty) :
    ∃ y ∈ C, y ≠ x ∧ away cs x i y ∧ away cs x j y := by
  have hix := sector_neighbour cs cv hx i hi
  have hjx := sector_neighbour cs cv hx j hj
  by_cases h : cs.simple i = cs.simple j
  · refine ⟨cs.simple i * x,hix,?_,?_,?_⟩
    · intro he
      have := adjacent cs x i
      rw [he] at this
      simp [dist] at this
    · simp [away, IsRightDescent]
    · simp [away, IsRightDescent,h]
  have two : ℓ (cs.simple i * cs.simple j) = 2 := by
    rcases cs.length_mul_simple (cs.simple i) j with e|e
    · simpa using e
    · rw [cs.length_simple] at e
      have eq := cs.length_eq_zero_iff.mp (show ℓ (cs.simple i * cs.simple j) = 0 by omega)
      exact False.elim (h (by simpa using congrArg (· * cs.simple j) eq))
  have comm := commute_simple cs hij
  have two' : ℓ (cs.simple j * cs.simple i) = 2 := comm ▸ two
  refine ⟨cs.simple i * cs.simple j * x,cv _ hix _ hjx _ ?_,?_,?_,?_⟩
  · have eq : dist cs (cs.simple i * x) (cs.simple i * cs.simple j * x) = 1 := by
      rw [shift, mul_inv_cancel_right, comm, cs.simple_mul_simple_cancel_right, cs.length_simple]
    rw [eq,shift,mul_inv_cancel_right,two',mul_assoc,shift, mul_inv_cancel,one_mul,cs.length_simple]
  · intro eq
    have := congrArg (fun z => ℓ (z*x⁻¹)) eq
    simp [two] at this
  · simp [away, IsRightDescent,comm,two']
  · simp [away, IsRightDescent,two]

/-- The counting argument at a fixed chamber. S need only cover the
directions used (e.g. all active directions); it need not be the whole
diagram. The proof works in arbitrary, even infinite, Coxeter systems. -/
theorem rank_bound_at {C : Finset W} (cv : Convex cs C) (hn : 1 < C.card)
    {x : W} (hx : x ∈ C) (small : ∀ i, 2 * (sector cs C x i).card ≤ C.card)
    (S : Finset B) (cover : ∀ y ∈ C, y ≠ x → ∃ i ∈ S, away cs x i y)
    {k : ℕ} (rank : S.card ≤ k)
    (pair : S.card = k → ∃ i ∈ S, ∃ j ∈ S, M i j = 2) :
    AtLeast cs C k := by
  by_contra bad
  let f (i : B) := (sector cs C x i).card
  let d (y : W) := (S.filter fun i => away cs x i y).card
  have bound (i : B) : k * f i ≤ C.card - 1 := by
    obtain ⟨t,ht,eq⟩ := sector_wall cs C x i
    have le := small i
    rw [min_eq_left (by omega)] at eq
    have lt : k * f i < C.card :=
      lt_of_not_ge (fun h => bad ⟨t,ht,by rwa [eq]⟩)
    omega
  have incid : ∑ i ∈ S, f i = ∑ y ∈ C, d y := by
    simp only [f,d,sector,Finset.card_filter]
    rw [Finset.sum_comm]
  have pos (y) (hy : y ∈ C.erase x) : 1 ≤ d y := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hy
    obtain ⟨i,hi,ha⟩ := cover y mem ne
    exact Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,ha⟩⟩
  have low : C.card - 1 ≤ ∑ y ∈ C, d y := by
    rw [← sum_erase_add _ d hx,← Finset.card_erase_add_one hx,Nat.add_sub_cancel]
    exact (by rw [Finset.card_eq_sum_ones]; exact sum_le_sum pos :
      (C.erase x).card ≤ ∑ y ∈ C.erase x, d y).trans (Nat.le_add_right ..)
  have kp : 0 < k := by
    by_contra! h
    have e : S = ∅ := card_eq_zero.mp (by omega)
    rw [← incid,e,Finset.sum_empty] at low
    omega
  have upper : ∑ i ∈ S, k * f i ≤ S.card * (C.card - 1) := by
    simpa using sum_le_sum (s := S) (fun i _ => bound i)
  have eqs : ∑ i ∈ S, k * f i = k * (C.card - 1) := by
    apply le_antisymm (upper.trans (Nat.mul_le_mul_right _ rank))
    rw [← Finset.mul_sum,incid]
    exact Nat.mul_le_mul_left k low
  have rk : S.card = k := by
    by_contra ne
    have lt := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne rank ne)
      (show 0 < C.card - 1 by omega)
    omega
  have nonempty (i : B) (hi : i ∈ S) : (sector cs C x i).Nonempty := by
    by_contra e
    have zero : f i = 0 := by simp [f,not_nonempty_iff_eq_empty.mp e]
    have lt : ∑ j ∈ S, k * f j < ∑ _j ∈ S, (C.card - 1) :=
      sum_lt_sum (fun j _ => bound j) ⟨i,hi,by rw [zero]; simp; omega⟩
    simp [eqs,rk] at lt
  obtain ⟨i,hi,j,hj,hij⟩ := pair rk
  obtain ⟨y,hy,ne,yi,yj⟩ := overlap cs cv hx hij (nonempty i hi) (nonempty j hj)
  have ine : i ≠ j := by intro e; subst j; simp at hij
  have dy : 1 < d y := by
    have sub : ({i,j} : Finset B) ⊆ S.filter (fun b => away cs x b y) := by
      exact insert_subset (mem_filter.mpr ⟨hi,yi⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hj,yj⟩))
    change 2 ≤ d y
    simpa [ine,d] using Finset.card_le_card sub
  have strict : (C.erase x).card < ∑ z ∈ C.erase x, d z := by
    rw [Finset.card_eq_sum_ones]
    exact sum_lt_sum pos ⟨y,mem_erase.mpr ⟨ne,hy⟩,dy⟩
  rw [← Finset.mul_sum,incid,← sum_erase_add _ d hx] at eqs
  have := Nat.eq_of_mul_eq_mul_left kp eqs
  have := Finset.card_erase_add_one hx
  omega

theorem rank_bound [Fintype B] {C : Finset W} (cv : Convex cs C) (hn : 1 < C.card)
    {k : ℕ} (rank : Fintype.card B ≤ k)
    (pair : Fintype.card B = k → ∃ i j, M i j = 2) :
    AtLeast cs C k := by
  obtain ⟨x,hx,best⟩ := C.exists_min_image (cost cs C) (Finset.card_pos.mp (by omega))
  apply rank_bound_at cs cv hn hx (sector_minority cs cv hx best) Finset.univ
  · intro y _ ne
    simpa using covers cs ne
  · exact rank
  · simpa using pair

theorem rankThree [Fintype B] {C : Finset W} (cv : Convex cs C) (hn : 1 < C.card)
    (r : Fintype.card B = 3) (nontriangle : ∃ i j, M i j = 2) :
    AtLeast cs C 3 := rank_bound cs cv hn r.le fun _ => nontriangle

theorem rankEight [Fintype B] {C : Finset W} (cv : Convex cs C) (hn : 1 < C.card)
    (r : Fintype.card B ≤ 8) (pair : Fintype.card B = 8 → ∃ i j, M i j = 2) :
    AtLeast cs C 8 := rank_bound cs cv hn r pair

theorem H₃ (sys : CoxeterSystem CoxeterMatrix.H₃ W)
    {C : Finset W} (cv : Convex sys C) (hn : 1 < C.card) :
    AtLeast sys C 3 := rankThree sys cv hn (Fintype.card_fin 3) ⟨0,2,rfl⟩

theorem E₈ (sys : CoxeterSystem CoxeterMatrix.E₈ W)
    {C : Finset W} (cv : Convex sys C) (hn : 1 < C.card) :
    AtLeast sys C 8 := rankEight sys cv hn (by simp) fun _ => ⟨0,1,rfl⟩

end

end YiboGaoWeylConvexBalance.Cuts
