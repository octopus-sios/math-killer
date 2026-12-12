import Conjectures.Alspach.Reach

/-! Robust two-step expansion via rectangles. The test sets need only be
neighbourhoods of small seeds. In particular we do not need to take a union
bound over label exclusions, or over large sets of unreachable targets. -/

open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {Z C : Type*}

def nbr (R : Z → Z → C → Prop) (W : Finset Z) (x : Z) :=
  W.filter fun y => ∃ c, R x y c

def block (R : Z → Z → C → Prop) (W : Finset Z) (x : Z) (F : Finset C)
    (G : Finset Z) := G ∪ F.biUnion (fun c => W.filter fun y => R x y c)

variable {R : Z → Z → C → Prop} {W : Finset Z} {t a b f : ℕ}

lemma block_card (r : ∀ x c, #(W.filter fun y => R x y c) ≤ 4)
    {x : Z} {F : Finset C} {G : Finset Z} (cf : #F ≤ f) (cg : #G ≤ f) :
    #(block R W x F G) ≤ 5*f :=
  (card_union_le _ _).trans ((Nat.add_le_add cg
    ((card_biUnion_le_card_mul F _ 4 (fun c _ => r x c)).trans (Nat.mul_le_mul_right _ cf))).trans
      (by omega))

lemma unblocked {x y : Z} {F : Finset C} {G : Finset Z} (hy : y ∈ nbr R W x)
    (h : y ∉ block R W x F G) :
    ∃ c, avoid R G x y c ∧ c ∉ F := by
  obtain ⟨hw,c,hc⟩ := mem_filter.mp hy
  rw [block,mem_union,not_or] at h
  exact ⟨c,⟨hc,h.1⟩,fun hf => h.2 (mem_biUnion.mpr ⟨c,hf,mem_filter.mpr ⟨hw,hc⟩⟩)⟩

/-- At most N targets have large total load. -/
lemma load_bound {A B : Type*} (P : Finset A) (Q : Finset B) (D : A → Finset B)
    {m n h : ℕ} (hD : ∀ x ∈ P, #(D x) ≤ h) 
    (budget : m * (#P * h) ≤ n * f) :
    #(Q.filter fun y => f < m * #(P.filter fun x => y ∈ D x)) ≤ n := by
  let T := Q.filter fun y => f < m * #(P.filter fun x => y ∈ D x)
  by_contra! hT
  have hn : n < #T := hT
  have : #T * f < n * f := calc
    #T * f = ∑ _y ∈ T, f := by simp
    _ < ∑ y ∈ T, m * #(P.filter fun x => y ∈ D x) :=
      sum_lt_sum_of_nonempty (card_pos.mp (by omega)) fun y hy => (mem_filter.mp hy).2
    _ = m * ∑ x ∈ P, #(T.filter fun y => y ∈ D x) := by
      rw [← mul_sum]
      exact congrArg (m * ·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun x y => y ∈ D x) (s := P) (t := T)).symm
    _ ≤ m * (#P * h) := by
      apply Nat.mul_le_mul_left
      simpa using sum_le_sum (s := P) (g := fun _ => h)
        (f := fun x => #(T.filter fun y => y ∈ D x)) fun x hx =>
          (card_le_card (show (T.filter fun y => y ∈ D x) ⊆ D x from
            fun _ hy => (mem_filter.mp hy).2)).trans (hD x hx)
    _ ≤ n * f := budget
  exact this.not_ge (Nat.mul_le_mul_right _ hn.le)

def Bridges (R : Z → Z → C → Prop) (W : Finset Z) (t a b f : ℕ) :=
  ∀ A ⊆ W, 256*t*a ≤ #A →
  ∃ P ⊆ A, #P ≤ a ∧ ∀ B ⊆ W, 256*t*b ≤ #B →
    ∃ Q ⊆ B, #Q ≤ b ∧
      64*a*f < #(P.biUnion (nbr R W) ∩ Q.biUnion (nbr (flip R) W))

set_option maxHeartbeats 800000 in
theorem Bridges.fans (h : Bridges R W t a b f) (hb : 0 < b) (hf : 0 < f)
    (r : ∀ x c, #(W.filter fun y => R x y c) ≤ 4)
    (d : ∀ x, #(nbr R W x) ≤ 4*t) :
    Fans R W (256*t*a) (512*t*b) f := by
  intro A hA ca F G cf cg
  obtain ⟨P,hP,cP,hook⟩ := h A hA ca
  let M := P.biUnion (nbr R W)
  let J := P.biUnion fun x => block R W x (F x) (G x)
  have cm : #M ≤ a*(4*t) :=
    (card_biUnion_le_card_mul P _ _ (fun x _ => d x)).trans (Nat.mul_le_mul_right _ cP)
  have cj : #J ≤ a*(5*f) :=
    (card_biUnion_le_card_mul P _ _ (fun x hx =>
      block_card r (cf x (hP hx)) (cg x (hP hx)))).trans (Nat.mul_le_mul_right _ cP)
  have one : ∀ y ∈ M \ J, ∃ x ∈ A, ∃ c, avoid R (G x) x y c ∧ c ∉ F x := by
    intro y hy
    obtain ⟨hm,hj⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,e⟩ := mem_biUnion.mp hm
    exact ⟨x,hP hx,unblocked e (fun he => hj (mem_biUnion.mpr ⟨x,hx,he⟩))⟩
  let target (z : Z) := ∃ x ∈ A, ∃ s, Trail (avoid R (G x)) x z s ∧ Disjoint s (F x) ∧ #s ≤ 2
  let D (y : Z) := (nbr R W y).filter fun z => ¬target z
  have cd : ∀ y ∈ M \ J, #(D y) ≤ 5*(f+1) := by
    intro y hy
    obtain ⟨x,hx,c,e,hc⟩ := one y hy
    have sc : D y ⊆ block R W y (insert c (F x)) (G x) := by
      intro z hz
      by_contra hn
      obtain ⟨n,nt⟩ := mem_filter.mp hz
      obtain ⟨c',e',fresh⟩ := unblocked n hn
      simp only [mem_insert,not_or] at fresh
      apply nt
      exact ⟨x,hx,{c,c'},.cons e (.cons e' (.nil _) (by simp)) (by simp [Ne.symm fresh.1]),
        by simp [hc,fresh.2],by simp [Ne.symm fresh.1]⟩
    exact (card_le_card sc).trans (block_card r
      ((card_insert_le _ _).trans (Nat.add_le_add_right (cf x hx) _))
      ((cg x hx).trans (Nat.le_succ _)))
  let T := W.filter target
  refine ⟨T,filter_subset _ _,?_,fun z hz => (mem_filter.mp hz).2⟩
  by_contra! small
  let loads (z : Z) := (M \ J).filter fun y => z ∈ D y
  let heavy := W.filter fun z => 40*a*f < b * #(loads z)
  have ch : #heavy ≤ 256*t*b := by
    apply load_bound _ _ D cd
    have cm' := (card_le_card (show M \ J ⊆ M from sdiff_subset)).trans cm
    calc
      _ ≤ b * (a*(4*t) * (5*(f+1))) := by gcongr
      _ ≤ 256*t*b * (40*a*f) := by
        have := Nat.mul_le_mul_left (a*t*b) hf
        nlinarith
  have cB : 256*t*b ≤ #((W \ T) \ heavy) := by
    have c : #(W \ T) ≤ #((W \ T) \ heavy) + #heavy := card_le_card_sdiff_add_card
    have : #W ≤ #(W \ T) + #T := card_le_card_sdiff_add_card
    linarith
  obtain ⟨Q,hQ,cQ,bridge⟩ := hook _ (sdiff_subset.trans sdiff_subset) cB
  have csum : #(Q.biUnion loads) ≤ 40*a*f := by
    apply Nat.le_of_mul_le_mul_left _ hb
    calc
      b * #(Q.biUnion loads) ≤ b * ∑ z ∈ Q, #(loads z) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ z ∈ Q, b * #(loads z) := mul_sum ..
      _ ≤ ∑ _z ∈ Q, 40*a*f := sum_le_sum fun z hz => by
        obtain ⟨hzt,hzh⟩ := mem_sdiff.mp (hQ hz)
        exact le_of_not_gt fun h' => hzh (mem_filter.mpr ⟨(mem_sdiff.mp hzt).1,h'⟩)
      _ ≤ b * (40*a*f) := by simpa using Nat.mul_le_mul_right (40*a*f) cQ
  have sub : M ∩ Q.biUnion (nbr (flip R) W) ⊆ J ∪ Q.biUnion loads := by
    intro y hy
    obtain ⟨hym,hyq⟩ := mem_inter.mp hy
    obtain ⟨z,hz,hyz⟩ := mem_biUnion.mp hyq
    obtain ⟨hzw,hzt⟩ := mem_sdiff.mp (mem_sdiff.mp (hQ hz)).1
    rw [mem_union]
    refine or_iff_not_imp_left.mpr fun hj => mem_biUnion.mpr ⟨z,hz,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hym,hj⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨hzw,(mem_filter.mp hyz).2⟩,
      fun p => hzt (mem_filter.mpr ⟨hzw,p⟩)⟩⟩⟩
  have := bridge.trans_le ((card_le_card sub).trans (card_union_le _ _))
  nlinarith

end Alspach
