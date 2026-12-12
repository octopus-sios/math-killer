import Conjectures.YiboGaoWeylConvexBalance.Components

/-! # Terminal blocks: peeling the two exterior elements -/

namespace YiboGaoWeylConvexBalance.Peaks

open Ideals Path Strip Walls Finset
noncomputable section
open Classical


variable {X Y : Type} {E : Edges X} {G : Edges Y}

def constant (E : Edges X) (v : Bool) : Ideal E := ⟨fun _ => v,fun _ _ _ e => e⟩

structure Frame (E : Edges X) (G : Edges Y) where
  l : X
  u : X
  mid : Y → X
  inj : Function.Injective mid
  ne : l ≠ u
  low : ∀ y, mid y ≠ l
  high : ∀ y, mid y ≠ u
  all : ∀ x, x = l ∨ x = u ∨ ∃ y, mid y = x
  rel : ∀ i j, E (mid i) (mid j) = G i j
  first : ∀ x, E x l ≠ true
  last : ∀ x, E u x ≠ true
  lower : ∀ I : Ideal E, I.val l = false → I = constant E false
  upper : ∀ I : Ideal E, I.val u = true → I = constant E true

namespace Frame

variable (f : Frame E G)

def fill (J : Ideal G) : Ideal E :=
  ⟨fun x => decide (x = f.l ∨ ∃ y, f.mid y = x ∧ J.val y = true),by
    intro x z h
    simp only [decide_eq_true_eq]
    rintro (rfl|⟨j,rfl,hj⟩)
    · exact False.elim (f.first _ h)
    rcases f.all x with rfl|rfl|⟨i,rfl⟩
    · exact .inl rfl
    · exact False.elim (f.last _ h)
    · exact .inr ⟨i,rfl,J.property _ _ ((f.rel i j) ▸ h) hj⟩⟩

@[simp] lemma at_low (J : Ideal G) : (f.fill J).val f.l = true := by simp [fill]

@[simp] lemma at_high (J : Ideal G) : (f.fill J).val f.u = false := by
  simp [fill,f.ne.symm,f.high]

@[simp] lemma at_mid (J : Ideal G) (y : Y) : (f.fill J).val (f.mid y) = J.val y := by
  simp [fill,f.low,f.inj.eq_iff]

def build : Option (Option (Ideal G)) → Ideal E
  | none => constant E false
  | some none => constant E true
  | some (some J) => f.fill J

def equiv : Option (Option (Ideal G)) ≃ Ideal E := by
  apply Equiv.ofBijective f.build
  constructor
  · rintro (_|(_|I)) (_|(_|J)) eq <;> try rfl
    all_goals
      have l := congrArg (fun I : Ideal E => I.val f.l) eq
      have u := congrArg (fun I : Ideal E => I.val f.u) eq
      simp only [build,constant,at_low,at_high] at l u
      try contradiction
    congr 2
    apply Subtype.ext; funext y
    simpa only [build,at_mid] using congrArg (fun K : Ideal E => K.val (f.mid y)) eq
  · intro I
    cases l : I.val f.l with
    | false => exact ⟨none,(f.lower I l).symm⟩
    | true =>
      cases u : I.val f.u with
      | true => exact ⟨some none,(f.upper I u).symm⟩
      | false =>
        let J : Ideal G := ⟨I.val ∘ f.mid,fun x y h => I.property _ _ ((f.rel x y).trans h)⟩
        refine ⟨some (some J),Subtype.ext (funext fun x => ?_)⟩
        change (f.fill J).val x = _
        rcases f.all x with rfl|rfl|⟨y,rfl⟩
        · exact (f.at_low J).trans l.symm
        · exact (f.at_high J).trans u.symm
        · exact f.at_mid J y

variable [Fintype X] [Fintype Y]

omit [Fintype X] in
include f in
lemma total_eq : total E = total G + 2 := by
  simp only [total,← Nat.card_congr f.equiv,Nat.card_eq_fintype_card,Fintype.card_option]

include f in
lemma sides (x : X) :
    side E x true = 1 + ∑ J : Ideal G, if (f.fill J).val x then 1 else 0 := by
  have eq := Fintype.sum_equiv f.equiv
    (fun p => if (f.build p).val x then 1 else (0 : ℕ))
    (fun I => if I.val x then 1 else (0 : ℕ)) (fun _ => rfl)
  rw [Fintype.sum_option,Fintype.sum_option] at eq
  simp only [build,constant,Bool.false_eq_true,ite_false,ite_true,zero_add] at eq
  refine Eq.trans ?_ eq.symm
  simp [side,Side,Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma low_side : side E f.l true = total G + 1 := by
  rw [f.sides]
  simp [total,Nat.card_eq_fintype_card,add_comm]

lemma high_side : side E f.u true = 1 := by rw [f.sides]; simp

lemma mid_side (y : Y) : side E (f.mid y) true = side G y true + 1 := by
  rw [f.sides]
  simp [side,Side,Nat.card_eq_fintype_card,Fintype.card_subtype,add_comm]

end Frame

/-- m singleton layers on each side of a singleton (B) or pair (D). -/
def sizeJ (d : Bool) (m : ℕ) := if d then 2*m+4 else 2*m+2

def attained (d : Bool) (m k : ℕ) : Prop :=
  if d then (1 ≤ k ∧ k ≤ m) ∨ k = m+2 ∨ (m+4 ≤ k ∧ k ≤ 2*m+3)
  else 1 ≤ k ∧ k ≤ 2*m+1

def Profile (E : Edges X) (d : Bool) (m : ℕ) :=
  total E = sizeJ d m ∧ ∀ k, (∃ x, side E x true = k) ↔ attained d m k

lemma wrap_profile [Fintype X] [Fintype Y] (f : Frame E G) {d m} (h : Profile G d m) :
    Profile E d (m+1) := by
  constructor
  · rw [f.total_eq,h.1]; cases d <;> simp [sizeJ] <;> omega
  intro k
  have eq : attained d (m+1) k ↔
      k = 1 ∨ k = total G + 1 ∨ (0 < k ∧ attained d m (k-1)) := by
    rw [h.1]; cases d <;> simp only [attained,sizeJ] <;> split_ifs <;> omega
  rw [eq]
  constructor
  · rintro ⟨x,rfl⟩
    rcases f.all x with rfl|rfl|⟨y,rfl⟩
    · rw [f.low_side]; simp
    · rw [f.high_side]; simp
    · rw [f.mid_side]
      exact .inr (.inr ⟨by omega,(h.2 _).mp ⟨y,by omega⟩⟩)
  · rintro (rfl|rfl|⟨pos,p⟩)
    · exact ⟨_,f.high_side⟩
    · exact ⟨_,f.low_side⟩
    · obtain ⟨y,hy⟩ := (h.2 _).mpr p
      exact ⟨f.mid y,by rw [f.mid_side,hy]; omega⟩

end
end YiboGaoWeylConvexBalance.Peaks
