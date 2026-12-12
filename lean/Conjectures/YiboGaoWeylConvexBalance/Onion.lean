import Conjectures.YiboGaoWeylConvexBalance.Frame

/-! # Nested peak structure for a folded path

A break at k is a pair in column k with no k-1 between. The local
laws below say that this forces a smaller break toward the special end,
unless the unique B endpoint has been reached. The induction proves
that the *entire* tail belongs to the peak, not just a subinterval.
-/

namespace YiboGaoWeylConvexBalance.Peaks

open Ideals Path Strip Walls Finset
noncomputable section
open Classical


variable {X : Type} [LinearOrder X] {L : X → ℕ} {E : Edges X} {d : Bool} {n : ℕ}

def Miss (L : X → ℕ) (k : ℕ) (x y : X) :=
  x < y ∧ L x = k ∧ L y = k ∧ ∀ z, x < z → z < y → L z + 1 ≠ k

structure Laws (E : Edges X) (L : X → ℕ) (n : ℕ) (d : Bool) : Prop where
  lim : ∀ x, 0 < L x ∧ L x ≤ n
  edge : ∀ x y, E x y = true → x < y ∧ L x ≤ L y+1 ∧ L y ≤ L x+1
  dep : ∀ x y, x < y → (L x < n ∨ L y < n) →
    L x ≤ L y+1 → L y ≤ L x+1 → E x y = true
  right : ∀ x y, x < y → L x = L y → L x < n →
    ∃ z, x < z ∧ z < y ∧ L z = L x + 1
  tip : ∀ x y, Miss L n x y → d = true ∧
    (∀ z, L z = n → z = x ∨ z = y) ∧ E x y ≠ true
  fall : ∀ k, k < n → ∀ x y, Miss L k x y →
    (∀ z, x < z → z < y → L z ≠ k) →
    (k+1 = n ∧ d = false ∧ ∃ c, x < c ∧ c < y ∧ L c = n ∧ ∀ t, L t = n → t = c) ∨
    (∃ u v, x < u ∧ v < y ∧ Miss L (k+1) u v)

abbrev Tail (L : X → ℕ) (k : ℕ) := {x // k ≤ L x}

def tailE (E : Edges X) (L : X → ℕ) (k : ℕ) : Edges (Tail L k) :=
  fun x y => E x.val y.val

def Gate (E : Edges X) (L : X → ℕ) (k : ℕ) :=
  ∀ (I : Ideal (tailE E L k)) (v : Bool),
    (∀ x : Tail L k, L x.val = k → I.val x = v) → I = constant _ v

structure Peak (E : Edges X) (L : X → ℕ) (n : ℕ) (d : Bool) (k : ℕ) (x y : X) : Prop where
  here : ∀ z, L z = k → z = x ∨ z = y
  inside : ∀ z, k < L z → x < z ∧ z < y
  gate : Gate E L k
  counts : Profile (tailE E L k) d (n-k)

omit [LinearOrder X] in
lemma core_profile {Z : Type} {G : Edges Z} (e : Fin (if d then 2 else 1) ≃ Z)
    (none : ∀ x y, G x y ≠ true) : Profile G d 0 := by
  let R : Edges (Fin (if d then 2 else 1)) := fun _ _ => false
  have he : ∀ x y, R x y = G (e x) (e y) := fun x y =>
    ((Bool.not_eq_true _).mp (none _ _)).symm
  have same (I) : Closed G I ↔ Closed R (I ∘ e) := by
    constructor
    · intro _ _ _ h; contradiction
    · exact fun _ x y h => False.elim (none x y h)
  let f := isoIdeals e same
  have prof : Profile R d 0 := by
    have sc (i) : side R i true = (if d then 2 else 1) := by
      revert i
      cases d <;> simp only [side,Nat.card_eq_fintype_card,R] <;> decide +kernel
    constructor
    · cases d <;> simp only [total,Nat.card_eq_fintype_card,R,sizeJ] <;> decide +kernel
    · intro k
      have ⟨i⟩ : Nonempty (Fin (if d then 2 else 1)) := by cases d <;> exact ⟨⟨0,by decide⟩⟩
      have eq : (∃ x, side R x true = k) ↔ (if d then 2 else 1) = k :=
        ⟨by rintro ⟨x,rfl⟩; exact (sc x).symm,fun e => ⟨i,(sc i).trans e⟩⟩
      rw [eq]; cases d <;> simp [attained] <;> omega
  have sc (i) : side G (e i) true = side R i true :=
    Nat.card_congr (Equiv.subtypeEquiv f fun _ => Iff.rfl)
  refine ⟨(Nat.card_congr f).trans prof.1,fun k => ?_⟩
  rw [← prof.2]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective z
    exact ⟨i,(sc i).symm⟩
  · rintro ⟨i,rfl⟩; exact ⟨_,sc i⟩

namespace Laws

variable (h : Laws E L n d)
include h

lemma tip_gate : Gate E L n := by
  intro I v test
  apply Subtype.ext; funext z
  exact test z (le_antisymm (h.lim z.val).2 z.property)

lemma at_tip {x y : X} (bad : Miss L n x y) : Peak E L n d n x y := by
  obtain ⟨rfl,all,none⟩ := h.tip x y bad
  refine ⟨all,fun z hz => False.elim ((h.lim z).2.not_gt hz),h.tip_gate,?_⟩
  rw [Nat.sub_self]
  let a : Tail L n := ⟨x,bad.2.1.ge⟩
  let b : Tail L n := ⟨y,bad.2.2.1.ge⟩
  have ab : a ≠ b := fun eq => bad.1.ne (congrArg Subtype.val eq)
  have both (z : Tail L n) : z = a ∨ z = b :=
    (all z.val (le_antisymm (h.lim z.val).2 z.property)).imp Subtype.ext Subtype.ext
  let f (i : Fin 2) := if i.val = 0 then a else b
  have bij : Function.Bijective f := by
    constructor
    · intro i j eq; have ba := ab.symm; unfold f at eq; split_ifs at eq <;> first | contradiction | omega
    · intro z
      rcases both z with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  apply core_profile (d := true) (Equiv.ofBijective f bij)
  intro u v e
  have lt := (h.edge u.val v.val e).1
  rcases both u with rfl|rfl <;> rcases both v with rfl|rfl
  · exact lt_irrefl _ lt
  · exact none e
  · exact bad.1.not_gt lt
  · exact lt_irrefl _ lt

lemma single_tip (hd : d = false) {c : X} (hc : L c = n) (only : ∀ z, L z = n → z = c) :
    Profile (tailE E L n) d 0 := by
  subst d
  let a : Tail L n := ⟨c,hc.ge⟩
  have eq (z : Tail L n) : z = a :=
    Subtype.ext (only z.val (le_antisymm (h.lim z.val).2 z.property))
  apply core_profile (d := false) (Equiv.ofBijective (fun _ : Fin 1 => a)
    ⟨fun i j _ => (show (i : Fin 1) = j from @Subsingleton.elim (Fin 1) inferInstance i j),fun z => ⟨0,(eq z).symm⟩⟩)
  intro u v e
  have lt := (h.edge u.val v.val e).1
  rw [eq u,eq v] at lt; exact lt_irrefl _ lt

end Laws

end
end YiboGaoWeylConvexBalance.Peaks
