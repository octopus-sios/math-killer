import Conjectures.YiboGaoWeylConvexBalance.Width

/-! # Localization at a maximal run of occupied folded columns

Gaps in support separate factors of the ideal lattice. At the right
boundary of a run that misses the special end there can be no repeat.
-/

namespace YiboGaoWeylConvexBalance.Peaks

open Ideals Path Strip Walls Finset
noncomputable section
open Classical


variable {X : Type} [LinearOrder X] {L : X → ℕ} {E : Edges X}
  {d : Bool} {n b c : ℕ}

structure Window (L : X → ℕ) (n b c : ℕ) : Prop where
  lt : b < c
  le : c ≤ n
  first : ∀ x, L x ≠ b
  last : ∀ x, L x ≠ c+1
  hit : ∀ t, b < t → t ≤ c → ∃ x, L x = t

def withinCols (L : X → ℕ) (b c : ℕ) (x : X) := b < L x ∧ L x ≤ c
abbrev Band (L : X → ℕ) (b c : ℕ) := {x // withinCols L b c x}
def shift (L : X → ℕ) (b c : ℕ) (x : Band L b c) := L x.val - b

namespace Laws

lemma locate (h : Laws E L n d) (x : X) :
    ∃ b c, Window L n b c ∧ withinCols L b c x := by
  let A := (range (L x)).filter fun i => ∀ y, L y ≠ i
  have ne : A.Nonempty := ⟨0,mem_filter.mpr
    ⟨mem_range.mpr (h.lim x).1,fun y => (h.lim y).1.ne'⟩⟩
  let b := A.max' ne
  obtain ⟨bl,first⟩ := mem_filter.mp (A.max'_mem ne)
  have bx : b < L x := mem_range.mp bl
  have ex : ∃ t, L x < t ∧ ∀ y, L y ≠ t :=
    ⟨n+1,Nat.lt_succ_of_le (h.lim x).2,fun y => (Nat.lt_succ_of_le (h.lim y).2).ne⟩
  let c := Nat.find ex - 1
  obtain ⟨xc,last⟩ := Nat.find_spec ex
  have succ : c+1 = Nat.find ex := Nat.sub_add_cancel (by omega)
  have lim : Nat.find ex ≤ n+1 := Nat.find_min' ex
    ⟨Nat.lt_succ_of_le (h.lim x).2,fun y => (Nat.lt_succ_of_le (h.lim y).2).ne⟩
  refine ⟨b,c,⟨by omega,by omega,first,by rw [succ]; exact last,?_⟩,bx,by omega⟩
  intro t bt tc
  by_contra no
  have miss : ∀ y, L y ≠ t := fun y e => no ⟨y,e⟩
  rcases lt_trichotomy t (L x) with lt|eq|gt
  · exact bt.not_ge (A.le_max' t (mem_filter.mpr ⟨mem_range.mpr lt,miss⟩))
  · exact miss x eq.symm
  · exact Nat.find_min ex (show t < Nat.find ex by omega) ⟨gt,miss⟩

end Laws

namespace Window
variable (w : Window L n b c)
include w

omit [LinearOrder X] in
lemma full : Full (shift L b c) (c-b) := by
  intro t pos le
  have := w.lt
  obtain ⟨x,hx⟩ := w.hit (t+b) (by omega) (by omega)
  exact ⟨⟨x,(show b < L x ∧ L x ≤ c by omega)⟩,show L x - b = t by omega⟩

local notation "F" => shift L b c

lemma raiseMiss {k : ℕ} {x y : Band L b c} (bad : Miss F k x y) :
    Miss L (k+b) x.val y.val := by
  obtain ⟨xy,lx,ly,prev⟩ := bad
  have ⟨bx,xc⟩ := x.property
  have ⟨_by,yc⟩ := y.property
  change L x.val - b = k at lx
  change L y.val - b = k at ly
  refine ⟨xy,by omega,by omega,?_⟩
  intro z xz zy eq
  have := w.first z
  exact prev ⟨z,(show b < L z ∧ L z ≤ c by omega)⟩ xz zy (show L z - b + 1 = k by omega)

def bandE (E : Edges X) (L : X → ℕ) (b c : ℕ) : Edges (Band L b c) :=
  fun x y => E x.val y.val

theorem laws (h : Laws E L n d) :
    Laws (bandE E L b c) F (c-b) (if c = n then d else false) := by
  have bc := w.lt
  have cn := w.le
  have lim (x : Band L b c) : b < L x.val ∧ L x.val ≤ c := x.property
  have atCol (i : ℕ) (pos : 0 < i) (le : i ≤ c-b) (z : X)
      (hz : L z = i+b) : withinCols L b c z := ⟨by omega,by omega⟩
  constructor
  · intro x
    have := lim x
    unfold shift
    omega
  · intro x y e
    obtain ⟨lt,a,g⟩ := h.edge _ _ e
    unfold shift
    exact ⟨lt,by omega,by omega⟩
  · intro x y lt reg xy yx
    have := lim x
    have := lim y
    unfold shift at reg xy yx
    exact h.dep _ _ lt (by omega) (by omega) (by omega)
  · intro x y lt eq inn
    have := lim x
    have := lim y
    unfold shift at eq inn
    obtain ⟨z,xz,zy,hz⟩ := h.right x.val y.val lt (by omega) (by omega)
    exact ⟨⟨z,(show b < L z ∧ L z ≤ c by omega)⟩,xz,zy,show L z-b = L x.val-b+1 by omega⟩
  · intro x y bad
    have miss := w.raiseMiss bad
    rw [Nat.sub_add_cancel bc.le] at miss
    by_cases e : c = n
    · subst n
      obtain ⟨hd,all,none⟩ := h.tip _ _ miss
      refine ⟨by simp [hd],?_,none⟩
      intro z hz
      have := lim z
      unfold shift at hz
      exact (all z.val (by omega)).imp Subtype.ext Subtype.ext
    obtain ⟨xy,lx,ly,_⟩ := miss
    obtain ⟨z,_,_,hz⟩ := h.right _ _ xy (lx.trans ly.symm) (by omega)
    exact False.elim (w.last z (by omega))
  · intro k kn x y bad con
    have miss := w.raiseMiss bad
    have lx := miss.2.1
    have := lim x
    have pos : 0 < k := by omega
    have mid : ∀ z, x.val < z → z < y.val → L z ≠ k+b := by
      intro z xz zy hz
      exact con ⟨z,atCol _ pos kn.le z hz⟩ xz zy (show L z-b = k by omega)
    rcases h.fall _ (by omega : k+b < n) _ _ miss mid with
      ⟨eq,hd,z,xz,zy,hz,only⟩|⟨u,v,xu,vy,uv,lu,lv,prev⟩
    · refine .inl ⟨by omega,by simp [hd],⟨z,(show b < L z ∧ L z ≤ c by omega)⟩,
        xz,zy,show L z-b = c-b by omega,?_⟩
      intro t ht
      have := lim t
      unfold shift at ht
      exact Subtype.ext (only _ (by omega))
    · refine .inr ⟨⟨u,atCol (k+1) (by omega) kn _ (by omega)⟩,
        ⟨v,atCol (k+1) (by omega) kn _ (by omega)⟩,xu,vy,uv,
        show L u-b = k+1 by omega,show L v-b = k+1 by omega,?_⟩
      intro z uz zv eq
      have := lim z
      unfold shift at eq
      exact prev z.val uz zv (by omega)

lemma apart (h : Laws E L n d) :
    ∀ x y, E x y = true → (withinCols L b c x ↔ withinCols L b c y) := by
  intro x y e
  have := w.first x
  have := w.first y
  have := w.last x
  have := w.last y
  obtain ⟨_,u,v⟩ := h.edge _ _ e
  unfold withinCols
  omega

end Window

end
end YiboGaoWeylConvexBalance.Peaks
