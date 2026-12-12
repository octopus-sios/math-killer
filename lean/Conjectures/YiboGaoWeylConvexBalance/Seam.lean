import Conjectures.YiboGaoWeylConvexBalance.Peel
import Conjectures.YiboGaoWeylConvexBalance.Fibre

/-! # The cut at the first missing alternation -/

namespace YiboGaoWeylConvexBalance.Peaks

open Ideals Path Strip Walls Finset
noncomputable section
open Classical


variable {X : Type} [LinearOrder X] [Fintype X] {L : X → ℕ} {E : Edges X}
  {d : Bool} {n q : ℕ} {x y : X}


abbrev Head (L : X → ℕ) (q : ℕ) := {x // L x < q+1}
def reg (L : X → ℕ) (q : ℕ) (u : Head L q) := L u.val
def preE (E : Edges X) (L : X → ℕ) (q : ℕ) : Edges (Head L q) := fun x y => E x.val y.val

def offset (L : X → ℕ) (q : ℕ) (x : X) :=
  state (reg L q) (fun u => u.val < x) q

def terminal (d : Bool) (n q f : ℕ) :=
  if d then Cap.fork (n-(q+1)) f else Cap.chain (n-(q+2)) f

structure Seam (E : Edges X) (L : X → ℕ) (n : ℕ) (d : Bool) (q : ℕ) (x y : X) : Prop where
  laws : Laws E L n d
  strip : Strip (preE E L q) (reg L q) q
  bad : Miss L (q+1) x y

namespace Seam
variable (s : Seam E L n d q x y)
include s

lemma kn : q+1 ≤ n := s.bad.2.1 ▸ (s.laws.lim x).2

lemma peak : Peak E L n d (q+1) x y := s.laws.whole s.kn s.bad

lemma tip_point {v : Tail L (q+1)} (hv : L v.val = q+1) :
    v.val = x ∨ v.val = y := s.peak.here _ hv

lemma apart (u : Head L q) (hu : reg L q u = q) : u.val < x ∨ y < u.val := by
  change L u.val = q at hu
  obtain ⟨xy,lx,ly,miss⟩ := s.bad
  rcases lt_trichotomy u.val x with lt|eq|gt
  · exact .inl lt
  · rw [eq] at hu; omega
  rcases lt_trichotomy u.val y with lt|eq|gt'
  · exact False.elim (miss _ gt lt (by omega))
  · rw [eq] at hu; omega
  · exact .inr gt'

lemma fit : (terminal d n q (offset L q x)).Fits (walls (reg L q)) q := by
  let A := col (reg L q) q
  have one (u v : Head L q) (hu : u ∈ A) (hv : v ∈ A) (lt : u < v) :
      u.val < x ∧ ¬v.val < x := by
    have lu : L u.val = q := (mem_col (L := reg L q)).mp hu
    have lv : L v.val = q := (mem_col (L := reg L q)).mp hv
    have := s.kn
    obtain ⟨z,uz,zv,hz⟩ := s.laws.right u.val v.val lt (by omega) (by omega)
    rw [lu] at hz
    obtain h|h := s.peak.here z hz
    · subst z; exact ⟨uz,zv.not_gt⟩
    · subst z
      exact ⟨(s.apart u lu).resolve_right uz.not_gt,(s.bad.1.trans zv).not_gt⟩
  have le : (A.filter (fun u => u.val < x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨au,ux⟩ := mem_filter.mp hu
    obtain ⟨av,vx⟩ := mem_filter.mp hv
    exact le_antisymm (le_of_not_gt fun h => (one v u av au h).2 ux)
      (le_of_not_gt fun h => (one u v au av h).2 vx)
  have ge : (A.filter (fun u => ¬u.val < x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨au,ux⟩ := mem_filter.mp hu
    obtain ⟨av,vx⟩ := mem_filter.mp hv
    exact le_antisymm (le_of_not_gt fun h => vx (one v u av au h).1)
      (le_of_not_gt fun h => ux (one u v au av h).1)
  have sum := card_filter_add_card_filter_not (s := A) (fun u => u.val < x)
  right
  simp only [terminal,offset,state,walls]
  unfold A at *
  cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false,Cap.free] <;> omega

lemma tsize : total (tailE E L (q+1)) = (terminal d n q (offset L q x)).ideals := by
  rw [s.peak.counts.1]
  have := s.kn
  have no : q+1 = n → d = true := by
    intro eq
    exact (s.laws.tip x y (eq ▸ s.bad)).1
  cases d <;> simp [sizeJ,terminal,Cap.ideals] at *; omega

lemma tcounts (k : ℕ) (hk : (terminal d n q (offset L q x)).HasCount k) :
    ∃ z, side (tailE E L (q+1)) z true = k := by
  apply (s.peak.counts.2 k).mpr
  have := s.kn
  have no : q+1 = n → d = true := by
    intro eq; exact (s.laws.tip x y (eq ▸ s.bad)).1
  cases d <;> simp [attained,terminal,Cap.HasCount] at * <;> omega

def frontI (I : Ideal E) : Ideal (preE E L q) :=
  ⟨fun u => I.val u.val,fun _ _ h => I.property _ _ h⟩

def backI (I : Ideal E) : Ideal (tailE E L (q+1)) :=
  ⟨fun v => I.val v.val,fun _ _ h => I.property _ _ h⟩

lemma index (I : Ideal (preE E L q)) (u : Head L q) (hu : reg L q u = q) :
    (I.val u = true ↔ base (reg L q) q + idx (col (reg L q) q) u <
      (s.strip.traceIdeal I).atTime q) ∧
    (u.val < x ↔ base (reg L q) q + idx (col (reg L q) q) u < offset L q x) := by
  constructor
  · simpa only [hu] using s.strip.threshold I u
  · simp only [offset,state,Nat.add_lt_add_iff_left]
    exact idx_begins (P := fun z : Head L q => z.val < x)
      (fun _ _ _ _ h e => lt_trans h e) ((mem_col (L := reg L q)).mpr hu)

lemma legal (I : Ideal E) :
    Allowed (terminal d n q (offset L q x))
      ((s.strip.traceIdeal (frontI I)).atTime q) (backI (L := L) (q := q) I) := by
  let A := col (reg L q) q
  let U := A.filter fun u => I.val u.val = true
  let V := A.filter fun u => u.val < x
  have ef : (terminal d n q (offset L q x)).free = offset L q x := by cases d <;> rfl
  rw [Allowed,ef,s.strip.time _ le_rfl]
  change (base (reg L q) q + U.card < base (reg L q) q + V.card → _) ∧
    (base (reg L q) q + V.card < base (reg L q) q + U.card → _)
  constructor
  · intro lt
    have sub : ¬V ⊆ U := fun e => lt.not_ge (Nat.add_le_add_left (card_le_card e) _)
    change ¬∀ ⦃u⦄, u ∈ V → u ∈ U at sub
    push Not at sub
    obtain ⟨u,hv,nu⟩ := sub
    obtain ⟨au,ux⟩ := mem_filter.mp hv
    have lu : L u.val = q := (mem_col (L := reg L q)).mp au
    apply s.peak.gate
    intro v lv
    have uv : u.val < v.val := by
      rcases s.tip_point (v := v) lv with e|e <;> rw [e]
      · exact ux
      · exact ux.trans s.bad.1
    rw [← Bool.not_eq_true]
    intro hit
    have := s.kn
    exact nu (mem_filter.mpr ⟨au,I.property _ _
      (s.laws.dep _ _ uv (.inl (by omega)) (by omega) (by omega)) hit⟩)
  · intro lt
    have sub : ¬U ⊆ V := fun e => lt.not_ge (Nat.add_le_add_left (card_le_card e) _)
    change ¬∀ ⦃u⦄, u ∈ U → u ∈ V at sub
    push Not at sub
    obtain ⟨u,hu,nv⟩ := sub
    obtain ⟨au,hit⟩ := mem_filter.mp hu
    have lu : L u.val = q := (mem_col (L := reg L q)).mp au
    have yu := (s.apart u lu).resolve_left (fun e => nv (mem_filter.mpr ⟨au,e⟩))
    apply s.peak.gate
    intro v lv
    have vu : v.val < u.val := by
      rcases s.tip_point (v := v) lv with e|e <;> rw [e]
      · exact s.bad.1.trans yu
      · exact yu
    have := s.kn
    exact I.property _ _ (s.laws.dep _ _ vu (.inr (by omega)) (by omega) (by omega)) hit
end Seam

end
end YiboGaoWeylConvexBalance.Peaks
