import Conjectures.YiboGaoWeylConvexBalance.Onion

/-! # The whole tail is a chain or a chain with central twins -/

namespace YiboGaoWeylConvexBalance.Peaks

open Ideals Path Strip Walls Finset
noncomputable section
open Classical


variable {X : Type} [LinearOrder X] [Fintype X] {L : X → ℕ} {E : Edges X}
  {d : Bool} {n k : ℕ} {x y : X}

namespace Laws
variable (h : Laws E L n d)
include h

lemma outer (kn : k < n) (bad : Miss L k x y)
    (inner : ∀ z, k < L z → x < z ∧ z < y)
    (con : ∀ z, x < z → z < y → L z ≠ k)
    (g : Gate E L (k+1)) (p : Profile (tailE E L (k+1)) d (n-(k+1))) :
    Peak E L n d k x y := by
  obtain ⟨xy,lx,ly,_⟩ := bad
  have two (z) (e : L z = k) : z = x ∨ z = y := by
    rcases lt_trichotomy z x with lt|rfl|gt
    · obtain ⟨a,_,ax,ha⟩ := h.right z x lt (by omega) (by omega)
      exact False.elim (ax.not_gt (inner a (by omega)).1)
    · exact .inl rfl
    rcases lt_trichotomy z y with lt|rfl|gt'
    · exact False.elim (con z gt lt e)
    · exact .inr rfl
    obtain ⟨a,ya,_,ha⟩ := h.right y z gt' (by omega) (by omega)
    exact False.elim (ya.not_gt (inner a (by omega)).2)
  let a : Tail L k := ⟨x,lx.ge⟩
  let b : Tail L k := ⟨y,ly.ge⟩
  let mid (z : Tail L (k+1)) : Tail L k := ⟨z.val,by have := z.property; omega⟩
  have all (z : Tail L k) : z = a ∨ z = b ∨ ∃ u, mid u = z := by
    rcases lt_or_eq_of_le z.property with lt|eq
    · exact .inr (.inr ⟨⟨z.val,lt⟩,rfl⟩)
    rcases two _ eq.symm with e|e
    · exact .inl (Subtype.ext e)
    · exact .inr (.inl (Subtype.ext e))
  have ab : tailE E L k a b = true :=
    h.dep x y xy (.inl (by omega)) (by omega) (by omega)
  have link (I : Ideal (tailE E L k)) (v : Bool)
      (f : if v then I.val b = true else I.val a = false) : I = constant _ v := by
    let J : Ideal (tailE E L (k+1)) :=
      ⟨I.val ∘ mid, fun i j e => I.property (mid i) (mid j) e⟩
    have e : J = constant _ v := by
      apply g J v
      intro z hz
      have ⟨xz,zy⟩ := inner z.val (by omega)
      change I.val (mid z) = v
      cases v
      · have dep : tailE E L k a (mid z) = true :=
          h.dep x z.val xz (.inl (by omega)) (by omega) (by omega)
        rw [← Bool.not_eq_true]
        intro yes
        have := I.property _ _ dep yes
        simp at f; simp [this] at f
      · exact I.property (mid z) b (h.dep z.val y zy (.inr (by omega))
          (by omega) (by omega)) f
    apply Subtype.ext; funext z
    change I.val z = v
    rcases all z with rfl|rfl|⟨u,rfl⟩
    · cases v
      · exact f
      · exact I.property _ _ ab f
    · cases v
      · rw [← Bool.not_eq_true]
        intro yes
        have := I.property _ _ ab yes
        simp at f; simp [this] at f
      · exact f
    · exact congrArg (fun K : Ideal (tailE E L (k+1)) => K.val u) e
  have gate : Gate E L k := by
    intro I v test
    apply link I v
    cases v
    · exact test a lx
    · exact test b ly
  refine ⟨two,inner,gate,?_⟩
  let frame : Frame (tailE E L k) (tailE E L (k+1)) :=
    { l := a, u := b, mid := mid, all := all
      inj := fun _ _ e => Subtype.ext (congrArg (fun z : Tail L k => z.val) e)
      ne := fun e => xy.ne (congrArg Subtype.val e)
      low := fun z e => (inner z.val z.property).1.ne' (congrArg Subtype.val e)
      high := fun z e => (inner z.val z.property).2.ne (congrArg Subtype.val e)
      rel := fun _ _ => rfl
      first := by
        intro z h1
        have lt := (h.edge z.val x h1).1
        rcases all z with rfl|rfl|⟨u,rfl⟩
        · exact lt_irrefl _ lt
        · exact xy.not_gt lt
        · exact (inner u.val u.property).1.not_gt lt
      last := by
        intro z h1
        have lt := (h.edge y z.val h1).1
        rcases all z with rfl|rfl|⟨u,rfl⟩
        · exact xy.not_gt lt
        · exact lt_irrefl _ lt
        · exact (inner u.val u.property).2.not_gt lt
      lower := fun I e => link I false e
      upper := fun I e => link I true e }
  rw [show n-k = n-(k+1)+1 by omega]
  exact wrap_profile frame p

lemma whole (kn : k ≤ n) (bad : Miss L k x y) : Peak E L n d k x y := by
  induction r : n-k using Nat.strong_induction_on generalizing k x y with
  | h r ih =>
    rcases kn.eq_or_lt with rfl|lt
    · exact h.at_tip bad
    let C := (univ : Finset X).filter (fun z => x < z ∧ L z = k)
    have hy : y ∈ C := mem_filter.mpr ⟨mem_univ _,bad.1,bad.2.2.1⟩
    let t := C.min' ⟨y,hy⟩
    have ⟨xt,ht⟩ := (mem_filter.mp (C.min'_mem ⟨y,hy⟩)).2
    have ty : t ≤ y := C.min'_le _ hy
    have tight (z) (xz : x < z) (zt : z < t) (e : L z = k) : False :=
      zt.not_ge (C.min'_le _ (mem_filter.mpr ⟨mem_univ _,xz,e⟩))
    have gap : Miss L k x t := ⟨xt,bad.2.1,ht,fun z a b => bad.2.2.2 z a (b.trans_le ty)⟩
    have sub : Peak E L n d k x t := by
      rcases h.fall k lt x t gap tight with ⟨endk,hd,c,xc,ct,hc,only⟩|⟨u,v,xu,vt,g⟩
      · refine h.outer lt gap ?_ tight ?_ ?_
        · intro z hz
          have := (h.lim z).2
          rw [only z (by omega)]; exact ⟨xc,ct⟩
        · rw [endk]; exact h.tip_gate
        · rw [endk,Nat.sub_self]; exact h.single_tip hd hc only
      · have prev := ih (n-(k+1)) (by omega) (k := k+1) (by omega) g rfl
        refine h.outer lt gap ?_ tight prev.gate prev.counts
        intro z hz
        rcases lt_or_eq_of_le (show k+1 ≤ L z from hz) with zlt|eq
        · have ⟨uz,zv⟩ := prev.inside z zlt
          exact ⟨xu.trans uz,zv.trans vt⟩
        rcases prev.here z eq.symm with rfl|rfl
        · exact ⟨xu,g.1.trans vt⟩
        · exact ⟨xu.trans g.1,vt⟩
    have e : y = t := (sub.here y bad.2.2.1).resolve_left bad.1.ne'
    rw [e]; exact sub

end Laws

end
end YiboGaoWeylConvexBalance.Peaks
