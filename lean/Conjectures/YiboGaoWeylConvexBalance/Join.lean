import Conjectures.YiboGaoWeylConvexBalance.Seam

/-! # Exact realization of the weighted binary path model -/

namespace YiboGaoWeylConvexBalance.Peaks

open Ideals Path Strip Walls Finset
noncomputable section
open Classical


variable {X : Type} [LinearOrder X] [Fintype X] {L : X → ℕ} {E : Edges X}
  {d : Bool} {n q : ℕ} {x y : X}


namespace Seam

variable (s : Seam E L n d q x y)
include s

lemma paste (I : Ideal (preE E L q)) (J : Ideal (tailE E L (q+1)))
    (h : Allowed (terminal d n q (offset L q x)) ((s.strip.traceIdeal I).atTime q) J) :
    ∃ K : Ideal E, frontI K = I ∧ backI K = J := by
  let F (z : X) := if hz : L z < q+1 then I.val ⟨z,hz⟩ else J.val ⟨z,le_of_not_gt hz⟩
  have a (u : Head L q) : F u.val = I.val u := dite_eq_left u.property
  have b (v : Tail L (q+1)) : F v.val = J.val v := dite_eq_right (not_lt.mpr v.property)
  have both (z : X) : (∃ u : Head L q, u.val = z) ∨ ∃ v : Tail L (q+1), v.val = z := by
    rcases lt_or_ge (L z) (q+1) with lt|le
    · exact .inl ⟨⟨z,lt⟩,rfl⟩
    · exact .inr ⟨⟨z,le⟩,rfl⟩
  have ef : (terminal d n q (offset L q x)).free = offset L q x := by cases d <;> rfl
  rw [Allowed,ef] at h
  have closed : Closed E F := by
    intro w z e
    obtain (⟨u,rfl⟩|⟨v,rfl⟩) := both w <;> obtain (⟨u',rfl⟩|⟨v',rfl⟩) := both z
    · rw [a,a]; exact I.property u u' e
    · rw [b,a]
      intro hit
      by_contra miss
      obtain ⟨lt,_,le⟩ := s.laws.edge _ _ e
      have := u.property
      have := v'.property
      have lu : L u.val = q := by omega
      have lv : L v'.val = q+1 := by omega
      have ux : u.val < x := by
        rcases s.tip_point (v := v') lv with eq|eq <;> rw [eq] at lt
        · exact lt
        · exact (s.apart u lu).resolve_right lt.not_gt
      have p := s.index I u lu
      have p1 := p.1.not.mp miss
      have p2 := p.2.mp ux
      rw [h.1 (by omega)] at hit
      contradiction
    · rw [a,b]
      intro hit
      obtain ⟨lt,le,_⟩ := s.laws.edge _ _ e
      have := u'.property
      have := v.property
      have lu : L u'.val = q := by omega
      have lv : L v.val = q+1 := by omega
      have ux : ¬u'.val < x := by
        rcases s.tip_point (v := v) lv with eq|eq <;> rw [eq] at lt
        · exact lt.not_gt
        · exact (s.bad.1.trans lt).not_gt
      have p := s.index I u' lu
      have p1 := p.1.mp hit
      have p2 := p.2.not.mp ux
      rw [h.2 (by omega)]
      rfl
    · rw [b,b]; exact J.property v v' e
  exact ⟨⟨F,closed⟩,Subtype.ext (funext a),Subtype.ext (funext b)⟩

def fibre : Fibre E (tailE E L (q+1)) (walls (reg L q)) q (terminal d n q (offset L q x)) where
  code I := (s.strip.idealWalk (frontI I),backI I)
  inj := by
    intro I J eq
    have hu : frontI (L := L) (q := q) I = frontI J :=
      s.strip.idealWalk.injective (congrArg Prod.fst eq)
    have hv : backI (L := L) (q := q) I = backI J := congrArg Prod.snd eq
    apply Subtype.ext; funext z
    rcases lt_or_ge (L z) (q+1) with lt|le
    · exact congrArg (fun K : Ideal (preE E L q) => K.val ⟨z,lt⟩) hu
    · exact congrArg (fun K : Ideal (tailE E L (q+1)) => K.val ⟨z,le⟩) hv
  image := by
    intro p J
    constructor
    · rintro ⟨I,eq⟩
      cases eq
      exact s.legal I
    · intro legal
      obtain ⟨I,rfl⟩ := s.strip.idealWalk.surjective p
      obtain ⟨K,u,v⟩ := s.paste I J legal
      exact ⟨K,Prod.ext (congrArg s.strip.idealWalk u) v⟩
  valid := s.strip.valid
  size := s.tsize
  counts := s.tcounts
  block z := ⟨z.val,fun _ => rfl⟩
  cuts := by
    intro t ht k lo hi
    simp only [walls] at lo hi
    obtain ⟨u,hu,idxEq⟩ := mem_image.mp (show k-base (reg L q) t ∈
      (col (reg L q) t).image (idx (col (reg L q) t)) by
        rw [image_idx,mem_range]; omega)
    refine ⟨u.val,fun I => ?_⟩
    change (s.strip.traceIdeal (frontI I)).atTime t ≤ k ↔
      (frontI (L := L) (q := q) I).val u = false
    rw [← Bool.not_eq_true,s.strip.threshold,mem_col.mp hu,idxEq]; omega

theorem short (hs : Sparse E) : q ≤ 3 := s.fibre.short hs s.fit

end Seam

end
end YiboGaoWeylConvexBalance.Peaks
