import Conjectures.TuzaFive.Three

/-! ## Local structure for minimum degree six -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

def Dense (G : Ed V) := #(active G) ≤ 9 ∧ ∀ x ∈ active G, 6 ≤ #(nb G x)

theorem Dense.common (d : Dense G) (xv : x ∈ nb G v) :
    3 ≤ #(nb G v ∩ nb G x) := by
  have t := active_on G
  have xs := (t.ends (mem_nb.mp xv)).2
  have vs := (t.ends (mem_nb.mp xv)).1
  have sub (y) : nb G y ⊆ active G := fun _ h => (t.ends (mem_nb.mp h)).2
  have su : nb G v ∪ nb G x ⊆ active G := union_subset (sub _) (sub _)
  have := card_union_add_card_inter (nb G v) (nb G x)
  have := (card_le_card su).trans d.1
  have := d.2 _ xs;have := d.2 _ vs
  omega

theorem Critical.forbid (p : Critical G) (d : #(nb G v) = 6)
    (hx : x ∈ nb G v) (hy : y ∈ nb G v) (hz : z ∈ nb G v)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (y0 : s(x,y) ∉ G) (z0 : s(x,z) ∉ G)
    {a b c : V} (ha : a ∈ nb G v ∩ nb G x)
    (hb : b ∈ nb G v ∩ nb G x) (hc : c ∈ nb G v ∩ nb G x)
    (_ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (edge : s(a,b) ∈ G) (e : s(y,z) ∈ G) : False := by
  let U : Finset V := {x,y,z}
  let Q := nb G v \ U
  have sub : U ⊆ nb G v := by simp [U,insert_subset_iff,hx,hy,hz]
  have cq : #Q = 3 := by simp [Q,card_sdiff_of_subset sub,d,U,xy,xz,yz]
  have no (i) (hi : i ∈ nb G v ∩ nb G x) : i ≠ x ∧ i ≠ y ∧ i ≠ z := by
    have xi := mem_nb.mp (mem_inter.mp hi).2
    exact ⟨(p.simple.ne xi).symm,fun eq => y0 (eq ▸ xi),fun eq => z0 (eq ▸ xi)⟩
  have na := no _ ha; have nb' := no _ hb; have nc := no _ hc
  have va := mem_nb.mp (mem_inter.mp ha).1
  have vb := mem_nb.mp (mem_inter.mp hb).1
  have vc := mem_nb.mp (mem_inter.mp hc).1
  have xc := mem_nb.mp (mem_inter.mp hc).2
  have vx := mem_nb.mp hx; have vy := mem_nb.mp hy; have vz := mem_nb.mp hz
  let M : Ed V := {s(y,z),s(a,b),s(x,c)}
  let X := star v Q ∪ M
  let K := X ∪ star v (nb G v)
  have sk : K ⊆ G := by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact image_subset_iff.mpr (fun _ h => mem_nb.mp (mem_sdiff.mp h).1)
    · simp [M,insert_subset_iff,e,edge,xc]
    · exact image_subset_iff.mpr (fun _ h => mem_nb.mp h)
  have sm : M ⊆ K := subset_union_right.trans subset_union_left
  have sp (i) (hi : i ∈ nb G v) : s(v,i) ∈ K := mem_union_right _ (spoke _ hi)
  have pack : 3 ≤ pk K := by
    let B := triangleEdges v x c
    have sB : B ⊆ K := by
      simp only [B,triangleEdges,insert_subset_iff,singleton_subset_iff]
      exact ⟨sp _ hx,sp _ (mem_inter.mp hc).1, sm (by simp [M])⟩
    have one : 1 ≤ pk B := tri_pk (p.simple.mono (sB.trans sk)) (x := v) (y := x) (z := c)
      (by simp [B]) (by simp [B]) (by simp [B])
    have tv := p.simple.ne vx;have tc := p.simple.ne vc
    have ty := p.simple.ne vy;have tz := p.simple.ne vz
    have ta := p.simple.ne va;have tb := p.simple.ne vb
    have two : 2 ≤ pk (K \ B) := by
      apply two_tri (p.simple.mono (sdiff_subset.trans sk)) (a := v) (b := y) (c := z) (d := a) (e := b)
        _ _ _ _ _ _ na.2.1.symm nb'.2.1.symm na.2.2.symm nb'.2.2.symm
      all_goals apply mem_sdiff.mpr; constructor
      all_goals first | exact sp _ hy | exact sp _ hz | exact sp _ (mem_inter.mp ha).1 |
        exact sp _ (mem_inter.mp hb).1 | (apply sm; simp [M]) |
        (simp only [B,mem_triangleEdges,Sym2.eq_iff];grind only)
    exact (Nat.add_le_add one two).trans
      (pk_add (disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h) sB sdiff_subset)
  apply p.charge v (nb G v) X K ⟨x,hx⟩ (Subset.refl _) sk (Subset.refl _)
  · have := (card_union_le (star v Q) M).trans (Nat.add_le_add_right (star_le _ _) _)
    have cm : #M ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
    unfold X;omega
  intro i hi j hj ij
  by_cases a : i ∈ U
  · by_cases b : j ∈ U
    · have h : s(i,j) = s(y,z) := by
        have := p.simple.ne ij
        have ny : s(y,x) ∉ G := fun h => y0 (rev h)
        have nz : s(z,x) ∉ G := fun h => z0 (rev h)
        simp only [U,mem_insert,mem_singleton] at a b
        rw [Sym2.eq_iff];grind only
      exact .inr (.inr (mem_union_right _ (by rw [h];simp [M])))
    exact .inr (.inl (mem_union_left _ (spoke _ (mem_sdiff.mpr ⟨hj,b⟩))))
  exact .inl (mem_union_left _ (spoke _ (mem_sdiff.mpr ⟨hi,a⟩)))

theorem Critical.six (p : Critical G) (dense : Dense G) (d : #(nb G v) = 6)
    (hx : x ∈ nb G v) (hy : y ∈ nb G v) (hz : z ∈ nb G v)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (y0 : s(x,y) ∉ G) : s(x,z) ∈ G := by
  by_contra z0
  have e : s(y,z) ∈ G := by
    let U : Finset V := {x,y,z}
    have sub : U ⊆ nb G v := by simp [U,insert_subset_iff,hx,hy,hz]
    have n : #U = 3 := by simp [U,xy,xz,yz]
    obtain ⟨i,a,j,b,ij⟩ := p.pair sub ⟨x,by simp [U]⟩ (by omega)
    have := p.simple.ne ij
    have ny : s(y,x) ∉ G := fun h => y0 (rev h)
    have nz : s(z,x) ∉ G := fun h => z0 (rev h)
    have t : s(i,j) = s(y,z) := by
      simp only [U,mem_insert,mem_singleton] at a b
      rw [Sym2.eq_iff];grind only
    exact t ▸ ij
  let C := nb G v ∩ nb G x
  have n : 3 ≤ #C := dense.common hx
  obtain ⟨a,ha,b,hb,ab⟩ := p.pair (show C ⊆ nb G v from inter_subset_left)
    (card_pos.mp (by omega)) (by omega)
  have nc : ¬ C ⊆ {a,b} := fun h => (by decide : ¬3 ≤ 2) (n.trans ((card_le_card h).trans card_le_two))
  obtain ⟨c,hc,miss⟩ := not_subset.mp nc
  simp at miss
  exact p.forbid d hx hy hz xy xz yz y0 z0 ha hb hc (p.simple.ne ab)
    (Ne.symm miss.1) (Ne.symm miss.2) ab e

end
end TuzaFive
