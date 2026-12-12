import Conjectures.TuzaFive.Isolate

/-! ## Small and subcubic remainders -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

def hub (D : Ed V) (x : V) := star x (nb D x)
theorem hub_sub (D : Ed V) (x : V) : hub D x ⊆ D :=
  image_subset_iff.mpr (fun _ => mem_nb.mp)
theorem hub_card (D : Ed V) (x : V) : #(hub D x) = q D x :=
  card_image_of_injective _ fun _ _ h => Sym2.congr_right.mp h
theorem hub_iff {a b : V} : s(a,b) ∈ hub D x ↔ s(a,b) ∈ D ∧ (a = x ∨ b = x) := by
  constructor
  · intro h
    refine ⟨hub_sub _ _ h,?_⟩
    obtain ⟨i,_,e⟩ := mem_image.mp h
    rcases Sym2.eq_iff.mp e with t|t
    · exact .inl t.1.symm
    exact .inr t.1.symm
  rintro ⟨h,rfl|rfl⟩
  · exact spoke _ (mem_nb.mpr h)
  exact rev (spoke _ (mem_nb.mpr (rev h)))

theorem Paint.more (c : Paint G S D f) {i : V}
    (hi : i ∈ A G S x ∩ A G S y) (hx : i ∉ used D f x) (hy : i ∉ used D f y)
    (out : s(x,y) ∉ D) :
    ∃ g, Paint G S (insert s(x,y) D) g := by
  let g := fun e => if e = s(x,y) then i else f e
  have old {a b : V} (h : s(a,b) ∈ D) : g s(a,b) = f s(a,b) := by
    exact ite_eq_right (by rintro eq;exact out (eq ▸ h))
  have no (a b d : V) (h : s(a,b) ∈ D) (eq : s(a,d) = s(x,y)) : g s(a,b) ≠ i := by
    rw [old h]
    intro e
    have m : i ∈ used D f a := mem_image.mpr ⟨b,mem_nb.mpr h,e⟩
    rcases Sym2.eq_iff.mp eq with u|u
    · exact hx (u.1 ▸ m)
    exact hy (u.1 ▸ m)
  refine ⟨g,?_,?_⟩
  · intro a b h
    rcases mem_insert.mp h with e|e
    · rw [e,show g s(x,y) = i from ite_eq_left rfl]
      rcases Sym2.eq_iff.mp e with t|t
      · rw [t.1]; exact (mem_inter.mp hi).1
      rw [t.1]; exact (mem_inter.mp hi).2
    rw [old e]; exact c.1 _ _ e
  intro a b d h k eq
  rcases mem_insert.mp h with e|e <;> rcases mem_insert.mp k with t|t
  · exact Sym2.congr_right.mp (e.trans t.symm)
  · exact (no _ _ _ t e (eq.symm.trans (ite_eq_left e))).elim
  · exact (no _ _ _ e t (eq.trans (ite_eq_left t))).elim
  rw [old e,old t] at eq
  exact c.2 _ _ _ e t eq

theorem Split.paintHub (p : Split G S T) (b : Two (J G T)) (x : V) :
    ∃ f, Paint G S (hub (J G T) x) f := by
  let : Nonempty V := ⟨x⟩
  let R := nb (J G T) x
  let L := fun y => A G S x ∩ A G S y
  have hall : ∀ U ⊆ R, #U ≤ #(U.biUnion L) := by
    intro U sub
    by_cases h : U.Nonempty
    · have a : U ⊆ nb G x := fun i k => mem_nb.mpr (mem_J.mp (mem_nb.mp (sub k))).1
      have ind : Indep G U := by
        intro i hi j hj e
        exact indep_link b x _ (sub hi) _ (sub hj)
          (mem_J.mpr ⟨e,(mem_J.mp (mem_nb.mp (sub hi))).2.2,(mem_J.mp (mem_nb.mp (sub hj))).2.2⟩)
      apply (p.hall a ind h).le.trans
      apply card_le_card
      intro i k
      obtain ⟨y,hy,hi⟩ := mem_biUnion.mp k
      obtain ⟨xy,xt,yt⟩ := mem_J.mp (mem_nb.mp (sub hy))
      obtain ⟨xi,yi⟩ := mem_inter.mp hi
      have si : i ∈ S := by
        rcases mem_union.mp (p.ends.ends (mem_nb.mp xi)).2 with s|t
        · exact s
        exact (indep_link b x _ (sub hy) i (mem_nb.mpr (mem_J.mpr ⟨mem_nb.mp xi,xt,t⟩))
          (mem_J.mpr ⟨mem_nb.mp yi,yt,t⟩)).elim
      exact mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨mem_inter.mpr ⟨xi,si⟩,mem_inter.mpr ⟨yi,si⟩⟩⟩
    simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨g,hg,cg⟩ := sdr hall
  let f := fun e : Sym2 V => if h : ∃ i, s(x,i) = e then g h.choose else x
  have val (i : V) : f s(x,i) = g i := by
    unfold f
    split
    · rename_i h
      exact congrArg g (Sym2.congr_right.mp h.choose_spec)
    · rename_i h; exact (h ⟨_,rfl⟩).elim
  refine ⟨f,?_,?_⟩
  · intro i j k
    obtain ⟨ij,h|h⟩ := hub_iff.mp k
    · subst i; rw [val]
      exact (mem_inter.mp (cg j (mem_nb.mpr ij))).1
    subst j; rw [Sym2.eq_swap,val]
    exact (mem_inter.mp (cg i (mem_nb.mpr (rev ij)))).2
  intro i j k a d eq
  obtain ⟨ij,u⟩ := hub_iff.mp a
  obtain ⟨ik,w⟩ := hub_iff.mp d
  by_cases e : i = x
  · subst i; rw [val,val] at eq
    exact hg (mem_nb.mpr ij) (mem_nb.mpr ik) eq
  exact (u.resolve_left e).trans (w.resolve_left e).symm

theorem Split.small_paint (p : Split G S T) (b : Two (J G T)) (n : #(J G T) ≤ 5) :
    ∃ f, Paint G S (J G T) f := by
  by_cases h : MaxD (J G T) 3
  · exact p.color b (Subset.refl _) h
  unfold MaxD at h
  push Not at h
  obtain ⟨x,hx⟩ := h
  obtain ⟨f,c⟩ := p.paintHub b x
  let D := hub (J G T) x
  have sub : D ⊆ J G T := hub_sub _ _
  have cnt : #D = q (J G T) x := hub_card _ _
  by_cases eq : D = J G T
  · exact ⟨f,eq ▸ (show Paint G S D f from c)⟩
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
  obtain ⟨e,he⟩ := card_eq_one.mp (show #(J G T \ D) = 1 by rw [card_sdiff_of_subset sub];omega)
  induction e using Sym2.ind with
  | _ a i =>
    obtain ⟨ai,out⟩ := mem_sdiff.mp (show s(a,i) ∈ J G T \ D by rw [he];simp)
    have ne : ¬ (a = x ∨ i = x) := fun h => out (hub_iff.mpr ⟨ai,h⟩)
    have bound (u : V) (nu : u ≠ x) : #(used D f u) ≤ 1 := by
      apply card_image_le.trans
      apply card_le_one.mpr
      intro j hj k hk
      exact ((hub_iff.mp (mem_nb.mp hj)).2.resolve_left nu).trans
        ((hub_iff.mp (mem_nb.mp hk)).2.resolve_left nu).symm
    have left := bound a (by tauto)
    have right := bound i (by tauto)
    have avail : ¬ A G S a ∩ A G S i ⊆ used D f a ∪ used D f i := by
      intro sub
      have := (p.lists b ai).trans ((card_le_card sub).trans (card_union_le _ _))
      omega
    obtain ⟨z,hz,nz⟩ := not_subset.mp avail
    rw [mem_union,not_or] at nz
    have join : insert s(a,i) D = J G T := by
      rw [← singleton_union,← he,sdiff_union_of_subset sub]
    rw [← join]
    exact c.more hz nz.1 nz.2 out

theorem Split.noLeaf (p : Split G S T) (b : Two (J G T))
    (n : 4 ≤ #(J G T)) (hv : v ∈ T) (qv : q (J G T) v = 1) : False := by
  by_cases low : #(J G T) ≤ 5
  · obtain ⟨f,c⟩ := p.small_paint b low
    exact p.leaf (Subset.refl _) c hv qv (by omega)
  obtain ⟨D,s,h,k⟩ := b.cut (p.four b)
  obtain ⟨f,c⟩ := p.color b s h
  exact p.leaf s c hv qv (by omega)

end
end TuzaFive

