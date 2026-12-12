import Conjectures.TuzaFive.Hub

/-! ## Packing seven edges on two disjoint four-edge stars -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

/-- With four colors already spent injectively in a five-element
palette, retaining two colors at each of four rows leaves a
transversal of at least three. -/
theorem partial_sdr [Nonempty V] (L : V → Finset V) (S R : Finset V)
    (five : #S = 5) (four : #R = 4) (g : V → V)
    (h : ∀ i ∈ R, 3 ≤ #(L i)) (s : ∀ i ∈ R, L i ⊆ S)
    (u : ∀ i ∈ R, ∀ j ∈ R, g i ∈ L i → g j ∈ L j → g i = g j → i = j) :
    ∃ B ⊆ R, #B = 3 ∧ ∃ f : V → V, Set.InjOn f B ∧ ∀ i ∈ B, f i ∈ (L i).erase (g i) := by
  let M := fun i => (L i).erase (g i)
  have size (i) (p : i ∈ R) : 2 ≤ #(M i) := by
    have := h i p
    by_cases b : g i ∈ L i
    · unfold M;rw [card_erase_of_mem b];omega
    simp [M,erase_eq_of_notMem b]; omega
  have large : 3 ≤ #(R.biUnion M) := by
    by_contra! hh
    have eq (i) (p : i ∈ R) : M i = R.biUnion M :=
      eq_of_subset_of_card_le (fun _ k => mem_biUnion.mpr ⟨i,p,k⟩) (by have := size i p;omega)
    have hit (i) (p : i ∈ R) : g i ∈ L i := by
      by_contra miss
      have e := eq i p
      simp only [M,erase_eq_of_notMem miss] at e
      have := h i p
      rw [e] at this
      change 3 ≤ #(R.biUnion M) at this
      omega
    have inj : Set.InjOn g R := fun i p j q => u i p j q (hit i p) (hit j q)
    have dj : Disjoint (R.image g) (R.biUnion M) := by
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨i,p,rfl⟩ := mem_image.mp ha
      rw [← eq i p] at hb
      exact notMem_erase _ _ hb
    obtain ⟨i,p⟩ := card_pos.mp (show 0 < #R by omega)
    have sub : R.image g ∪ R.biUnion M ⊆ S := union_subset
      (image_subset_iff.mpr (fun j hj => s _ hj (hit _ hj)))
      (biUnion_subset.mpr (fun j hj => (erase_subset _ _).trans (s _ hj)))
    have n := card_le_card sub
    rw [card_union_of_disjoint dj,card_image_of_injOn inj,← eq i p] at n
    have := size i p
    omega
  obtain ⟨i,p⟩ := card_pos.mp (show 0 < #R by omega)
  obtain ⟨j,q,a⟩ : ∃ j ∈ R, 3 ≤ #(M i ∪ M j) := by
    by_cases hi : 3 ≤ #(M i)
    · exact ⟨i,p,by simpa⟩
    have miss : ¬ R.biUnion M ⊆ M i := fun t => hi (large.trans (card_le_card t))
    obtain ⟨c,hc,hn⟩ := not_subset.mp miss
    obtain ⟨j,q,k⟩ := mem_biUnion.mp hc
    have lt := card_lt_card (show M i ⊂ M i ∪ M j from
      ⟨subset_union_left,fun t => hn (t (mem_union_right _ k))⟩)
    have := size i p
    exact ⟨j,q,by omega⟩
  have ij : ({i,j} : Finset V) ⊆ R := by simp [insert_subset_iff,p,q]
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < #(R \ {i,j}) by
    rw [card_sdiff_of_subset ij]; have := @card_le_two V _ i j; omega)
  obtain ⟨rc,ne⟩ := mem_sdiff.mp hc
  let B := R.erase c
  have n : #B = 3 := by simp [B,card_erase_of_mem rc,four]
  have sub : B ⊆ R := erase_subset _ _
  refine ⟨B,sub,n,sdr (L := M) ?_⟩
  intro X hx
  by_cases hn : X.Nonempty
  · obtain ⟨x,px⟩ := hn
    have z := (size x (sub (hx px))).trans
      (card_le_card (show M x ⊆ X.biUnion M from fun _ k => mem_biUnion.mpr ⟨_,px,k⟩))
    by_cases t : #X ≤ 2
    · exact t.trans z
    have eq : X = B := eq_of_subset_of_card_le hx (by omega)
    have ib : i ∈ X := eq.symm ▸ (mem_erase.mpr ⟨by grind,p⟩ : i ∈ B)
    have jb : j ∈ X := eq.symm ▸ (mem_erase.mpr ⟨by grind,q⟩ : j ∈ B)
    rw [show #X = 3 from eq.symm ▸ n]
    exact a.trans (card_le_card (union_subset (fun _ k => mem_biUnion.mpr ⟨_,ib,k⟩)
      (fun _ k => mem_biUnion.mpr ⟨_,jb,k⟩)))
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem Split.double (p : Split G S T) (b : Two (J G T))
    (h : q (J G T) x = 4) (k : q (J G T) y = 4)
    (xy : x ≠ y) (miss : s(x,y) ∉ J G T) (m : #(J G T) ≤ 8) : False := by
  let : Nonempty V := ⟨x⟩
  let D := J G T
  let R := nb D y
  let H := hub D x
  have one : #H = 4 := (hub_card _ _).trans h
  obtain ⟨f,c⟩ := p.paintHub b x
  let L := fun i => A G S y ∩ A G S i
  have xR : x ∉ R := fun t => miss (rev (mem_nb.mp t))
  have yR : y ∉ R := fun t => p.simple y ((inside_sub _ _) (mem_nb.mp t))
  let g := fun i => if s(x,i) ∈ D then f s(i,x) else y
  have gif (i) (hi : g i ∈ L i) : s(x,i) ∈ D ∧ g i = f s(i,x) := by
    by_cases hit : s(x,i) ∈ D
    · exact ⟨hit,ite_eq_left hit⟩
    have e : g i = y := ite_eq_right hit
    have no := (mem_A.mp (mem_inter.mp hi).1).1
    rw [e] at no
    exact (p.simple y no).elim
  have inj (i) (_ : i ∈ R) (j) (_ : j ∈ R) (a : g i ∈ L i)
      (d : g j ∈ L j) (eq : g i = g j) : i = j := by
    obtain ⟨ai,h1⟩ := gif _ a
    obtain ⟨aj,h2⟩ := gif _ d
    apply c.2 x i j (hub_iff.mpr ⟨ai,.inl rfl⟩) (hub_iff.mpr ⟨aj,.inl rfl⟩)
    rw [Sym2.eq_swap (a := x) (b := i),Sym2.eq_swap (a := x) (b := j),← h1,← h2,eq]
  obtain ⟨B,hb,n,z,hz,tz⟩ := partial_sdr L S R p.five k g
    (fun _ i => p.lists b (mem_nb.mp i))
    (fun _ _ => inter_subset_left.trans (show A G S y ⊆ S from inter_subset_right)) inj
  let Y := star y B
  have inY {i j : V} (ij : s(i,j) ∈ Y) : (i = y ∧ j ∈ B) ∨ (i ∈ B ∧ j = y) := by
    obtain ⟨a,ha,e⟩ := mem_image.mp ij
    have := Sym2.eq_iff.mp e
    grind only
  have sub : Y ⊆ D := image_subset_iff.mpr (fun _ a => mem_nb.mp (hb a))
  have yout : ∀ i ∈ B, i ≠ x := fun i h e => xR (e ▸ hb h)
  have no (a) (ha : a ∈ B) : s(y,a) ∉ H := fun e => by
    rcases (hub_iff.mp e).2 with e|e
    · exact xy e.symm
    exact yout a ha e
  have dj : Disjoint Y H := by
    apply disjoint_left.mpr
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact no _ hi
  let w := fun e : Sym2 V => if h : ∃ i ∈ B, s(y,i) = e then z h.choose else f e
  have fresh (i) (a : i ∈ B) : w s(y,i) = z i := by
    unfold w
    split
    · rename_i h; exact congrArg z (Sym2.congr_right.mp h.choose_spec.2)
    rename_i h; exact (h ⟨i,a,rfl⟩).elim
  have old {e} (i : e ∈ H) : w e = f e := dite_eq_right (disjoint_right.mp dj i ∘ mem_image.mpr)
  have cross (i j k : V) (a : s(i,j) ∈ Y) (d : s(i,k) ∈ H) : w s(i,j) ≠ w s(i,k) := by
    obtain ⟨ik,t⟩ := hub_iff.mp d
    rw [old d]
    rcases inY a with ⟨rfl,_⟩|⟨u,rfl⟩
    · rcases t with e|rfl
      · exact (xy e.symm).elim
      exact (miss (rev ik)).elim
    have eq := t.resolve_left (yout i u)
    rw [eq] at ik ⊢
    rw [Sym2.eq_swap (a := i) (b := j),fresh _ u]
    have hh := (mem_erase.mp (tz i u)).1
    simpa [g,rev ik] using hh
  have paint : Paint G S (Y ∪ H) w := by
    constructor
    · intro i j ij
      rcases mem_union.mp ij with u|u
      · rcases inY u with ⟨rfl,t⟩|⟨t,rfl⟩
        · rw [fresh _ t];exact (mem_inter.mp (mem_erase.mp (tz _ t)).2).1
        rw [Sym2.eq_swap,fresh _ t];exact (mem_inter.mp (mem_erase.mp (tz _ t)).2).2
      rw [old u];exact c.1 _ _ u
    intro i j k ij ik e
    rcases mem_union.mp ij with u|u <;> rcases mem_union.mp ik with t|t
    · by_cases eq : i = y
      · subst i
        have jB : j ∈ B := (inY u).elim And.right (fun a => (yR (hb a.1)).elim)
        have kB : k ∈ B := (inY t).elim And.right (fun a => (yR (hb a.1)).elim)
        rw [fresh j jB,fresh k kB] at e
        exact hz jB kB e
      have := inY u; have := inY t; grind only
    · exact (cross _ _ _ u t e).elim
    · exact (cross _ _ _ t u e.symm).elim
    rw [old u,old t] at e
    exact c.2 _ _ _ u t e
  have lim := p.limit (union_subset sub (hub_sub D x)) paint
  have size : #Y = #B := card_image_of_injective _ fun _ _ e => Sym2.congr_right.mp e
  rw [card_union_of_disjoint dj,size,n,one] at lim
  omega
end
end TuzaFive

