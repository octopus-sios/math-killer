import Conjectures.UniqueMaximumPlanar.Projection

/-!
# Reading a bipartite rotation

There are two darts per retained edge and one extra mark for each
unused vertex. The latter marks contribute equally to all three counts.
-/

namespace UniqueMaximumPlanar.Closure.Rotation
noncomputable section
open Classical Fintype Sum

abbrev Flags (I X : Type) := (I ⊕ I) ⊕ X

variable {I X A B : Type} [Fintype I] [Fintype X] [Fintype A] [Fintype B]

def reverse : Flags I X → Flags I X
  | inl (inl i) => inl (inr i)
  | inl (inr i) => inl (inl i)
  | inr x => inr x

def rowMap (a : I → A) (b : I → B) : Flags I X → (A ⊕ B) ⊕ X
  | inl (inl i) => inl (inl (a i))
  | inl (inr i) => inl (inr (b i))
  | inr x => inr x

variable {a : I → A} {b : I → B} {P : Flags I X → Flags I X}

omit [Fintype X] [Fintype A] [Fintype B] in
lemma split_rows (hp : Function.Injective P) (hr : Cycles P (rowMap a b)) :
    ∃ L R : Equiv.Perm I, P = rowMap L R ∧ Cycles L a ∧ Cycles R b := by
  have left (i : I) : ∃ j, P (inl (inl i)) = inl (inl j) := by
    have := hr.same (inl (inl i))
    cases e : P (inl (inl i)) with
    | inl t => cases t with
      | inl j => exact ⟨j,rfl⟩
      | inr => simp [e,rowMap] at this
    | inr => simp [e,rowMap] at this
  have right (i : I) : ∃ j, P (inl (inr i)) = inl (inr j) := by
    have := hr.same (inl (inr i))
    cases e : P (inl (inr i)) with
    | inl t => cases t with
      | inr j => exact ⟨j,rfl⟩
      | inl => simp [e,rowMap] at this
    | inr => simp [e,rowMap] at this
  choose l hl using left
  choose r hr' using right
  have aux {f : I → I} {g : I → Flags I X} (hg : Function.Injective g)
      (hf : ∀ i, P (g i) = g (f i)) : Function.Bijective f := by
    have hi : Function.Injective f := fun i j he =>
      hg (hp ((hf i).trans ((congrArg g he).trans (hf j).symm)))
    exact ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  let L := Equiv.ofBijective l (aux (g := fun i => inl (inl i)) (by intro i j e; simpa using e) hl)
  let R := Equiv.ofBijective r (aux (g := fun i => inl (inr i)) (by intro i j e; simpa using e) hr')
  have eq : P = rowMap L R := by
    funext z
    rcases z with (i|i)|x
    · exact hl _
    · exact hr' _
    · have h := hr.same (inr x)
      rcases e : P (inr x) with (i|i)|y <;> simp [e,rowMap] at h
      rw [h]; rfl
  rw [eq] at hr
  refine ⟨L,R,eq,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro x
    obtain ⟨(i|i)|y,h⟩ := hr.onto (inl (inl x)) <;> simp [rowMap] at h
    exact ⟨i,h⟩
  · intro i
    simpa [rowMap] using hr.same (inl (inl i))
  · intro s hs i j he hi
    let t : Flags I X → Prop := Sum.elim (Sum.elim s (fun _ => False)) (fun _ => False)
    have ht : Inv (rowMap L R) t := by
      rintro ((z|z)|x)
      · exact hs z
      · rfl
      · rfl
    exact hr.single t ht (inl (inl i)) (inl (inl j)) (by simp [rowMap,he]) hi
  · intro x
    obtain ⟨(i|i)|y,h⟩ := hr.onto (inl (inr x)) <;> simp [rowMap] at h
    exact ⟨i,h⟩
  · intro i
    simpa [rowMap] using hr.same (inl (inr i))
  · intro s hs i j he hi
    let t : Flags I X → Prop := Sum.elim (Sum.elim (fun _ => False) s) (fun _ => False)
    have ht : Inv (rowMap L R) t := by
      rintro ((z|z)|x)
      · rfl
      · exact hs z
      · rfl
    exact hr.single t ht (inl (inr i)) (inl (inr j)) (by simp [rowMap,he]) hi

variable (L R : I → I)

lemma faces_double (X : Type) [Fintype X] :
    cyc (rowMap (X := X) L R ∘ reverse) = cyc (L ∘ R) + card X := by
  let l := lab id (L ∘ R)
  have hc : Cycles (L ∘ R) l := asCycles _
  let f : Flags I X → Labels id (L ∘ R) ⊕ X :=
    Sum.elim (Sum.elim (inl ∘ l) (inl ∘ l ∘ L)) inr
  have hf : Cycles (rowMap L R ∘ reverse) f := by
    constructor
    · rintro (z|x)
      · obtain ⟨i,rfl⟩ := hc.onto z
        exact ⟨inl (inl i),rfl⟩
      exact ⟨inr x,rfl⟩
    · rintro ((i|i)|x)
      · exact congrArg inl (hc.same i)
      · rfl
      · rfl
    · intro s hs
      have h (i : I) : s (inl (inl (L i))) ↔ s (inl (inr i)) := hs (inl (inr i))
      have h' (i : I) : s (inl (inl (L (R i)))) ↔ s (inl (inl i)) :=
        (h (R i)).trans (hs (inl (inl i)))
      have e := hc.single (fun i => s (inl (inl i))) h'
      rintro ((i|i)|x) ((j|j)|y) he <;> simp only [f,Sum.elim_inl,Sum.elim_inr,
        Function.comp_apply,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at he
      · exact e i j he
      · exact fun h₁ => (h j).mp (e _ _ he h₁)
      · exact fun h₁ => e _ _ he ((h i).mpr h₁)
      · exact fun h₁ => (h j).mp (e _ _ he ((h i).mpr h₁))
      · subst y; exact id
  rw [cycles_num hf,card_sum]
  rfl

lemma parts_double (X : Type) [Fintype X] :
    parts (rowMap (X := X) L R) reverse = parts L R + card X := by
  let l := lab L R
  have hc : Parts L R l := asParts _ _
  let f : Flags I X → Labels L R ⊕ X :=
    Sum.elim (Sum.elim (inl ∘ l) (inl ∘ l)) inr
  have hf : Parts (rowMap L R) reverse f := by
    constructor
    · rintro (z|x)
      · obtain ⟨i,rfl⟩ := hc.onto z
        exact ⟨inl (inl i),rfl⟩
      exact ⟨inr x,rfl⟩
    · rintro ((i|i)|x)
      · exact congrArg inl (hc.left i)
      · exact congrArg inl (hc.right i)
      · rfl
    · rintro ((i|i)|x) <;> rfl
    · intro s hs ht
      have h (i : I) : s (inl (inr i)) ↔ s (inl (inl i)) := ht (inl (inl i))
      have h' (i : I) : s (inl (inl (R i))) ↔ s (inl (inl i)) :=
        (h (R i)).symm.trans ((hs (inl (inr i))).trans (h i))
      have e := hc.single (fun i => s (inl (inl i))) (fun i => hs (inl (inl i))) h'
      rintro ((i|i)|x) ((j|j)|y) he <;> simp only [f,Sum.elim_inl,Sum.elim_inr,
        Function.comp_apply,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at he
      · exact e i j he
      · exact fun h₁ => (h j).mpr (e _ _ he h₁)
      · exact fun h₁ => e _ _ he ((h i).mp h₁)
      · exact fun h₁ => (h j).mpr (e _ _ he ((h i).mp h₁))
      · subst y; exact id
  rw [parts_num hf,card_sum]
  rfl

theorem two_sides (hp : Function.Injective P) (hr : Cycles P (rowMap a b))
    (he : 2 * (cyc P + cyc (P ∘ reverse)) = 2 * card I + 4 * parts P reverse) :
    ∃ L R : Equiv.Perm I, Cycles L a ∧ Cycles R b ∧
      card A + card B + cyc (L ∘ R) = card I + 2 * parts L R := by
  rw [cycles_num hr,card_sum,card_sum] at he
  obtain ⟨L,R,eq,hl,hr'⟩ := split_rows hp hr
  rw [eq,faces_double,parts_double] at he
  exact ⟨L,R,hl,hr',by omega⟩

end
end UniqueMaximumPlanar.Closure.Rotation


/-! # The bipartite subrotation theorem -/

namespace UniqueMaximumPlanar.Closure.Rotation
noncomputable section
open Classical Fintype Sum

variable {I X A B D Y : Type} [Fintype I] [Fintype X] [Fintype A] [Fintype B] [Fintype D]
    {a : I → A} {b : I → B} {p t : D → D} {v : D → Y}

lemma onMarks {g : Flags I X → D} (hm : Marks p g)
    (ht : Function.Involutive t) (hn : ∀ i, t i ≠ i)
    (he : 2 * (cyc p + cyc (p ∘ t)) = card D + 4 * parts p t)
    (hs : ∀ i, t (g (inl (inl i))) = g (inl (inr i))) :
    2 * (cyc hm.nextMark + cyc (hm.nextMark ∘ reverse)) =
      2 * card I + 4 * parts hm.nextMark reverse := by
  let f (z : I ⊕ I) := g (inl z)
  let S := Finset.univ.image f
  have mem (i : D) : i ∈ S ↔ ∃ z, f z = i := by simp [S]
  have atRight (i) : t (g (inl (inr i))) = g (inl (inl i)) := by rw [← hs,ht]
  have closed : Closed t S := by
    intro i hi
    obtain ⟨z,rfl⟩ := (mem i).mp hi
    rw [mem]
    cases z with
    | inl i => exact ⟨inr i,(hs i).symm⟩
    | inr i => exact ⟨inl i,(atRight i).symm⟩
  have count : S.card = 2 * card I := by
    have hi : Function.Injective f := fun _ _ e => inl.inj (hm.inj e)
    unfold S
    rw [Finset.card_image_of_injective _ hi,
      Finset.card_univ,card_sum,two_mul]
  have e := restrict_euler p t hm.rot ht hn he closed
  have fix' (i : D) (hi : i ∉ Set.range g) : mask t S i = i := by
    have h : i ∉ S := by
      intro h
      obtain ⟨z,rfl⟩ := (mem _).mp h
      exact hi ⟨inl z,rfl⟩
    simp [mask,h]
  have turn (x : Flags I X) : mask t S (g x) = g (reverse x) := by
    rcases x with (i|i)|y
    · have h := (mem (f (inl i))).mpr ⟨inl i,rfl⟩
      change g (inl (inl i)) ∈ S at h
      simp [mask,h,hs,reverse]
    · have h := (mem (f (inr i))).mpr ⟨inr i,rfl⟩
      change g (inl (inr i)) ∈ S at h
      simp [mask,h,atRight,reverse]
    · have h : g (inr y) ∉ S := by
        intro a
        obtain ⟨z,hz⟩ := (mem _).mp a
        have : (inl z : Flags I X) = inr y := hm.inj hz
        contradiction
      simp [mask,h,reverse]
  obtain ⟨u,w,z⟩ := hm.compress fix' turn
  rw [u,w,z,count] at e
  exact e

theorem embedded (hp : Function.Injective p) (ht : Function.Involutive t)
    (hn : ∀ i, t i ≠ i) (he : 2 * (cyc p + cyc (p ∘ t)) = card D + 4 * parts p t)
    (hv : Cycles p v) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (g : Flags I X → D) (hg : Function.Injective g)
    (e : (A ⊕ B) ⊕ X → Y) (hei : Function.Injective e) (hes : Function.Surjective e)
    (hg' : ∀ x, v (g x) = e (rowMap a b x))
    (hs : ∀ i, t (g (inl (inl i))) = g (inl (inr i))) :
    ∃ L R : Equiv.Perm I, Cycles L a ∧ Cycles R b ∧
      card A + card B + cyc (L ∘ R) = card I + 2 * parts L R := by
  have onto : Function.Surjective (rowMap (X := X) a b) := by
    rintro ((x|y)|z)
    · obtain ⟨i,rfl⟩ := ha x; exact ⟨inl (inl i),rfl⟩
    · obtain ⟨i,rfl⟩ := hb y; exact ⟨inl (inr i),rfl⟩
    · exact ⟨inr z,rfl⟩
  have hm : Marks p g := by
    refine ⟨hp,hg,fun i => ?_⟩
    obtain ⟨z,hz⟩ := hes (v i)
    obtain ⟨w,rfl⟩ := onto z
    obtain ⟨k,hk⟩ := reach hv hp (hz.symm.trans (hg' w).symm)
    exact ⟨k,w,hk.symm⟩
  have hr := hm.rotation hv
  have hc : Cycles hm.nextMark (rowMap a b) := by
    refine ⟨onto, ?_, ?_⟩
    · intro i
      exact hei (((hg' _).symm.trans (hr.same i)).trans (hg' _))
    · intro s hu i j hij
      exact hr.single s hu i j (((hg' i).trans (congrArg e hij)).trans (hg' j).symm)
  exact two_sides (Finite.injective_iff_surjective.mpr hm.next_onto) hc (onMarks hm ht hn he hs)


omit [Fintype I] [Fintype X] [Fintype A] [Fintype B] [Fintype D] in
lemma marked_inj (v : D → Y) (t : D → D) (ht : Function.Involutive t)
    (g : Flags I X → D) (e : (A ⊕ B) ⊕ X → Y) (hei : Function.Injective e)
    (simple : Function.Injective (fun i => (a i,b i)))
    (hg : ∀ x, v (g x) = e (rowMap a b x))
    (hs : ∀ i, t (g (inl (inl i))) = g (inl (inr i))) : Function.Injective g := by
  have eq {x y} (h : g x = g y) : rowMap a b x = rowMap a b y :=
    hei (((hg x).symm.trans (congrArg v h)).trans (hg y))
  have left {i j : I} (h : g (inl (inl i)) = g (inl (inl j))) : i = j := by
    have e₁ := eq h
    have h' := congrArg t h
    rw [hs,hs] at h'
    have e₂ := eq h'
    exact simple (Prod.ext (inl.inj (inl.inj e₁)) (inr.inj (inl.inj e₂)))
  rintro ((i|i)|x) ((j|j)|y) h <;> have he := eq h <;> simp [rowMap] at he ⊢
  · exact left h
  · rw [← hs,← hs] at h
    exact left (ht.injective h)
  · exact he

variable {n : ℕ} {U W : Set (Fin n)} [Fintype U] [Fintype W]

abbrev Edge (H : SimpleGraph (Fin n)) (U W : Set (Fin n)) :=
  {z : U × W // H.Adj z.1.val z.2.val}

abbrev Extra (U W : Set (Fin n)) := {z : Fin n // z ∉ U ∧ z ∉ W}

def base : (U ⊕ W) ⊕ Extra U W → Fin n
  | inl (inl x) => x.val
  | inl (inr y) => y.val
  | inr z => z.val

omit [Fintype U] [Fintype W] in
lemma base_bij (hd : Disjoint U W) : Function.Bijective (base (U := U) (W := W)) := by
  have du (x : U) (y : W) : x.val ≠ y.val := fun e => Set.disjoint_left.mp hd x.property (e.symm ▸ y.property)
  have ex (x : U) (z : Extra U W) : x.val ≠ z.val := fun e => z.property.1 (e ▸ x.property)
  have ey (y : W) (z : Extra U W) : y.val ≠ z.val := fun e => z.property.2 (e ▸ y.property)
  constructor
  · rintro ((i|i)|x) ((j|j)|y) h <;> simp only [base] at h <;> try simp only [inl.injEq,inr.injEq]
    · exact Subtype.ext h
    · exact (du i j h).elim
    · exact (ex i y h).elim
    · exact (du j i h.symm).elim
    · exact Subtype.ext h
    · exact (ey i y h).elim
    · exact (ex j x h.symm).elim
    · exact (ey j x h.symm).elim
    · exact Subtype.ext h
  · intro x
    by_cases h : x ∈ U
    · exact ⟨inl (inl ⟨x,h⟩),rfl⟩
    by_cases h' : x ∈ W
    · exact ⟨inl (inr ⟨x,h'⟩),rfl⟩
    exact ⟨inr ⟨x,h,h'⟩,rfl⟩

/-- All the edges of a bipartite graph on two disjoint sets, without
isolates on either set, inherit a spherical rotation from any planar
supergraph. Vertices outside the two sets need not be incident to an
edge. -/
theorem subrotation (H : SimpleGraph (Fin n)) (hn : 1 < n) (hp : Planar H)
    (hd : Disjoint U W)
    (ha : ∀ x : U, ∃ y : W, H.Adj x.val y.val)
    (hb : ∀ y : W, ∃ x : U, H.Adj x.val y.val) :
    ∃ (L R : Equiv.Perm (Edge H U W)),
      Cycles L (fun i => i.val.1) ∧ Cycles R (fun i => i.val.2) ∧
      card U + card W + cyc (L ∘ R) = card (Edge H U W) + 2 * parts L R := by
  rcases hp with h|⟨G,hle,hc,r,hr,he⟩
  · omega
  have h : Rows G r := ⟨hc,hn,hr⟩
  let a (i : Edge H U W) := i.val.1
  let b (i : Edge H U W) := i.val.2
  have h₁ : Function.Surjective a := by
    intro x
    obtain ⟨y,e⟩ := ha x
    exact ⟨⟨(x,y),e⟩,rfl⟩
  have h₂ : Function.Surjective b := by
    intro y
    obtain ⟨x,e⟩ := hb y
    exact ⟨⟨(x,y),e⟩,rfl⟩
  have h₃ : Function.Injective (fun i => (a i,b i)) := fun i j e => Subtype.ext e
  let f (i : Edge H U W) : Flag n r := h.dart (hle i.property)
  let g : Flags (Edge H U W) (Extra U W) → Flag n r :=
    Sum.elim (Sum.elim f (h.flip ∘ f)) (fun x => (h.onto x.val).choose)
  have hg (x) : (g x).1 = base (rowMap a b x) := by
    rcases x with (i|i)|z
    · rfl
    · rfl
    · exact (h.onto z.val).choose_spec
  have hs (i) : h.flip (g (inl (inl i))) = g (inl (inr i)) := rfl
  have be := base_bij hd
  have hi := marked_inj Sigma.fst h.flip h.rev g base be.1 h₃ hg hs
  exact embedded h.injective h.rev h.ne (h.euler he) h.vertices h₁ h₂ g hi base be.1 be.2 hg hs

end
end UniqueMaximumPlanar.Closure.Rotation

namespace UniqueMaximumPlanar.Closure
open Rotation

/-- A counterexample to seven colours would give a loopless sphere
map admitting no five-colouring with a unique maximum on each face.
No embedding or closure hypotheses are needed in this reduction. -/
theorem facial_obstruction {n : ℕ} (G : SimpleGraph (Fin n)) (hp : Planar G)
    (hi : ∀ x, ∃ y, G.Adj x y) (hn : ¬ HasUM G 7) :
    ∃ (D A T C : Type) (_ : Fintype D) (_ : Fintype A) (_ : Fintype T) (_ : Fintype C)
      (M : SphereMap D A T C), ¬ ∃ c : A → Fin 5, ∀ t, Wins c (incident M t) := by
  classical
  have many : 1 < n := by
    by_contra! h
    apply hn
    refine ⟨fun _ => 0, fun x => ?_⟩
    obtain ⟨y,hy⟩ := hi x
    exact (hy.ne (Fin.ext (by omega))).elim
  obtain ⟨H,U,W,_,hp',hb,hs,_,ha,_,hc⟩ := obstruction G hp hi hn
  have left (x : U) : ∃ y : W, H.Adj x.val y.val := by
    obtain ⟨g,hg⟩ := ha x x.property
    exact ⟨⟨g 0,(hg 0).1⟩,(hg 0).2.symm⟩
  have right (y : W) : ∃ x : U, H.Adj x.val y.val := by
    obtain ⟨x,hx⟩ := (hs y y.property).nonempty
    exact ⟨⟨x,hb.symm.mem_of_mem_adj y.property hx⟩,SimpleGraph.Adj.symm hx⟩
  obtain ⟨L,R,hl,hr,he⟩ := subrotation H many hp' hb.1 left right
  let m : BipartiteSphere (Edge H U W) U W (Labels id (L ∘ R)) (Labels L R) :=
    { a := fun i => i.val.1
      b := fun i => i.val.2
      simple := fun _ _ e => Subtype.ext e
      left := L
      right := R
      face := lab id (L ∘ R)
      part := lab L R
      lRot := hl
      rRot := hr
      faces := asCycles _
      parts := asParts _ _
      euler := he }
  have hm (w : W) (x : U) : x ∈ m.star w ↔ H.Adj w.val x.val := by
    constructor
    · rintro ⟨i,rfl,rfl⟩
      exact i.property.symm
    · intro h
      exact ⟨⟨(x,w),h.symm⟩,rfl,rfl⟩
  obtain ⟨M,hM⟩ := transfer H hb hs hc m hm
  exact ⟨_,_,_,_,_,_,_,_,M,hM⟩

end UniqueMaximumPlanar.Closure
