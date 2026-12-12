import Conjectures.UniqueMaximumPlanar.Reduction
import Mathlib.Data.Fintype.Sum

/-!
# Facial closure of a bipartite sphere embedding

Work directly with permutations of incident flags. Around each right
vertex, replace its star by a polygon through the left neighbours,
retaining digons. This is the step needed from the facial closure lemma
of Sedlar–Škrekovski. No relation between a colouring and the embedding
is assumed. Isolates are omitted; components are on separate spheres.
-/

namespace UniqueMaximumPlanar

namespace Closure

open Sum Fintype

/-- Labels are exactly the orbits: they are onto, constant on steps, and
any invariant predicate is constant on a fibre. Taking the orbit of a
point as predicate rules out merging two different orbits. -/
structure Cycles {I L : Type*} (p : I → I) (l : I → L) : Prop where
  onto : Function.Surjective l
  same : ∀ i, l (p i) = l i
  single : ∀ s : I → Prop, (∀ i, s (p i) ↔ s i) → ∀ i j, l i = l j → s i → s j

/-- As above, for two generators. -/
structure Parts {I C : Type*} (p q : I → I) (l : I → C) : Prop where
  onto : Function.Surjective l
  left : ∀ i, l (p i) = l i
  right : ∀ i, l (q i) = l i
  single : ∀ s : I → Prop, (∀ i, s (p i) ↔ s i) → (∀ i, s (q i) ↔ s i) →
    ∀ i j, l i = l j → s i → s j

/-- I indexes edges from A to B. The two rotations on I enumerate
edges cyclically at their respective endpoints. A face step returning
to the same orientation of the bipartition turns at B, then at A.
C indexes the components, F the faces. -/
structure BipartiteSphere (I A B F C : Type) [Fintype I] [Fintype A] [Fintype B]
    [Fintype F] [Fintype C] where
  a : I → A
  b : I → B
  simple : Function.Injective (fun i => (a i,b i))
  left : Equiv.Perm I
  right : Equiv.Perm I
  face : I → F
  part : I → C
  lRot : Cycles left a
  rRot : Cycles right b
  faces : Cycles (fun i => left (right i)) face
  parts : Parts left right part
  euler : card A + card B + card F = card I + 2 * card C

/-- A spherical rotation system for a loopless multigraph. D is the
dart set. Edge reversal is an involution with different endpoints
(in particular with no fixed points). -/
structure SphereMap (D A T C : Type) [Fintype D] [Fintype A] [Fintype T]
    [Fintype C] where
  vertex : D → A
  face : D → T
  part : D → C
  rev : D → D
  reverse : Function.Involutive rev
  loopless : ∀ i, vertex (rev i) ≠ vertex i
  rot : Equiv.Perm D
  vertices : Cycles rot vertex
  faces : Cycles (fun i => rot (rev i)) face
  parts : Parts rot rev part
  euler : 2 * (card A + card T) = card D + 4 * card C

variable {I A B F C : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype F] [Fintype C]

namespace BipartiteSphere

variable (m : BipartiteSphere I A B F C)

def star (b : B) : Set A := {x | ∃ i, m.b i = b ∧ m.a i = x}

lemma next_ne (h : ∀ b, (m.star b).Nontrivial) (i : I) : m.a (m.right i) ≠ m.a i := by
  intro e
  have he : m.right i = i := m.simple (Prod.ext e (m.rRot.same i))
  have inv (j : I) : m.right j = i ↔ j = i := by
    exact ⟨fun h' => m.right.injective (h'.trans he.symm), fun h' => h' ▸ he⟩
  have eq (j) (hj : m.b j = m.b i) := m.rRot.single (· = i) inv _ _ hj.symm rfl
  obtain ⟨x, ⟨j,hj,rfl⟩, y, ⟨k,hk,rfl⟩, hne⟩ := h (m.b i)
  exact hne (congrArg m.a ((eq j hj).trans (eq k hk).symm))

/-- The two darts at the A-end of incidence i are the outgoing and
incoming polygon edges (both based at that A-vertex). -/
def turn : Equiv.Perm (I ⊕ I) where
  toFun := Sum.elim inr (fun i => inl (m.left i))
  invFun := Sum.elim (fun i => inr (m.left.symm i)) inl
  left_inv := by rintro (i|i) <;> simp
  right_inv := by rintro (i|i) <;> simp

def flip : I ⊕ I → I ⊕ I :=
  Sum.elim (fun i => inr (m.right i)) (fun i => inl (m.right.symm i))

def region : I ⊕ I → F ⊕ B :=
  Sum.elim (fun i => inl (m.face i)) (fun i => inr (m.b i))

lemma vertex_cycles : Cycles m.turn (Sum.elim m.a m.a) := by
  constructor
  · intro x
    obtain ⟨i,rfl⟩ := m.lRot.onto x
    exact ⟨inl i,rfl⟩
  · rintro (i|i)
    · rfl
    · exact m.lRot.same i
  · intro s hs
    have h₁ (i : I) : s (inr i) ↔ s (inl i) := hs (inl i)
    have h₂ (i : I) : s (inl (m.left i)) ↔ s (inl i) := (hs (inr i)).trans (h₁ i)
    have e := m.lRot.single (fun i => s (inl i)) h₂
    rintro (i|i) (j|j) he
    · exact e i j he
    · exact fun h => (h₁ j).mpr (e i j he h)
    · exact fun h => e i j he ((h₁ i).mp h)
    · exact fun h => (h₁ j).mpr (e i j he ((h₁ i).mp h))

/-- Left darts keep the old face cycles. Right darts go around
a newly closed polygon, in inverse order. -/
lemma face_cycles : Cycles (fun i => m.turn (m.flip i)) m.region := by
  constructor
  · rintro (f|b)
    · obtain ⟨i,rfl⟩ := m.faces.onto f
      exact ⟨inl i,rfl⟩
    · obtain ⟨i,rfl⟩ := m.rRot.onto b
      exact ⟨inr i,rfl⟩
  · rintro (i|i)
    · exact congrArg inl (m.faces.same i)
    · exact congrArg inr ((m.rRot.same (m.right.symm i)).symm.trans
        (congrArg m.b (m.right.apply_symm_apply i)))
  · intro s hs
    have h₁ (i) : s (inl (m.left (m.right i))) ↔ s (inl i) := hs (inl i)
    have h₂ (i) : s (inr (m.right.symm i)) ↔ s (inr i) := hs (inr i)
    have h₃ (i) : s (inr (m.right i)) ↔ s (inr i) := by
      simpa using (h₂ (m.right i)).symm
    rintro (i|i) (j|j) he
    · exact m.faces.single (fun i => s (inl i)) h₁ i j (inl.inj he)
    · have h : (inl (m.face i) : F ⊕ B) = inr (m.b j) := he
      contradiction
    · have h : (inr (m.b i) : F ⊕ B) = inl (m.face j) := he
      contradiction
    · exact m.rRot.single (fun i => s (inr i)) h₃ i j (inr.inj he)

lemma components : Parts m.turn m.flip (Sum.elim m.part m.part) := by
  constructor
  · intro x
    obtain ⟨i,rfl⟩ := m.parts.onto x
    exact ⟨inl i,rfl⟩
  · rintro (i|i)
    · rfl
    · exact m.parts.left i
  · rintro (i|i)
    · exact m.parts.right i
    · exact (m.parts.right (m.right.symm i)).symm.trans
        (congrArg m.part (m.right.apply_symm_apply i))
  · intro s hs ht
    have h₁ (i : I) : s (inr i) ↔ s (inl i) := hs (inl i)
    have h₂ (i : I) : s (inl (m.left i)) ↔ s (inl i) := (hs (inr i)).trans (h₁ i)
    have h₃ (i : I) : s (inl (m.right i)) ↔ s (inl i) :=
      (h₁ (m.right i)).symm.trans (ht (inl i))
    have e := m.parts.single (fun i => s (inl i)) h₂ h₃
    rintro (i|i) (j|j) he
    · exact e i j he
    · exact fun h => (h₁ j).mpr (e i j he h)
    · exact fun h => e i j he ((h₁ i).mp h)
    · exact fun h => (h₁ j).mpr (e i j he ((h₁ i).mp h))

def close (h : ∀ b, (m.star b).Nontrivial) : SphereMap (I ⊕ I) A (F ⊕ B) C where
  vertex := Sum.elim m.a m.a
  face := m.region
  part := Sum.elim m.part m.part
  rev := m.flip
  reverse := by rintro (i|i) <;> simp [flip]
  loopless := by
    rintro (i|i)
    · exact m.next_ne h i
    · change m.a (m.right.symm i) ≠ m.a i
      simpa using (m.next_ne h (m.right.symm i)).symm
  rot := m.turn
  vertices := m.vertex_cycles
  faces := m.face_cycles
  parts := m.components
  euler := by
    rw [Fintype.card_sum, Fintype.card_sum]
    have := m.euler
    omega

end BipartiteSphere

def incident {D T : Type} [Fintype D] [Fintype T]
    (M : SphereMap D A T C) (t : T) : Set A :=
  {x | ∃ i, M.face i = t ∧ M.vertex i = x}

/-- Every right-side open neighbourhood, including a two-element
neighbourhood, is exactly the incident vertex set of a face. -/
theorem facial_closure (m : BipartiteSphere I A B F C)
    (h : ∀ b, (m.star b).Nontrivial) :
    ∃ M : SphereMap (I ⊕ I) A (F ⊕ B) C, ∀ b, incident M (inr b) = m.star b := by
  refine ⟨m.close h,fun b => ?_⟩
  ext x
  constructor
  · rintro ⟨i|i,he,hx⟩
    · have e : (inl (m.face i) : F ⊕ B) = inr b := he
      contradiction
    · exact ⟨i,inr.inj he,hx⟩
  · rintro ⟨i,hi,hx⟩
    exact ⟨inr i,congrArg inr hi,hx⟩

/-- Transfer a bipartite obstruction as in `obstruction`, given its
sphere embedding, to a loopless plane multigraph. Even without
properness there is no five-colouring with unique maxima on its faces. -/
theorem transfer {X : Type} (H : SimpleGraph X) {U W : Set X} [Fintype U] [Fintype W]
    (hb : H.IsBipartiteWith U W) (hs : ∀ w ∈ W, (H.neighborSet w).Nontrivial)
    (hn : ¬ ∃ c : X → Fin 5, ∀ w ∈ W, Wins c (H.neighborSet w))
    (m : BipartiteSphere I U W F C)
    (hm : ∀ (w : W) (x : U), x ∈ m.star w ↔ H.Adj w.val x.val) :
    ∃ M : SphereMap (I ⊕ I) U (F ⊕ W) C,
      ¬ ∃ c : U → Fin 5, ∀ t, Wins c (incident M t) := by
  classical
  have ht (w : W) : (m.star w).Nontrivial := by
    obtain ⟨x,hx,y,hy,he⟩ := hs w w.property
    exact ⟨⟨x,hb.symm.mem_of_mem_adj w.property hx⟩,(hm w _).mpr hx,
      ⟨y,hb.symm.mem_of_mem_adj w.property hy⟩,(hm w _).mpr hy,
      fun e => he (congrArg Subtype.val e)⟩
  obtain ⟨M,hM⟩ := facial_closure m ht
  refine ⟨M,?_⟩
  rintro ⟨c,hc⟩
  let f := fun x => if h : x ∈ U then c ⟨x,h⟩ else 0
  have eq (x : U) : f x = c x := by simp [f,x.property]
  apply hn
  refine ⟨f,fun w hw _ => ?_⟩
  let b : W := ⟨w,hw⟩
  have h := hc (inr b)
  rw [hM] at h
  obtain ⟨x,hx,hmax⟩ := h (ht b).nonempty
  refine ⟨x,(hm b x).mp hx,fun y hy hne' => ?_⟩
  let z : U := ⟨y,hb.symm.mem_of_mem_adj hw hy⟩
  change f z < f x
  rw [eq,eq]
  exact hmax z ((hm b z).mpr hy) (fun e => hne' (congrArg Subtype.val e))

end Closure
end UniqueMaximumPlanar
