import Conjectures.Alspach.Balance
import Conjectures.Alspach.Track

/-! The auxiliary triples on a balanced sample. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {I V : Type*} [Fintype I] [Fintype V] {e : I → V → V → Prop} {W : Finset V}
    {i : I} {x y : V} {E : Finset (I ⊕ V)}


local instance (priority := 2000) : DecidableEq (I ⊕ V) := Classical.typeDecidableEq _

def nodes (I : Type*) [Fintype I] (W : Finset V) := (univ : Finset I).disjSum W
def triple (i : I) (x y : V) : Finset (I ⊕ V) := {.inl i,.inr x,.inr y}

def triples (e : I → V → V → Prop) (W : Finset V) : Finset (Finset (I ⊕ V)) :=
  univ.filter fun E => ∃ i x y, x ∈ W ∧ y ∈ W ∧ e i x y ∧ E = triple i x y

lemma tri_iff :
    E ∈ triples e W ↔ ∃ i x y, x ∈ W ∧ y ∈ W ∧ e i x y ∧ E = triple i x y := by
  simp [triples]

omit [Fintype I] [Fintype V] in
lemma triple_comm : triple i x y = triple i y x := by unfold triple; rw [pair_comm (Sum.inr x : I ⊕ V)]

omit [Fintype I] [Fintype V] in
lemma triple_pair (E : Finset V) (i : I) (x : V) :
    (Sum.inr x ∈ insert (Sum.inl i) (E.image (Sum.inr : V → I ⊕ V))) ↔ x ∈ E := by simp

omit [Fintype I] [Fintype V] in
lemma triple_inj {i j : I} {x y u v : V} (h : triple i x y = triple j u v) :
    i = j ∧ (x = u ∨ x = v) ∧ (y = u ∨ y = v) := by
  have a : Sum.inl i ∈ triple j u v := by rw [← h]; simp [triple]
  have b : Sum.inr x ∈ triple j u v := by rw [← h]; simp [triple]
  have c : Sum.inr y ∈ triple j u v := by rw [← h]; simp [triple]
  simpa [triple] using And.intro a (And.intro b c)

lemma at_point (h : Factors e) (he : E ∈ triples e W) (hx : Sum.inr x ∈ E) :
    ∃ i y, x ∈ W ∧ y ∈ W ∧ e i x y ∧ E = triple i x y := by
  obtain ⟨i,u,v,uw,vw,ev,rfl⟩ := tri_iff.mp he
  simp [triple] at hx
  rcases hx with rfl|rfl
  · exact ⟨i,v,uw,vw,ev,rfl⟩
  · exact ⟨i,u,vw,uw,h.sym ev,triple_comm⟩

lemma pair_link (h : Factors e) (i : I) (x : V) :
    #((triples e W).filter fun E => .inl i ∈ E ∧ .inr x ∈ E) ≤ 2 := by
  refine le_trans (card_le_card ?_) ((card_image_le (f := triple i x)).trans (h.deg i x).le)
  intro E he
  obtain ⟨he,hi,hx⟩ := mem_filter.mp he
  obtain ⟨j,y,_,_,ey,rfl⟩ := at_point h he hx
  simp [triple] at hi
  subst j
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,ey⟩,rfl⟩

lemma system (h : Factors e) (W : Finset V) : TripleSystem (nodes I W) (triples e W) := by
  constructor
  · intro E he
    obtain ⟨i,x,y,hx,hy,_,rfl⟩ := tri_iff.mp he
    simp [nodes,triple,insert_subset_iff,hx,hy]
  · intro E he
    obtain ⟨i,x,y,hx,hy,ey,rfl⟩ := tri_iff.mp he
    have ne : x ≠ y := by rintro rfl; exact h.loop _ _ ey
    simp [triple,ne]
  · rintro (i|x) (j|y) ne
    · have eq : ((triples e W).filter fun E => Sum.inl i ∈ E ∧ Sum.inl j ∈ E) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro E he
        obtain ⟨he,hi,hj⟩ := mem_filter.mp he
        obtain ⟨k,x,y,_,_,_,rfl⟩ := tri_iff.mp he
        simp [triple] at hi hj
        exact ne (by rw [hi,hj])
      exact (congrArg Finset.card eq).le.trans (by simp)
    · exact pair_link h i y
    · simp_rw [and_comm]
      exact pair_link h j x
    · apply le_trans _ (show 1 ≤ 2 by decide)
      apply card_le_one.mpr
      have aux (E : Finset (I ⊕ V)) (he : E ∈ triples e W)
          (hx : Sum.inr x ∈ E) (hy : Sum.inr y ∈ E) :
          ∃ i, e i x y ∧ E = triple i x y := by
        obtain ⟨i,v,_,_,ev,rfl⟩ := at_point h he hx
        have n : y ≠ x := fun hyx => ne (by rw [hyx])
        simp [triple,n] at hy
        subst v
        exact ⟨i,ev,rfl⟩
      intro E he F hf
      obtain ⟨he,xe,ye⟩ := mem_filter.mp he
      obtain ⟨hf,xf,yf⟩ := mem_filter.mp hf
      obtain ⟨i,ei,rfl⟩ := aux E he xe ye
      obtain ⟨j,ej,rfl⟩ := aux F hf xf yf
      rw [h.uniq ei ej]

lemma factor_deg (e : I → V → V → Prop) (W : Finset V) (i : I) :
    deg (triples e W) (.inl i) = #(kept W (pairs e i) id) := by
  let f (E : Finset V) : Finset (I ⊕ V) := insert (.inl i) (E.image Sum.inr)
  have eq : ((triples e W).filter fun E => .inl i ∈ E) =
      (kept W (pairs e i) id).image f := by
    ext E
    constructor
    · intro he
      obtain ⟨he,hi⟩ := mem_filter.mp he
      obtain ⟨j,x,y,hx,hy,ey,rfl⟩ := tri_iff.mp he
      simp [triple] at hi
      subst j
      exact mem_image.mpr ⟨{x,y},mem_filter.mpr ⟨pair_iff.mpr ⟨x,y,ey,rfl⟩,
        by simp [hx,hy,insert_subset_iff]⟩,by simp [f,triple]⟩
    · intro he
      obtain ⟨A,ha,rfl⟩ := mem_image.mp he
      obtain ⟨hp,hw⟩ := mem_filter.mp ha
      obtain ⟨x,y,ey,rfl⟩ := pair_iff.mp hp
      simp [insert_subset_iff] at hw
      exact mem_filter.mpr ⟨tri_iff.mpr ⟨i,x,y,hw.1,hw.2,ey,by simp [f,triple]⟩,by simp [f]⟩
  refine (congrArg Finset.card eq).trans (card_image_of_injOn ?_)
  intro A _ B _ he
  ext x
  rw [← triple_pair A i,← triple_pair B i]
  change Sum.inr x ∈ f A ↔ Sum.inr x ∈ f B
  rw [he]

lemma point_deg (h : Factors e) (hx : x ∈ W) :
    deg (triples e W) (.inr x) = #(neigh e x ∩ W) := by
  let F := (triples e W).filter fun E => Sum.inr x ∈ E
  let Y := neigh e x ∩ W
  have ex (y : V) (hy : y ∈ Y) : ∃ i, e i x y :=
    (mem_filter.mp (mem_inter.mp hy).1).2
  by_cases hn : Nonempty I
  · choose! f hf using ex
    have eq : F = Y.image (fun y => triple (f y) x y) := by
      ext E
      constructor
      · intro he
        obtain ⟨i,y,_,hy,ey,rfl⟩ := at_point h (mem_filter.mp he).1 (mem_filter.mp he).2
        have yy : y ∈ Y := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,i,ey⟩,hy⟩
        exact mem_image.mpr ⟨y,yy,by rw [h.uniq ey (hf _ yy)]⟩
      · intro he
        obtain ⟨y,hy,rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨tri_iff.mpr ⟨f y,x,y,hx,(mem_inter.mp hy).2,hf _ hy,rfl⟩,
          by simp [triple]⟩
    change #F = #Y
    rw [eq,card_image_of_injOn]
    intro y hy z _ he
    have ne : y ≠ x := by rintro rfl; exact h.loop _ _ (hf _ hy)
    exact (triple_inj he).2.2.resolve_left ne
  · have a : F = ∅ := eq_empty_of_forall_notMem fun _ he =>
      hn ⟨(tri_iff.mp (mem_filter.mp he).1).choose⟩
    have b : Y = ∅ := eq_empty_of_forall_notMem fun _ hy => hn ⟨(ex _ hy).choose⟩
    change #F = #Y
    rw [a,b]; rfl

end Alspach
