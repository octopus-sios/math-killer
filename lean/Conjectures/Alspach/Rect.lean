import Conjectures.Alspach.Read

/-! Initial rectangle size and reserve completion. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {I V : Type*} [Fintype I] [Fintype V] {e : I → V → V → Prop} {W : Finset V}
    {i : I} {x y : V} {E : Finset (I ⊕ V)}

local instance (priority := 2000) : DecidableEq (I ⊕ V) := Classical.typeDecidableEq _

lemma rect_count (h : Factors e) (U : Finset V) (Y : Finset I) :
    #U * #Y ≤ #(rect (triples e W) U Y) + 2 * #(univ \ W) * #Y := by
  let G (i : I) := (pairs e i).filter fun E => ∃ x ∈ U, x ∈ E
  let D (i : I) := kept W (G i) id
  have large (i : I) : #U ≤ #(D i) + 2 * #(univ \ W) := by
    have low : #U ≤ #(G i) := by
      have c := count_flip U (G i) fun x E => x ∈ E
      have l : #U * 2 ≤ ∑ x ∈ U, #((G i).filter fun E => x ∈ E) := by
        refine count_lower fun x hx => (h.inc_card i x).symm.le.trans (card_le_card ?_)
        intro E he
        obtain ⟨he,hx'⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,x,hx,hx'⟩,hx'⟩
      have u : ∑ E ∈ G i, #(U.filter fun x => x ∈ E) ≤ #(G i)*2 :=
        count_bound fun E he => (card_le_card (fun x hx => (mem_filter.mp hx).2 :
          (U.filter fun x => x ∈ E) ⊆ E)).trans (h.two (mem_filter.mp he).1).le
      omega
    let B (x : V) := (pairs e i).filter fun E => x ∈ E
    have sub : G i ⊆ D i ∪ (univ \ W).biUnion B := by
      intro E he
      by_cases good : E ⊆ W
      · exact mem_union_left _ (mem_filter.mpr ⟨he,good⟩)
      obtain ⟨x,hx,xw⟩ := not_subset.mp good
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,xw⟩,
        mem_filter.mpr ⟨(mem_filter.mp he).1,hx⟩⟩)
    have c := (card_le_card sub).trans (card_union_le _ _)
    have := card_biUnion_le_card_mul (univ \ W) B 2 fun x _ => (h.inc_card i x).le
    omega
  let enc (i : I) (E : Finset V) : Finset (I ⊕ V) := insert (.inl i) (E.image Sum.inr)
  let Z (i : I) := (D i).image (enc i)
  have size (i : I) : #(Z i) = #(D i) := by
    refine card_image_of_injOn ?_
    intro A _ B _ he
    ext x
    rw [← triple_pair A i,← triple_pair B i]
    change Sum.inr x ∈ enc i A ↔ Sum.inr x ∈ enc i B
    rw [he]
  have dis : (↑Y : Set I).PairwiseDisjoint Z := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro E hi hj
    obtain ⟨F,_,rfl⟩ := mem_image.mp hi
    obtain ⟨A,_,eq⟩ := mem_image.mp hj
    have : Sum.inl i ∈ enc j A := by rw [eq]; simp [enc]
    simp [enc,ne] at this
  have sub : Y.biUnion Z ⊆ rect (triples e W) U Y := by
    intro E he
    obtain ⟨i,iy,hi⟩ := mem_biUnion.mp he
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hi
    obtain ⟨hg,hw⟩ := mem_filter.mp hF
    obtain ⟨hp,x,xu,xf⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨?_,x,xu,i,iy,(triple_pair F i x).mpr xf,by simp [enc]⟩
    obtain ⟨u,v,ev,rfl⟩ := pair_iff.mp hp
    simp [insert_subset_iff] at hw
    exact tri_iff.mpr ⟨i,u,v,hw.1,hw.2,ev,by simp [enc,triple]⟩
  have c := card_le_card sub
  rw [card_biUnion dis] at c
  simp only [size] at c
  have l := sum_le_sum (s := Y) (fun i _ => large i)
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at l
  linarith

omit [Fintype I] in
lemma spare (h : Factors e) (i : I) (B T : Finset V)
    (large : 2*#T < #(kept B (pairs e i) id)) :
    ∃ x ∈ B \ T, ∃ y ∈ B \ T, e i x y := by
  let F (x : V) := ((pairs e i).filter fun E => x ∈ E)
  have c := card_biUnion_le_card_mul T F 2 fun x _ => (h.inc_card i x).le
  obtain ⟨E,he,n⟩ := exists_mem_notMem_of_card_lt_card
    (show #(T.biUnion F) < #(kept B (pairs e i) id) by omega)
  obtain ⟨ep,eb⟩ := mem_filter.mp he
  have sub : E ⊆ B \ T := fun x hx => mem_sdiff.mpr ⟨eb hx,
    fun xt => n (mem_biUnion.mpr ⟨x,xt,mem_filter.mpr ⟨ep,hx⟩⟩)⟩
  obtain ⟨x,y,ey,rfl⟩ := pair_iff.mp ep
  exact ⟨x,sub (by simp),y,sub (by simp),ey⟩

lemma fill (h : Factors e) {B : Finset V} {p : V → I} (bw : B ⊆ W) (m : Active e B p)
    (enough : ∀ i, 4*(Fintype.card I - #(B.image p)) ≤ #(kept (univ \ W) (pairs e i) id)) :
    Rainbow e := by
  have q : Pack e (univ \ B.image p) (univ \ W) := by
    refine greedy (fun i _ T _ ct => spare h i _ _ ?_) p
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at ct
    have := enough i
    omega
  have r := q.union m.complete (sdiff_disjoint.mono_right bw)
  rw [sdiff_union_of_subset (subset_univ _)] at r
  exact (r.mono (subset_univ _)).rainbow

def smallSets (V : Type*) [Fintype V] (b : ℕ) :=
  univ.filter fun A : Finset V => #A ≤ b

def seeds (I V : Type*) [Fintype I] [Fintype V] (b : ℕ) :=
  smallSets V b ×ˢ (smallSets I b ×ˢ smallSets V b)

def family (e : I → V → V → Prop) (W : Finset V) (t : Finset V × Finset I × Finset V) :=
  rect (triples e W) (t.2.1.biUnion (cols e t.1)) (t.2.2.biUnion (rows e t.1))

lemma read_rect (D : Finset (Finset (I ⊕ V))) (sub : D ⊆ triples e W)
    (U : Finset V) (Y : Finset I) :
    D ∩ rect (triples e W) U Y = rect D U Y := by
  ext E
  simp only [mem_inter,rect,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩

end Alspach
