import Conjectures.Alspach.Reserve
import Conjectures.Alspach.Sample

/-! Simultaneously balance all factor and vertex links on a sample
of exactly 2d vertices. The complement is also useful for large surplus. -/

open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {I V : Type*} [Fintype I] [Fintype V] {e : I → V → V → Prop}
    {W U : Finset V} {p : V → I} {t a b f : ℕ}


def pairs (e : I → V → V → Prop) (i : I) : Finset (Finset V) :=
  univ.filter fun E => ∃ x y, e i x y ∧ E = {x,y}

omit [Fintype I] in
lemma pair_iff {i : I} {E : Finset V} :
    E ∈ pairs e i ↔ ∃ x y, e i x y ∧ E = {x,y} := by simp [pairs]

omit [Fintype I] in
lemma Factors.two (h : Factors e) {i : I} {E : Finset V} (he : E ∈ pairs e i) :
    #E = 2 := by
  obtain ⟨x,y,ex,rfl⟩ := pair_iff.mp he
  have ne : x ≠ y := by rintro rfl; exact h.loop _ _ ex
  simp [ne]

omit [Fintype I] in
lemma Factors.inc (h : Factors e) (i : I) (x : V) :
    ((pairs e i).filter fun E => x ∈ E) =
      (univ.filter (e i x)).image (fun y => ({x,y} : Finset V)) := by
  ext E
  constructor
  · intro hx
    obtain ⟨he,hx⟩ := mem_filter.mp hx
    obtain ⟨v,w,ev,rfl⟩ := pair_iff.mp he
    rw [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,ev⟩,rfl⟩
    · exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h.sym ev⟩,pair_comm ..⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨pair_iff.mpr ⟨x,y,(mem_filter.mp hy).2,rfl⟩,by simp⟩

omit [Fintype I] in
lemma Factors.inc_card (h : Factors e) (i : I) (x : V) :
    #((pairs e i).filter fun E => x ∈ E) = 2 := by
  rw [h.inc,card_image_of_injOn,h.deg]
  intro y hy z _ eq
  have m : y ∈ ({x,z} : Finset V) := by
    change ({x,y} : Finset V) = {x,z} at eq
    rw [← eq]; simp
  rw [mem_insert,mem_singleton] at m
  exact m.resolve_left fun he => h.loop i x (he ▸ (mem_filter.mp hy).2)

omit [Fintype I] in
lemma Factors.card_pairs (h : Factors e) (i : I) : #(pairs e i) = Fintype.card V := by
  have c := count_flip (pairs e i) univ fun E x => x ∈ E
  have eq (E : Finset V) : (univ.filter fun x => x ∈ E) = E := by ext; simp
  simp only [eq,h.inc_card,sum_const,smul_eq_mul,card_univ] at c
  rw [sum_congr rfl (fun E he => h.two he),sum_const,smul_eq_mul] at c
  omega

omit [Fintype I] in
lemma Factors.reserve (h : Factors e) (i : I) (W : Finset V) :
    #(kept (univ \ W) (pairs e i) id) + 2 * #W =
      Fintype.card V + #(kept W (pairs e i) id) := by
  have c := count_flip (pairs e i) W (fun E x => x ∈ E)
  simp only [h.inc_card,sum_const,smul_eq_mul] at c
  have eq : ∀ E ∈ pairs e i,
      yes (id E ⊆ univ \ W) + (#(W.filter fun x => x ∈ E) : ℝ) =
        1 + yes (id E ⊆ W) := by
    intro E he
    obtain ⟨x,y,ex,rfl⟩ := pair_iff.mp he
    have ne : x ≠ y := by rintro rfl; exact h.loop _ _ ex
    rw [show (W.filter fun v => v ∈ ({x,y} : Finset V)) = ({x,y} : Finset V) ∩ W by
      ext; simp [and_comm]]
    by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;>
      norm_num [yes,insert_subset_iff,insert_inter_of_mem,insert_inter_of_notMem,hx,hy,ne]
  have s := sum_congr rfl eq
  rw [sum_add_distrib,sum_add_distrib,card_yes,card_yes,sum_const,nsmul_eq_mul,mul_one,
    h.card_pairs,← Nat.cast_sum,c,mul_comm (#W)] at s
  exact_mod_cast s

def neigh (e : I → V → V → Prop) (x : V) := univ.filter fun y => ∃ i, e i x y

lemma Factors.neigh_card (h : Factors e) (x : V) : #(neigh e x) = 2 * Fintype.card I := by
  have eq : neigh e x = univ.biUnion fun i => univ.filter (e i x) := by
    ext; simp [neigh]
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => univ.filter (e i x)) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ hi hj => ne (h.uniq (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  rw [eq,card_biUnion dis]
  simp [h.deg,mul_comm]

def tests (e : I → V → V → Prop) : I ⊕ V → Finset (Finset V)
  | .inl i => pairs e i
  | .inr x => (neigh e x).image fun y => {y}

def arity : I ⊕ V → ℕ
  | .inl _ => 2
  | .inr _ => 1

lemma Factors.tests_ok (h : Factors e) (i : I ⊕ V) : Test (tests e i) id univ (arity i) := by
  cases i with
  | inl i =>
    exact ⟨fun _ _ => subset_univ _,fun _ he => h.two he,le_rfl,fun x => (h.inc_card i x).le⟩
  | inr x =>
    refine ⟨fun _ _ => subset_univ _,?_,by norm_num [arity],?_⟩
    · intro E he
      obtain ⟨y,_,rfl⟩ := mem_image.mp he
      simp [arity]
    · intro y
      apply le_trans _ (show #({{y}} : Finset (Finset V)) ≤ 2 by simp)
      apply card_le_card
      intro E hy
      obtain ⟨he,hy⟩ := mem_filter.mp hy
      obtain ⟨z,_,rfl⟩ := mem_image.mp he
      simpa using congrArg (fun z : V => ({z} : Finset V)) (mem_singleton.mp hy).symm

lemma row_test (e : I → V → V → Prop) (W : Finset V) (x : V) :
    #(kept W (tests e (.inr x)) id) = #((neigh e x) ∩ W) := by
  have eq : kept W (tests e (.inr x)) id = ((neigh e x) ∩ W).image fun y => {y} := by
    ext E
    simp only [kept,tests,mem_filter,mem_image,mem_inter,id_eq]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,sub⟩
      exact ⟨y,⟨hy,singleton_subset_iff.mp sub⟩,rfl⟩
    · rintro ⟨y,⟨hy,yw⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,singleton_subset_iff.mpr yw⟩
  rw [eq,card_image_of_injOn (by intro x _ y _; simp)]

end Alspach
