import Conjectures.Sheehan.Rows

/-! # Initial tables, including all choices at a forget-star -/

namespace Sheehan.Cube
open Finset

lemma empty_rows (B : Finset X) : meaning [blank] = table ∅ B := by
  classical
  have eq : pieces (∅ : Edges X) = {∅} := by
    ext a
    simp only [mem_pieces,subset_empty,mem_singleton]
    exact ⟨And.left,fun h => ⟨h,by subst a; simp [Fits,deg]⟩⟩
  funext f
  simp [meaning,table,eq,blank_sig B]

lemma edge_rows {B : Finset X} {i j : X} (hi : i ∈ B) (hj : j ∈ B) :
    meaning [blank,link i j] = table {{i,j}} B := by
  classical
  let G : Edges X := {{i,j}}
  have eq : pieces G = {∅,G} := by
    ext a
    rw [mem_pieces,mem_insert,mem_singleton]
    have hdeg (x : X) : deg G x ≤ 1 :=
      (card_filter_le _ _).trans (by simp [G])
    constructor
    · rintro ⟨sub,_⟩
      rcases a.eq_empty_or_nonempty with h|⟨e,he⟩
      · exact .inl h
      right
      apply Subset.antisymm sub
      have hx : e = {i,j} := mem_singleton.mp (sub he)
      rw [show G = {e} from by rw [hx]]
      exact singleton_subset_iff.mpr he
    · rintro (rfl|rfl)
      · refine ⟨empty_subset _,fun x => ?_⟩
        have := hdeg x
        rw [show deg (∅ : Edges X) x = 0 by simp [deg]]
        omega
      exact ⟨Subset.rfl,fun x => by have := hdeg x; omega⟩
  funext f
  change _ = ∑ a ∈ pieces G, f (sig a B)
  rw [eq,sum_insert (by simp [G]),sum_singleton]
  simp [G,meaning,blank_sig B,link_sig hi hj]

/-- Endpoints of individual links may repeat across different edges;
the edges themselves must be distinct. -/
def endpoints (i j : X) (x : X) := if x = i ∨ x = j then 1 else 0

def fromEdges : List (X × X) → (X → ℕ) × Rows
  | [] => (0,[blank])
  | (i,j) :: l =>
    let t := fromEdges l
    let d := endpoints i j + t.1
    (d,cross d [blank,link i j] t.2)

lemma internal_done {B : Finset X} {G : Edges X} (h : LocalTo B G) :
    Done G B := fun _ hx => .inl (deg_zero.mpr (fun e he ex => hx (h e he ex)))

lemma enumerate {B : Finset X} {K : Edges X} (sk : Simple K) (localK : LocalTo B K) :
    ∃ l, (fromEdges l).1 = face K B ∧ meaning (fromEdges l).2 = table K B := by
  induction K using Finset.induction_on with
  | empty =>
    exact ⟨[],by funext x; simp [fromEdges,face,deg],empty_rows B⟩
  | insert e K he ih =>
    obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp (sk e (mem_insert_self ..))
    have l := localK.sub (subset_insert {i,j} K)
    obtain ⟨t,ht,mt⟩ := ih (fun a ha => sk a (mem_insert_of_mem ha)) l
    have li : {i,j} ⊆ B := localK _ (mem_insert_self ..)
    have hi := li (show i ∈ ({i,j} : Finset X) by simp)
    have hj := li (show j ∈ ({i,j} : Finset X) by simp)
    have hd : Disjoint ({{i,j}} : Edges X) K := disjoint_singleton_left.mpr he
    have union : ({{i,j}} : Edges X) ∪ K = insert {i,j} K := by simp
    have faceE : face ({{i,j}} : Edges X) B = endpoints i j := by
      funext x
      rw [face,deg,card_filter,sum_singleton]
      simp only [endpoints,mem_insert,mem_singleton]
      split_ifs <;> grind
    have sep : ∀ x ∉ B, deg ({{i,j}} : Edges X) x = 0 ∨ deg K x = 0 := by
      intro x hx
      right
      exact deg_zero.mpr fun e m z => hx (l e m z)
    refine ⟨(i,j) :: t,?_⟩
    have done : Done ({{i,j}} ∪ K) B := by rw [union]; exact internal_done localK
    rw [← union,face_union hd,table_union hd done sep]
    simp only [fromEdges,ht,cross_ok,edge_rows hi hj,mt,faceE,and_self]

end Sheehan.Cube
