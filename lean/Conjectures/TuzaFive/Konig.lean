import Conjectures.TuzaFive.Hub

/-! ## König via Hall with deficiency -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

/-- Hall with deficiency, in endpoint-map form. -/
theorem deficient {E : Type*} [DecidableEq E] (D : Finset E) (l r : E → V) :
    ∃ M ⊆ D, Mat l r M ∧ ∃ Q : Finset V, #Q ≤ #M ∧
      ∀ e ∈ D, l e ∈ Q ∨ r e ∈ Q := by
  classical
  let L := D.image l
  let N := fun i => (row l D i).image r
  let score := fun S : Finset V => (#S : ℤ) - #(S.biUnion N)
  obtain ⟨A,hA,hmax⟩ := exists_max_image L.powerset score ⟨∅,by simp⟩
  have sub := mem_powerset.mp hA
  let B := A.biUnion N
  let d := #A - #B
  let X := (univ : Finset (Fin d)).image (Sum.inr : Fin d → V ⊕ Fin d)
  let Y := fun i => (N i).image (Sum.inl : V → V ⊕ Fin d)
  have size : #X = d := by unfold X; rw [card_image_of_injective _ (by intro i j;simp)];simp
  have hall : ∀ U ⊆ L, #U ≤ #(U.biUnion (fun i => Y i ∪ X)) := by
    intro U u
    by_cases hn : U.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp hn]
    have s := hmax U (mem_powerset.mpr u)
    change (#U : ℤ) - #(U.biUnion N) ≤ (#A : ℤ) - #B at s
    let W := (U.biUnion N).image (Sum.inl : V → V ⊕ Fin d)
    have cardW : #W = #(U.biUnion N) := card_image_of_injective _ (by intro i j;simp)
    have dj : Disjoint W X := by simp [disjoint_left,W,X]
    have k : W ∪ X ⊆ U.biUnion (fun i => Y i ∪ X) := by
      apply union_subset
      · intro x hx
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        obtain ⟨i,p,q⟩ := mem_biUnion.mp hz
        exact mem_biUnion.mpr ⟨i,p,mem_union_left _ (mem_image_of_mem _ q)⟩
      intro x hx
      exact mem_biUnion.mpr ⟨_,hn.choose_spec,mem_union_right _ hx⟩
    have := card_le_card k
    rw [card_union_of_disjoint dj,cardW,size] at this
    unfold d at this;omega
  by_cases hn : D.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,by simp,by simp [Mat],∅,by simp,by simp⟩
  let : Nonempty (V ⊕ Fin d) := ⟨Sum.inl (l hn.choose)⟩
  obtain ⟨f,inj,hf⟩ := sdr hall
  let I := L.filter (fun i => f i ∈ Y i)
  have il : I ⊆ L := filter_subset _ _
  have small : #(L \ I) ≤ d := by
    rw [← size]
    apply card_le_card_of_injOn f
    · intro i p
      obtain ⟨a,b⟩ := mem_sdiff.mp p
      exact (mem_union.mp (hf i a)).resolve_left (fun k => b (mem_filter.mpr ⟨a,k⟩))
    exact inj.mono (show (↑(L \ I) : Set V) ⊆ ↑L from fun _ p => (mem_sdiff.mp p).1)
  have ex (i : ↥I) : ∃ e ∈ D, l e = i ∧ f i = Sum.inl (r e) := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp (mem_filter.mp i.property).2
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact ⟨_,(mem_row.mp he).1,(mem_row.mp he).2,eq.symm⟩
  choose g gd gl gr using ex
  have gi : Function.Injective g := fun i j h =>
    Subtype.ext ((gl i).symm.trans ((congrArg l h).trans (gl j)))
  refine ⟨univ.image g, image_subset_iff.mpr (fun i _ => gd i),⟨?_,?_⟩,(L \ A) ∪ B,?_,?_⟩
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rw [gl,gl]
    exact fun h => congrArg g (Subtype.ext h)
  · intro a ha b hb eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact congrArg g (Subtype.ext (inj (il i.property) (il j.property)
      ((gr i).trans ((congrArg Sum.inl eq).trans (gr j).symm))))
  · rw [card_image_of_injective _ gi,card_univ,Fintype.card_coe]
    have s := hmax ∅ (by simp)
    change ((#(∅ : Finset V) : ℤ) - #((∅ : Finset V).biUnion N)) ≤ (#A : ℤ) - #B at s
    simp at s
    have := card_union_le (L \ A) B
    have := card_sdiff_add_card_eq_card il
    have := card_sdiff_add_card_eq_card sub
    unfold d at small; omega
  intro e he
  by_cases a : l e ∈ A
  · exact .inr (mem_union_right _ (mem_biUnion.mpr ⟨_,a,
      mem_image_of_mem _ (mem_row.mpr ⟨he,rfl⟩)⟩))
  exact .inl (mem_union_left _ (mem_sdiff.mpr ⟨mem_image_of_mem _ he,a⟩))

def Matching (D : Ed V) := ∀ i j k, s(i,j) ∈ D → s(i,k) ∈ D → j = k

def VC (D : Ed V) (Q : Finset V) := ∀ i j, s(i,j) ∈ D → i ∈ Q ∨ j ∈ Q

theorem konig (b : Two D) : ∃ M ⊆ D, Matching M ∧ ∃ Q, #Q ≤ #M ∧ VC D Q := by
  obtain ⟨l,r,he,sep⟩ := b.orient
  obtain ⟨M,sub,h,Q,n,t⟩ := deficient D l r
  refine ⟨_,sub,?_,Q,n,?_⟩
  · intro i j k a c
    have u := Sym2.eq_iff.mp (he _ (sub a))
    have v := Sym2.eq_iff.mp (he _ (sub c))
    have := sep _ (sub a) _ (sub c)
    have := sep _ (sub c) _ (sub a)
    have shared : l s(i,j) = l s(i,k) ∨ r s(i,j) = r s(i,k) := by grind only
    exact Sym2.congr_right.mp (shared.elim (h.1 a c) (h.2 a c))
  intro i j e
  have := Sym2.eq_iff.mp (he _ e);have := t _ e
  grind only

theorem Matching.le (h : Matching F) (sub : F ⊆ D) {Q} (k : VC D Q) : #F ≤ #Q := by
  have ss : F ⊆ Q.biUnion (hub F) := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      rcases k _ _ (sub he) with v|v
      · exact mem_biUnion.mpr ⟨_,v,hub_iff.mpr ⟨he,.inl rfl⟩⟩
      exact mem_biUnion.mpr ⟨_,v,hub_iff.mpr ⟨he,.inr rfl⟩⟩
  have small (i) (_ : i ∈ Q) : #(hub F i) ≤ 1 := by
    rw [hub_card,q]
    exact card_le_one.mpr (fun _ a _ b => h _ _ _ (mem_nb.mp a) (mem_nb.mp b))
  simpa using (card_le_card ss).trans (card_biUnion_le_card_mul _ _ _ small)

end
end TuzaFive
