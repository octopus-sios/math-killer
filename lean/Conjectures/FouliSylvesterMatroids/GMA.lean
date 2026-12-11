import Conjectures.FouliSylvesterMatroids.Key
import Conjectures.FouliSylvesterMatroids.Quadrics

namespace FouliSylvesterMatroids
noncomputable section
open MvPolynomial

theorem relation_mem (a b : Point) : relation a b ∈ quadrics := by
  by_cases h : relation a b = 0
  · simp [h]
  · exact Ideal.subset_span ⟨⟨relation a b,h,a,b,rfl⟩,rfl⟩

theorem quadratic_generators (g : Generator) : g.val.IsHomogeneous 2 := by
  obtain ⟨a,b,h⟩ := g.property.2
  have hh (i j : Point) : (var i * var j).IsHomogeneous 2 :=
    (isHomogeneous_X ℚ i).mul (isHomogeneous_X ℚ j)
  rw [h,relation]
  apply (hh _ _).sub
  unfold pairRep
  split
  · exact isHomogeneous_zero _ _ _
  · exact hh _ _

private abbrev QAlg := S ⧸ quadrics
private def res : S →ₐ[ℚ] QAlg := Ideal.Quotient.mkₐ ℚ quadrics

private theorem res_pair (a b) : res (var a * var b) = res (pairRep (through a b)) :=
  Ideal.Quotient.eq.mpr (relation_mem a b)

private theorem res_square (a) : res (var a * var a) = 0 := by
  simpa [through,pairRep] using res_pair a a

private theorem res_three (a b c) : res (var a * var b * var c) =
    if outside (through a b) c = 0 then 0 else res topMon := by
  have he := Ideal.Quotient.eq.mpr (cubic_mem_ideal (straighten a b c))
  change res _ = res _ at he
  split_ifs at * <;> simpa using he

private theorem extends_point : ∀ a : Point, ∃ b c : Point, outside (through a b) c ≠ 0 := by decide +kernel

private theorem top_killed (a : Point) : res topMon * res (var a) = 0 := by
  obtain ⟨b,c,h⟩ := extends_point a
  have e := res_three a b c
  rw [if_neg h] at e
  rw [← e, ← map_mul, show var a * var b * var c * var a = (var a * var a) * (var b * var c) by ring,
    map_mul,res_square,zero_mul]

private theorem res_four (a b c d : Point) : res (var a * var b * var c * var d) = 0 := by
  rw [map_mul,res_three]
  split <;> simp [top_killed]

private theorem mon_cons (a : Point) (l : List Point) :
    mon (↑(a::l) : Multiset Point) = var a * mon (↑l) := by
  exact (mon_add {a} (↑l)).trans (by rw [mon_point])

private theorem mon_two (a b : Point) : mon (↑[a,b] : Multiset Point) = var a * var b := by
  simp [mon_cons]

private theorem coordinate_mul_relation (m : Multiset Point) (a b : Point) :
    flatEvaluation M (mon m * relation a b) = 0 := by
  by_cases hab : a = b
  · subst b
    have hr : pairRep (through a a) = 0 := by simp [through,pairRep]
    rw [relation,hr,sub_zero,← mon_two,← mon_add]
    simp only [flatEvaluation,onMon_mon,flatValue,key_square]
  · obtain ⟨hn,hp,hr⟩ := ends_spec a b hab
    rw [relation,pairRep,if_neg hn,mul_sub,map_sub,← mon_two,← mon_two,← mon_add,← mon_add]
    simp only [flatEvaluation,onMon_mon,flatValue,key_move m hab hp hr.symm,sub_self]

private theorem forward {p : S} (hp : p ∈ quadrics) : flatEvaluation M p = 0 := by
  suffices h : ∀ q : S, flatEvaluation M (q*p) = 0 by simpa using h 1
  apply Submodule.span_induction (p := fun p _ => ∀ q : S, flatEvaluation M (q * p) = 0) _ _ _ _ hp
  · rintro _ ⟨g,rfl⟩ q
    obtain ⟨a,b,h⟩ := g.property.2
    change flatEvaluation M (q * g.val) = 0
    rw [h]
    apply poly_induction (P := fun q => flatEvaluation M (q * relation a b) = 0) _ _ q
    · intro r m; rw [smul_mul_assoc,map_smul,coordinate_mul_relation,smul_zero]
    · intro x y hx hy; simp [add_mul,hx,hy]
  · simp
  · intro x y _ _ hx hy q; simp [mul_add,hx,hy]
  · intro r x _ h q; change flatEvaluation M (q*(r*x)) = 0; rw [← mul_assoc]; exact h _

private def ptSection (F' : Set Point) : S := by
  classical exact if h : F'.Nonempty then var h.choose else 0

private theorem ptSection_atom (a : Point) : ptSection {a} = var a := by
  unfold ptSection
  split
  next h => rw [show h.choose = a from h.choose_spec]
  next h => exact (h ⟨a,rfl⟩).elim

private def lineSection (F' : Set Point) : S := by
  classical
  exact if h : ∃ a b : Point, a ≠ b ∧ M.closure {a,b} = F' then
    pairRep (through h.choose h.choose_spec.choose) else 0

private theorem lineSection_pair {a b : Point} (hab : a ≠ b) :
    lineSection (M.closure {a,b}) = pairRep (through a b) := by
  unfold lineSection
  split
  next h =>
    have hh := h.choose_spec.choose_spec
    rw [pair_eq_of_closure_eq hh.1 hab hh.2]
  next h => exact (h ⟨a,b,hab,rfl⟩).elim

private def sectionMon (f : FlatIndex) : S :=
  match f.1 with
  | 0 => 1
  | 1 => ptSection f.2
  | 2 => lineSection f.2
  | 3 => topMon
  | _ => 0

private def restore : (FlatIndex →₀ ℚ) →ₗ[ℚ] QAlg :=
  Finsupp.linearCombination ℚ (fun f => res (sectionMon f))

private theorem restore_mon (m : Multiset Point) :
    restore (flatValue M m) = res (mon m) := by
  induction m using Quotient.inductionOn with | _ l =>
  match l with
  | [] => simp [flatValue,key_nil,restore,sectionMon]
  | [a] => simp [flatValue,key_one,restore,sectionMon,ptSection_atom,mon_point]
  | [a,b] =>
    change restore (flatValue M (↑[a,b])) = res (mon (↑[a,b]))
    unfold flatValue
    rw [key_two,mon_two]
    by_cases h : a = b
    · subst b; simp [res_square]
    · simp [h,restore,sectionMon,lineSection_pair h,res_pair]
  | [c,a,b] =>
    change restore (flatValue M (↑[c,a,b])) = res (mon (↑[c,a,b]))
    unfold flatValue
    rw [key_three]
    have e : mon (↑[c,a,b] : Multiset Point) = var a * var b * var c := by simp [mon_cons]; ring
    rw [e,res_three]
    split_ifs <;> simp [restore,sectionMon]
  | a::b::c::d::l =>
    change restore (flatValue M (↑(a::b::c::d::l))) = res (mon (↑(a::b::c::d::l)))
    unfold flatValue
    rw [key_long _ (by simp)]
    have e : mon (↑(a::b::c::d::l) : Multiset Point) = var a * var b * var c * var d * mon (↑l) := by
      simp only [mon_cons]; ring
    simp [e,map_mul res _ (mon _),res_four]

private theorem restore_poly (p : S) : restore (flatEvaluation M p) = res p := by
  apply poly_induction (P := fun p => restore (flatEvaluation M p) = res p) _ _ p
  · intro q m; simp [flatEvaluation,restore_mon]
  · intro p q hp hq; simp [hp,hq]

/-- Equality of subspaces of the polynomial ring, *in every degree*.
Consequently the quotient by the straightening quadrics is precisely the
presentation by the point generators and the graded flat multiplication table. -/
theorem presentation_exact :
    quadrics.restrictScalars ℚ = LinearMap.ker (flatEvaluation M) := by
  ext p; constructor
  · exact fun hp => forward hp
  · intro hp
    have e := restore_poly p
    rw [LinearMap.mem_ker.mp hp,map_zero] at e
    exact (Ideal.Quotient.eq_zero_iff_mem).mp e.symm

end
end FouliSylvesterMatroids
