import Conjectures.YiboGaoWeylConvexBalance.HeapWords

namespace YiboGaoWeylConvexBalance.Diagram

/-! Projecting words to a detached component. Lift the component's
presentation to the ambient group. Replacing the projected word by
a shorter one would shorten the original. Replacing it by two reduced
words and deleting the other labels from their commutations gives
a commutation sequence for the component. -/

open CoxeterSystem Cuts

variable {B D W : Type} [Group W] {M : CoxeterMatrix B} {N : CoxeterMatrix D}

structure Projection (M : CoxeterMatrix B) (N : CoxeterMatrix D) where
  e : D → B
  p : B → Option D
  some_iff : ∀ i j, p i = some j ↔ i = e j
  entries : ∀ i j, M (e i) (e j) = N i j
  apart : ∀ i, p i = none → ∀ j, M i (e j) = 2

namespace Projection

variable (f : Projection M N)

lemma on_image (j : D) : f.p (f.e j) = some j := (f.some_iff _ _).mpr rfl

lemma project_moves {a b : List B} (h : Commutations M a b) :
    Commutations N (a.filterMap f.p) (b.filterMap f.p) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ g k => exact .trans g k
  | cons i _ ih =>
    cases e : f.p i with
    | none => simpa [e] using ih
    | some j => simpa [e] using Commutations.cons j ih
  | swap i j a h =>
    cases u : f.p i with
    | none => cases v : f.p j <;> simp [u,v] <;> exact .refl _
    | some x =>
      cases v : f.p j with
      | none => simp [u,v]; exact .refl _
      | some y =>
        rw [(f.some_iff _ _).mp u,(f.some_iff _ _).mp v,f.entries] at h
        simpa [u,v] using Commutations.swap x y (a.filterMap f.p) h

variable (cs : CoxeterSystem M W)

lemma slide_out {i : B} (h : f.p i = none) (c : List D) :
    cs.simple i * cs.wordProd (c.map f.e) = cs.wordProd (c.map f.e) * cs.simple i := by
  induction c with
  | nil => simp
  | cons j a ih =>
    rw [List.map_cons,wordProd_cons,← mul_assoc,commute_simple cs (f.apart i h j),
      mul_assoc,ih,mul_assoc]

lemma separate (a : List B) :
    ∃ b : List B, b.filterMap f.p = [] ∧ a.length = (a.filterMap f.p).length + b.length ∧
      cs.wordProd a = cs.wordProd ((a.filterMap f.p).map f.e ++ b) := by
  induction a with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons i a ih =>
    obtain ⟨b,hb,le,w⟩ := ih
    cases e : f.p i with
    | none =>
      refine ⟨i::b,by simp [e,hb],by simp [e,le,Nat.add_assoc],?_⟩
      rw [wordProd_append] at w
      simp only [List.filterMap_cons,e,wordProd_cons,w,wordProd_append]
      rw [← mul_assoc,f.slide_out cs e,mul_assoc]
    | some j =>
      refine ⟨b,hb,by simp [e,le]; omega,?_⟩
      simp only [List.filterMap_cons,e,List.map_cons,List.cons_append,wordProd_cons,w]
      exact congrArg (fun z => cs.simple z * _) (f.some_iff _ _ |>.mp e)

lemma project_back (a : List D) : (a.map f.e).filterMap f.p = a := by
  induction a <;> simp_all [on_image]

lemma lift_word {V : Type} [Group V] (sys : CoxeterSystem N V) {a b : List D}
    (h : sys.wordProd a = sys.wordProd b) :
    cs.wordProd (a.map f.e) = cs.wordProd (b.map f.e) := by
  let g (i : D) := cs.simple (f.e i)
  have hg : N.IsLiftable g := fun i j => by
    rw [← f.entries]; exact cs.simple_mul_simple_pow _ _
  let F := sys.lift ⟨g,hg⟩
  have act (c : List D) : cs.wordProd (c.map f.e) = F (sys.wordProd c) := by
    induction c with
    | nil => simp
    | cons i c ih =>
      have l : F (sys.simple i) = cs.simple (f.e i) := sys.lift_apply_simple hg i
      rw [List.map_cons,wordProd_cons,wordProd_cons,map_mul,l,ih]
  rw [act,act,h]

theorem factor {V : Type} [Group V] (sys : CoxeterSystem N V) {a : List B}
    (ra : cs.IsReduced a) (fc : FullyCommutative cs (cs.wordProd a)) :
    sys.IsReduced (a.filterMap f.p) ∧
    FullyCommutative sys (sys.wordProd (a.filterMap f.p)) := by
  obtain ⟨b,hb,le,w⟩ := f.separate cs a
  let z := a.filterMap f.p
  let ext (t : List D) := t.map f.e ++ b
  have same (t : List D) (h : sys.wordProd t = sys.wordProd z) :
      cs.wordProd (ext t) = cs.wordProd a := by
    unfold ext
    rw [w,wordProd_append,wordProd_append,f.lift_word cs sys h]
  have rz : sys.IsReduced z := by
    obtain ⟨u,ru,hu⟩ := sys.exists_isReduced (sys.wordProd z)
    have l := cs.length_wordProd_le (ext u)
    rw [same _ hu.symm,ra.eq] at l
    simp only [ext,List.length_append,List.length_map] at l
    exact (sys.length_wordProd_le z).antisymm (by
      change a.length = z.length + b.length at le
      rw [hu,ru.eq]
      omega)
  have good (t : List D) (r : sys.IsReduced t) (h : sys.wordProd t = sys.wordProd z) :
      cs.IsReduced (ext t) := by
    change a.length = z.length + b.length at le
    rw [CoxeterSystem.IsReduced,same _ h,ra.eq,le,← rz.eq,← h,r.eq]
    simp [ext]
  refine ⟨rz,fun i j ri rj hi hj => ?_⟩
  have seq := f.project_moves (fc _ _ (good i ri hi) (good j rj hj) (same i hi) (same j hj))
  simpa only [ext,List.filterMap_append,hb,project_back,List.append_nil] using seq

end Projection

end YiboGaoWeylConvexBalance.Diagram
