import Conjectures.FiveRegular.Bumps

/-! Prune the remaining doubles by the bad-pair table. In particular
two further nonzero offsets would also have to pass the simultaneous
three-choice test. -/

namespace FiveRegular.Voltage.Quinary

open Cyclic (Vert Edge)

def candidates : List (Dbl × F) := ([1,2,3,4,5,6,7] : List Dbl).flatMap
  (fun i => units.map (fun k => (i,k)))

def live (x : X) (g d : F) :=
  Can x g && Can (eleven x d) g

def options (x : X) (g d : F) : List (Dbl × F) :=
  if d = 0 then [] else candidates.filter fun z =>
    live (bump x z.1 z.2) g d

def statuses (x : X) : List (F × F) :=
  (([0,-1] : List F).flatMap fun g => ([0,1,2] : List F).map fun d => (g,d)).filter
    (fun p => live x p.1 p.2)

set_option synthInstance.maxSize 30000 in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem sparse : ∀ x ∈ holes, ∀ p ∈ statuses x,
    ∀ a ∈ options x p.1 p.2, ∀ b ∈ options x p.1 p.2,
    a.1 ≠ b.1 → allowed (bump (bump x a.1 a.2) b.1 b.2) ≠ true := by
  decide +kernel

theorem Test.live {g : F} {s : Edge → F} (h : Test g s) :
    Quinary.live (signature s) g (diff s 0) = true := by
  have H := (h.swap 0).bad.2
  rw [bump_eq] at H
  exact Bool.and_eq_true_iff.mpr ⟨h.bad.2,H⟩

theorem Test.option {g : F} {s : Edge → F} (h : Test g s) (hf : focus s)
    (i : Dbl) (hi : i ≠ 0) (hn : diff s i ≠ 0) :
    (i,diff s i) ∈ options (signature s) g (diff s 0) := by
  have nz : diff s 0 ≠ 0 := by
    intro he
    exact hn (sub_eq_zero.mpr (hf (sub_eq_zero.mp he) i))
  have H := (h.swap i).live
  rw [bump_eq,unchanged hi] at H
  rw [options,ite_eq_right nz,List.mem_filter]
  exact ⟨(show ∀ j k, j ≠ 0 → k ≠ 0 → (j,k) ∈ candidates by decide +kernel) i _ hi hn,H⟩

theorem Test.both {g : F} {s : Edge → F} (h : Test g s) (i j : Dbl) (hne : i ≠ j) :
    allowed (bump (bump (signature s) i (diff s i)) j (diff s j)) = true := by
  have H := allows (((h.swap i).swap j).bad.1)
  rwa [bump_eq,bump_eq,unchanged hne] at H

structure Profile where
  x : X
  g : F
  d : F
  i : Dbl
  k : F

def offset (p : Profile) (j : Dbl) : F :=
  if j = 0 then p.d else if j = p.i then p.k else 0

def profiles (x : X) : List Profile := (statuses x).flatMap fun p =>
  ((0,0) :: options x p.1 p.2).map fun z => ⟨x,p.1,p.2,z.1,z.2⟩

theorem chooseProfile (s : Edge → F) (hs : Lost s) (hn : Normal s) :
    ∃ p ∈ profiles (signature s), p.x = signature s ∧ p.g = s 20 - s 10 ∧
      ∀ j, diff s j = offset p j := by
  obtain ⟨hf,ha,hg,hd⟩ := hn
  let g := s 20 - s 10
  have ht : Test g s := ⟨hs.2,ha,rfl,hg⟩
  let d := diff s 0
  let x := signature s
  have he : x ∈ holes := bad_mem ht.bad.1
  have hp : (g,d) ∈ statuses x := by
    rw [statuses,List.mem_filter]
    refine ⟨List.mem_flatMap.mpr ⟨g,by simpa [g] using hg,?_⟩,ht.live⟩
    exact List.mem_map.mpr ⟨d,by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact hd,rfl⟩
  have mk (i : Dbl) (k : F) (h : (i,k) ∈ (0,0) :: options x g d) :
      Profile.mk x g d i k ∈ profiles x :=
    List.mem_flatMap.mpr ⟨(g,d),hp,List.mem_map.mpr ⟨(i,k),h,rfl⟩⟩
  by_cases z : ∀ i, i ≠ 0 → diff s i = 0
  · refine ⟨_,mk 0 0 (by simp),rfl,rfl,fun j => ?_⟩
    by_cases hj : j = 0
    · subst j; rfl
    · simp [offset,hj,z j hj]
  rw [not_forall] at z
  obtain ⟨i,hi⟩ := z
  have ni : i ≠ 0 := fun h => hi (fun ne => (ne h).elim)
  have no : diff s i ≠ 0 := fun h => hi (fun _ => h)
  have ho := ht.option hf i ni no
  refine ⟨_,mk i _ (List.mem_cons_of_mem _ ho),rfl,rfl,fun j => ?_⟩
  by_cases hj : j = 0
  · subst j; rfl
  by_cases hj' : j = i
  · simp [offset,ni,hj']
  simp only [offset,hj,hj',↓reduceIte]
  by_contra h
  exact sparse x he _ hp _ ho _ (ht.option hf j hj h) (Ne.symm hj') (ht.both i j (Ne.symm hj'))

end FiveRegular.Voltage.Quinary
