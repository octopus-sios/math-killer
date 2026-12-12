import Conjectures.KashimaOzekiKtreeOddColoring.FiveSeeds
import Mathlib.Logic.Equiv.Fintype

namespace KashimaOzekiKtreeOddColoring.Check.Five

theorem pick_three (i j l : Fin 5) (a : i ≠ j) (b : i ≠ l) (c : j ≠ l) :
    ∃ p : Sym 5, p 0 = i ∧ p 1 = j ∧ p 2 = l := by
  let f : Fin 3 → Fin 5 := fun t => ⟨t,by omega⟩
  let g : Fin 3 → Fin 5 := fun t => if t = 0 then i else if t = 1 then j else l
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g
    (fun _ _ h => Fin.ext (congrArg (@Fin.val 5) h)) (by
      intro x y he
      simp only [g] at he
      split_ifs at he <;> first | contradiction | omega)
  exact ⟨p,hp 0,hp 1,hp 2⟩

def light := expand 5 L
def tri (X Y Z : Words) := branch 5
    (prod (band 5 0 X) (prod (band 5 1 Y) (band 5 2 Z)))

def triTest (X Y : Words) := light.all fun Z => wins 5 0 (tri X Y Z)
def triples := ∀ X ∈ light, Every (triTest X) light

theorem oriented (h : triples) {x y z : Words} (hx : x ∈ light) (hy : y ∈ light)
    (hz : z ∈ light) (i j l : Fin 5) (a : i ≠ j) (b : i ≠ l) (c : j ≠ l) :
    Fits 5 D (branch 5 (prod (band 5 i x) (prod (band 5 j y) (band 5 l z)))) := by
  have stable : Stable 5 light := stable_all (by decide) (by decide +kernel : symmetric 5 L)
  obtain ⟨p,pi,pj,pl⟩ := pick_three i j l a b c
  obtain ⟨x',hx',rx⟩ := stable p.symm x hx
  obtain ⟨y',hy',ry⟩ := stable p.symm y hy
  obtain ⟨z',hz',rz⟩ := stable p.symm z hz
  have good : Fits 5 D (tri x' y' z') := by
    apply hit_ok (ids := []) hd
    exact Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mp (h x' hx' y' hy') _ hz'))
  have H := good.rot ds p (((rx.2.band (by decide) 0).prod
    ((ry.2.band (by decide) 1).prod (rz.2.band (by decide) 2))).branch (by decide))
  simpa only [Equiv.symm_symm,pi,pj,pl] using H

def corners : List ℕ → Words
  | [] => [0]
  | i::I => prod [0,delta 5 i] (corners I)

def many := (List.range 5).sublists.all fun I =>
  decide (I.length < 4) || clearAll 5 6 (corners I)

theorem shift {I : List ℕ} {F : ℕ → Words} (h : I.Sublist (List.range 5))
    (hf : ∀ i ∈ I, active 5 (F i)) : Translates (stack 5 F I) (corners I) := by
  induction I with
  | nil => exact Translates.refl
  | cons i I ih =>
    have hi := band_active (hf i (by simp))
      (List.mem_range.mp (h.subset List.mem_cons_self))
    exact hi.prod (ih ((List.sublist_cons_self _ _).trans h)
      (fun j hj => hf j (List.mem_cons_of_mem _ hj)))

theorem complete (pair : AllPairs 5 D A A) (single : Satisfies 5 D A)
    (fanTest : ∀ S ∈ A, S ∉ light → TestsThree 5 S)
    (htri : triples) (hmany : many)
    (F : Fin 5 → Words) (hF : ∀ i, F i ∈ D)
    (baseCase : Fits 5 D (branch 5 [0])) :
    Fits 5 D (branch 5 (atBag 5 F)) := by
  rw [← stack_comb]
  let f := fun i => if h : i < 5 then F ⟨i,h⟩ else ([0] : Words)
  let I := (List.range 5).filter (fun i => f i != [0])
  have sub : I.Sublist (List.range 5) := List.filter_sublist
  have mem (i) (hi : i ∈ I) : f i ∈ A := by
    obtain ⟨hi,ne⟩ := List.mem_filter.mp hi
    have := List.mem_range.mp hi
    simp [f,this] at ne ⊢
    exact (List.mem_cons.mp (hF ⟨i,this⟩)).resolve_left ne
  change Fits 5 D (branch 5 (stack 5 f I))
  have acti (i) (hi : i ∈ I) := List.all_eq_true.mp act5 _ (mem i hi)
  by_cases lng : 4 ≤ I.length
  · have t := List.all_eq_true.mp hmany I (List.mem_sublists.mpr sub)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at t
    exact ((clear_ok (t.resolve_left (by omega))).trans (shift sub acti)).branchFits (by decide) hd
  have bd (i) (hi : i ∈ I) := List.mem_range.mp (sub.subset hi)
  have ss (s) (e : I = s) : Fits 5 D (branch 5 (stack 5 f s)) := by
    have nd := List.nodup_range.sublist sub
    rw [e] at nd lng mem acti bd sub
    rcases s with _|⟨i,_|⟨j,_|⟨l,_|⟨w,J⟩⟩⟩⟩
    · exact baseCase
    · exact (single _ (mem _ List.mem_cons_self) _ (bd _ List.mem_cons_self)).of_branch zero_prod_sub
    · simp at nd
      have h := pair ⟨i,bd i (by simp)⟩ ⟨j,bd j (by simp)⟩ (fun e => nd (congrArg Fin.val e))
        _ (mem i (by simp)) _ (mem j (by simp))
      exact h.of_branch (prod_mono zero_prod_sub)
    · by_cases lg : ∀ t ∈ [i,j,l], f t ∈ light
      · simp at nd
        have h := oriented htri (lg i (by simp)) (lg j (by simp)) (lg l (by simp))
          ⟨i,bd i (by simp)⟩ ⟨j,bd j (by simp)⟩ ⟨l,bd l (by simp)⟩
          (fun e => nd.1.1 (congrArg Fin.val e)) (fun e => nd.1.2 (congrArg Fin.val e))
          (fun e => nd.2 (congrArg Fin.val e))
        exact h.of_branch (prod_mono (prod_mono zero_prod_sub))
      push Not at lg
      obtain ⟨t,ht,hn⟩ := lg
      exact (fan sub acti (by simp) ht (fanTest _ (mem _ ht) hn)).branchFits (by decide) hd
    · simp at lng
  exact ss I rfl


/-- Only use the full three-way test when neither of the two translations
is already enough on the chosen face. -/
def tripleTest (S : Words) (i : ℕ) :=
  (List.range 5).all fun j => (List.range 5).all fun l =>
    i == j || i == l || j == l || At 5 j S || At 5 l S ||
    clearAll 5 6 (prod (band 5 i S) (prod [0,delta 5 j] [0,delta 5 l]))

theorem tripleTest_ok {S : Words} (h : Every (tripleTest S) (List.range 5)) : TestsThree 5 S := by
  intro i j l hi hj hl ij il jl
  have t := List.all_eq_true.mp (List.all_eq_true.mp (h i (List.mem_range.mpr hi))
    _ (List.mem_range.mpr hj)) _ (List.mem_range.mpr hl)
  simp only [Bool.or_eq_true,beq_iff_eq,ij,il,jl,false_or] at t
  rcases t with (t|t)|t
  · exact use_pivot geo5 t hi hj hl ij il jl
  · intro b
    obtain ⟨x,hx,hb⟩ := use_pivot geo5 t hi hl hj il ij jl.symm b
    exact ⟨x,prod_mono prod_comm_sub hx,hb⟩
  exact clear_ok t

theorem fan_test (verified : Every (fun r : Seed => sweep 5 r.2) ([r4,r7] ++ H))
    (f5 : TestsThree 5 r5.2) (f6 : TestsThree 5 r6.2) :
    ∀ S ∈ A, S ∉ light → TestsThree 5 S := by
  intro s hs hl
  change s ∈ expand 5 ((L ++ M) ++ H) at hs
  rw [expand_append,expand_append] at hs
  have h : s ∈ expand 5 (M ++ H) := by
    rw [expand_append]
    simp only [List.mem_append] at hs ⊢
    exact hs.elim (fun h => Or.inl (h.resolve_left hl)) Or.inr
  obtain ⟨r,hr,p,g⟩ := expand_mem (by decide : 5 ≤ 5) h
  apply g.1.fans (by decide) geom
  rcases List.mem_append.mp hr with hr|hr
  · simp only [M,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact sweep_ok geo5 (verified _ (List.mem_cons_self (a := r4)))
    · exact sweep_ok geo5 (verified r7 (by simp))
    · exact f5
    · exact f6
  exact sweep_ok geo5 (verified _ (List.mem_append.mpr (.inr hr)))

theorem kill_test (verified : Every (fun r : Seed => kills 5 r.2) R)
    (merge : Merges 5 D (expand 5 G) (expand 5 G)) : Merges 5 D A A := by
  have h (s) (hs : s ∈ expand 5 R) (t) (ht : t ∈ A) : Fits 5 D (prod s t) := by
    obtain ⟨r,hr,p,g⟩ := expand_mem (by decide : 5 ≤ 5) hs
    have act := List.all_eq_true.mp act5 _ ht
    simp only [active,Bool.and_eq_true] at act
    exact ((g.1.kills geom (verified r hr)).trans
      (Translates.refl.prod (spread_ok act.1.2))).fits hd
  have su (s) (hs : s ∈ A) : s ∈ expand 5 G ∨ s ∈ expand 5 R := by
    simpa only [A,Z,H,G,expand_append,List.mem_append,or_assoc] using hs
  intro s hs t ht
  rcases su s hs with hx|hx
  · rcases su t ht with hy|hy
    · exact merge s hx t hy
    exact (h t hy s hs).swap
  exact h s hx t ht

theorem join_pair (weak : Cross 5 D [] W) (pinned : Cross 5 D W H) : AllPairs 5 D A A := by
  intro i j ij s hs t ht
  change s ∈ expand 5 (W ++ H) at hs
  change t ∈ expand 5 (W ++ H) at ht
  rw [expand_append] at hs ht
  rcases List.mem_append.mp hs with hx|hx
  · rcases List.mem_append.mp ht with hy|hy
    · exact weak i j ij s hx t (List.mem_append.mpr (.inr hy))
    exact branch_swap (pinned j i ij.symm t hy s (List.mem_append.mpr (.inl hx)))
  exact pinned i j ij s hx t ht


set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem kills_rest : Every (fun r : Seed => kills 5 r.2) R := by
  apply Every.all
  decide +kernel

theorem fan_rest : Every (fun r : Seed => sweep 5 r.2) ([r4,r7] ++ H) := by
  iterate 4
    apply Every.take 3
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem test5 : TestsThree 5 r5.2 := by
  apply tripleTest_ok
  iterate 4
    apply Every.take 1
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem test6 : TestsThree 5 r6.2 := by
  apply tripleTest_ok
  iterate 4
    apply Every.take 1
    · as_aux_lemma => decide +kernel
  apply Every.all
  as_aux_lemma => decide +kernel

theorem four_or_more : many := by unfold many; decide +kernel

theorem light_triples : triples := by
  intro X hx
  have he : light = [light[0]!, light[1]!, light[2]!, light[3]!, light[4]!, light[5]!] := by
    decide +kernel
  rw [he] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
    (iterate 5
      apply Every.take 1
      · as_aux_lemma => decide +kernel
     apply Every.all
     as_aux_lemma => decide +kernel)

end KashimaOzekiKtreeOddColoring.Check.Five
