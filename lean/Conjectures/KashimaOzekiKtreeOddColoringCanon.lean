import Conjectures.KashimaOzekiKtreeOddColoringRelabel

namespace KashimaOzekiKtreeOddColoring.Check

/-! Tests for ordered orbits. On the first factor we need only test
one seed; its unused slots can then be permuted freely as well. -/

variable {k m i j : ℕ} {S T : Words} {X Y : Seeds} {D A : Menu}

def normal (m i j : ℕ) :=
  (i == 0 || decide (m ≤ i)) && (j == 0 || (i == 0 && j == 1) || decide (m ≤ j))

theorem normalize (hk : k ≤ 5) (hr : rigid k m S) (i j : Fin k) (ij : i ≠ j) :
    ∃ (a b : Fin k) (p : Sym k), normal m a b ∧ Same p S S ∧ p a = i ∧ p b = j := by
  let z : Fin k := ⟨0,by omega⟩
  let u : Fin k := ⟨1,by omega⟩
  by_cases hi : i.val < m
  · let q := Equiv.swap z i
    have rr := swap_rigid hk hr z i (by simp [z]; omega) hi
    let l := q.symm j
    have ql : q l = j := q.apply_symm_apply _
    have qz : q z = i := Equiv.swap_apply_left ..
    have nl : l ≠ z := fun e => ij (qz.symm.trans ((congrArg q e).symm.trans ql))
    by_cases hl : l.val < m
    · have h1 : 1 < m := by
        have : l.val ≠ 0 := fun e => nl (Fin.ext e)
        omega
      have h := swap_rigid hk hr u l h1 hl
      refine ⟨z,u,_,by simp [normal,z,u],h.trans rr,?_,?_⟩
      · change q (Equiv.swap u l z) = i
        rw [Equiv.swap_apply_of_ne_of_ne (by simp [u,z]) nl.symm]; exact qz
      · change q (Equiv.swap u l u) = j
        rw [Equiv.swap_apply_left]; exact ql
    exact ⟨z,l,q,by simp [normal,z,le_of_not_gt hl],rr,qz,ql⟩
  by_cases hj : j.val < m
  · have ne : i ≠ z := by intro e; rw [e] at hi; simp [z] at hi; omega
    refine ⟨i,z,_,by simp [normal,le_of_not_gt hi,z],swap_rigid hk hr z j (by simp [z]; omega) hj,?_,?_⟩
    · exact Equiv.swap_apply_of_ne_of_ne ne ij
    simp
  exact ⟨i,j,_,by simp [normal,le_of_not_gt hi,le_of_not_gt hj],Same.id,rfl,rfl⟩

def goodPair (k i j : ℕ) (D : Menu) (s t : Words) :=
  Fits k D (branch k (prod (band k i s) (band k j t)))

theorem goodPair.rot {p : Sym k} {s t : Words} (hk : k ≤ 5) (ds : Stable k D)
    {i j : Fin k} (h : goodPair k i j D S T) (g : Rot p S s) (r : Rot p T t) :
    goodPair k (p i) (p j) D s t :=
  Fits.rot h ds p (((g.band hk _).prod (r.band hk _)).branch hk)

def Against (k : ℕ) (D : Menu) (r : Seed) (Y : Menu) :=
  ∀ i j : Fin k, i ≠ j → normal r.1 i j → ∀ t ∈ Y, goodPair k i j D r.2 t

theorem Against.full (hk : k ≤ 5) (ds : Stable k D) (ys : Stable k A)
    {r : Seed} (hr : rigid k r.1 r.2) (h : Against k D r A) :
    AllPairs k D (expand k [r]) A := by
  refine allPairs_seed hk ds ys ?_
  intro i j ij s hs t ht
  simp at hs; subst s
  obtain ⟨a,b,p,n,g,rfl,rfl⟩ := normalize hk hr i j ij
  obtain ⟨v,hv,gv⟩ := ys p.symm t ht
  exact goodPair.rot hk ds (i := a) (j := b)
    (h _ _ (fun e => ij (congrArg p e)) n _ hv) g.1 gv.2

theorem AllPairs.sym {B : Menu} (h : AllPairs k D A B) : AllPairs k D B A :=
  fun i j ne _ hs _ ht => branch_swap (h j i ne.symm _ ht _ hs)

theorem AllPairs.append {B C : Menu} (h : AllPairs k D A B) (t : AllPairs k D A C) :
    AllPairs k D A (B ++ C) := by
  intro i j ne s hs v hv
  exact (List.mem_append.mp hv).elim (h _ _ ne _ hs _) (t _ _ ne _ hs _)

theorem AllPairs.glue {B : Menu} (h : AllPairs k D A (A ++ B)) (t : AllPairs k D B B) :
    AllPairs k D (A ++ B) (A ++ B) := by
  intro i j ne s hs v hv
  rcases List.mem_append.mp hs with ha|hb
  · exact h _ _ ne _ ha _ hv
  rcases List.mem_append.mp hv with h'|h'
  · exact h.sym _ _ ne _ hs _ h'
  exact t _ _ ne _ hb _ h'

theorem expand_append : expand k (X ++ Y) = expand k X ++ expand k Y := by simp [expand]
theorem expand_cons {r} : expand k (r::X) = expand k [r] ++ expand k X := by simp [expand]

/-- Short lists of possible replacement indices are only search hints. -/
def hit (k : ℕ) (D : Menu) (ids : List ℕ) (X : Words) :=
  wins k 0 X || ids.any fun i => match D[i]? with
    | none => false
    | some Y => simulates k X Y

theorem hit_ok {ids} (hd : [0] ∈ D) (h : hit k D ids S) : Fits k D S := by
  simp only [hit,Bool.or_eq_true] at h
  rcases h with h|h
  · refine ⟨_,hd,?_⟩
    rintro b ⟨_,⟨t,ht,rfl⟩,hb⟩
    rw [List.mem_singleton.mp ht] at hb
    exact wins_ok h hb
  obtain ⟨i,_,h⟩ := List.any_eq_true.mp h
  split at h
  · contradiction
  next Y he =>
    exact ⟨Y,List.mem_of_getElem? he,sim_ok h⟩

def duel (k : ℕ) (D : Menu) (r : Seed) (sh : Menu)
    (ids : List ℕ) (i j : ℕ) (t : Words) : Bool :=
  ((!sh.isEmpty) && twoExits k i sh[i]! (band k j t)) ||
    hit k D ids (branch k (prod (band k i r.2) (band k j t)))

def verifyPair (k : ℕ) (D : Menu) (r : Seed) (sh : Menu) (ids : List ℕ)
    (i j : ℕ) (Y : Menu) := Y.all (duel k D r sh ids i j)

theorem duel_ok {r : Seed} {sh : Menu} {ids}
    (hk : k ≤ 5) (hd : [0] ∈ D) (ha : sh.isEmpty || armed k (r.2,sh))
    (hi : i < k) (h : duel k D r sh ids i j T) : goodPair k i j D r.2 T := by
  simp only [duel,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at h
  rcases h with ⟨e,g⟩|h
  · simp only [e,Bool.false_or] at ha
    exact exits_ok hk hi hd (List.all_eq_true.mp ha _ (List.mem_range.mpr hi)) g
  exact hit_ok hd h

def trials (k : ℕ) (D : Menu) (r : Seed) (sh : Menu) (ids : List ℕ) (Y : Menu) :=
  (List.range k).all fun i => (List.range k).all fun j => i == j ||
    !(normal r.1 i j) || verifyPair k D r sh ids i j Y

theorem trials_ok {r : Seed} {sh : Menu} {ids}
    (hk : k ≤ 5) (hd : [0] ∈ D) (ha : sh.isEmpty || armed k (r.2,sh))
    (h : trials k D r sh ids A) : Against k D r A := by
  intro i j ne n t ht
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))
    _ (List.mem_range.mpr j.isLt)
  simp only [beq_iff_eq,Fin.val_inj,ne,n,Bool.not_true,Bool.or_eq_true,false_or,
    Bool.false_eq_true] at hh
  exact duel_ok hk hd ha i.isLt (List.all_eq_true.mp hh _ ht)


/-- A proof by blocks, allowing consecutive kernel reductions to use independent
memory. -/
def Every {α : Type} (f : α → Bool) (x : List α) := ∀ a ∈ x, f a = true
theorem Every.take {α : Type} {f : α → Bool} {x : List α} (n : ℕ)
    (l : (x.take n).all f) (r : Every f (x.drop n)) : Every f x := by
  intro a ha
  rw [← List.take_append_drop n x, List.mem_append] at ha
  exact ha.elim (List.all_eq_true.mp l _) (r _)
theorem Every.all {α : Type} {f : α → Bool} {x : List α}
    (l : x.all f) : Every f x := List.all_eq_true.mp l

def laneTrials (k : ℕ) (D : Menu) (r : Seed) (sh : Menu) (ids : List ℕ) (t : Words) :=
  (List.range k).all fun i => (List.range k).all fun j => i == j ||
    !(normal r.1 i j) || duel k D r sh ids i j t

theorem directed {r : Seed} {sh : Menu} {ids}
    (hk : k ≤ 5) (hd : [0] ∈ D) (ha : sh.isEmpty || armed k (r.2,sh))
    (h : Every (laneTrials k D r sh ids) A) : Against k D r A := by
  intro i j ne n t ht
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (h t ht) _ (List.mem_range.mpr i.isLt))
    _ (List.mem_range.mpr j.isLt)
  simp only [beq_iff_eq,Fin.val_inj,ne,n,Bool.not_true,Bool.or_eq_true,false_or,
    Bool.false_eq_true] at hh
  exact duel_ok hk hd ha i.isLt hh

/-- Pair comparisons on the diagonal and above it; symmetry covers the rest. -/
def Cross (k : ℕ) (D : Menu) (W X : Seeds) : Prop :=
  AllPairs k D (expand k X) (expand k W ++ expand k X)

theorem cross_nil : Cross k D X [] := by
  intro i j ij s hs; simp [expand] at hs

theorem cross_cons {r : Seed} (hk : k ≤ 5) (ds : Stable k D)
    (sx : symmetric k ((r::X) ++ Y))
    (a : Against k D r (expand k ((r::X) ++ Y))) (b : Cross k D Y X) :
    Cross k D Y (r::X) := by
  have hr : rigid k r.1 r.2 := List.all_eq_true.mp sx r (by simp)
  have f := a.full hk ds (stable_all hk sx) hr
  rw [expand_append,expand_cons (X := X)] at f
  unfold Cross at *
  rw [expand_cons]
  intro i j ij s hs t ht
  rcases List.mem_append.mp hs with hu|hv
  · exact f _ _ ij _ hu _ (by simpa only [List.mem_append,or_comm] using ht)
  simp only [List.mem_append] at ht
  rcases ht with ht|ht|ht
  · exact b _ _ ij _ hv _ (List.mem_append.mpr (.inl ht))
  · exact branch_swap (f _ _ ij.symm _ ht _ (by simp [hv]))
  exact b _ _ ij _ hv _ (List.mem_append.mpr (.inr ht))

def topTest (k : ℕ) (D : Menu) (r : Seed) (ids : List ℕ) (t : Words) :=
  hit k D ids (prod r.2 t)
theorem merge_empty : Merges k D (expand k []) (expand k []) := by
  intro s hs; simp [expand] at hs
theorem merge_cons {r : Seed} {ids} (hk : k ≤ 5) (hd : [0] ∈ D)
    (ds : Stable k D) (sx : symmetric k (r::X))
    (h : Every (topTest k D r ids) (expand k (r::X)))
    (b : Merges k D (expand k X) (expand k X)) :
    Merges k D (expand k (r::X)) (expand k (r::X)) := by
  have a : Merges k D (expand k [r]) (expand k (r::X)) := by
    refine merge_seed hk ds (stable_all hk sx) ?_
    intro u hu t ht
    simp at hu; subst u
    exact hit_ok hd (h t ht)
  rw [expand_cons (X := X)] at a ⊢
  intro s hs t ht
  rcases List.mem_append.mp hs with hs|hs
  · exact a _ hs _ ht
  rcases List.mem_append.mp ht with ht|ht
  · exact (a _ ht _ (List.mem_append.mpr (.inr hs))).swap
  exact b _ hs _ ht

def soloTest (k : ℕ) (D : Menu) (r : Seed) (ids : List ℕ) :=
  (List.range k).all fun i => hit k D ids (branch k (band k i r.2))
theorem solo_empty : Satisfies k D (expand k []) := by
  intro s hs; simp [expand] at hs
theorem solo_cons {r : Seed} {ids} (hk : k ≤ 5) (hd : [0] ∈ D) (ds : Stable k D)
    (h : soloTest k D r ids) (b : Satisfies k D (expand k X)) :
    Satisfies k D (expand k (r::X)) := by
  rw [expand_cons]
  have a : Satisfies k D (expand k [r]) := by
    refine one_seed hk ds ?_
    intro u hu i hi
    simp at hu; subst u
    exact hit_ok hd (List.all_eq_true.mp h _ (List.mem_range.mpr hi))
  intro s hs
  exact (List.mem_append.mp hs).elim (a _) (b _)

end KashimaOzekiKtreeOddColoring.Check

