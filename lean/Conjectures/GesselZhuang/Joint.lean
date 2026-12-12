import Conjectures.GesselZhuang.Labels

/-!
# Two simultaneous signed labelings as a matrix

A fixed row is read in its sign order on values; a fixed column in its
sign order on positions. A cell of unlike signs can occur at most once.
In the reverse construction, distinguish all occurrences temporarily and
sort them in two orders. The tie breakers agree within each repeated cell.
-/

namespace GesselZhuang.Joint
open Finset
noncomputable section

variable {m r s n : ℕ}

def dir (b : Bool) (x : Fin n) : Fin n := if b then x.rev else x

@[simp] theorem dir_inj (b : Bool) {x y : Fin n} : dir b x = dir b y ↔ x = y := by
  cases b <;> simp [dir]

theorem dir_lt (b : Bool) {x y : Fin n} :
    dir b x < dir b y ↔ if b then y < x else x < y := by
  cases b <;> simp [dir]

/-- Sort by letter, breaking ties according to the letter's sign. -/
def Valid (f : Word r) (p : Perm m) (x : Fin (m+1) → Fin r) : Prop :=
  StrictMono (fun i => toLex (x i, dir (f (x i)) (p i)))

abbrev Lab (f : Word r) (p : Perm m) := {x // Valid f p x}
abbrev Pair (m : ℕ) (f : Word r) (g : Word s) := Σ p : Perm m, Lab f p × Lab g p.symm

variable {f : Word r} {g : Word s} {p : Perm m} {x : Fin (m+1) → Fin r}

theorem cmp (h : Valid f p x) {i j : Fin (m+1)} :
    i < j ↔ x i < x j ∨ x i = x j ∧ dir (f (x i)) (p i) < dir (f (x i)) (p j) := by
  rw [← h.lt_iff_lt, Prod.Lex.lt_iff]
  change x i < x j ∨ x i = x j ∧ dir (f (x i)) (p i) < dir (f (x j)) (p j) ↔ _
  by_cases e : x i = x j <;> simp [e]

theorem tied (h : Valid f p x) {i j : Fin (m+1)} (e : x i = x j) :
    i < j ↔ dir (f (x i)) (p i) < dir (f (x i)) (p j) := by
  rw [cmp h]
  simp [e]

theorem distinct (h : Valid f p x) {i j : Fin (m+1)} (e : x i ≠ x j) :
    i < j ↔ x i < x j := by rw [cmp h]; simp [e]

abbrev Cell (r s : ℕ) := Fin r × Fin s

def cell (P : Pair m f g) (i : Fin (m+1)) : Cell r s := (P.2.1.val i, P.2.2.val (P.1 i))

def mult {α : Type} [DecidableEq α] (c : Fin n → α) (a : α) : ℕ :=
  Fintype.card {i // c i = a}

def Allowed (f : Word r) (g : Word s) (M : Cell r s → ℕ) : Prop :=
  ∀ c, f c.1 ≠ g c.2 → M c ≤ 1

abbrev Mat (n : ℕ) (f : Word r) (g : Word s) :=
  {M : Cell r s → ℕ // (∑ c, M c) = n ∧ Allowed f g M}

theorem mass {α : Type} [Fintype α] [DecidableEq α] (c : Fin n → α) :
    ∑ a, mult c a = n := by
  simpa [mult, Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv c)

private theorem ycmp (P : Pair m f g) {i j : Fin (m+1)}
    (e : (cell P i).2 ≠ (cell P j).2) :
    P.1 i < P.1 j ↔ (cell P i).2 < (cell P j).2 :=
  distinct P.2.2.property (i := P.1 i) (j := P.1 j) e

private theorem ytie (P : Pair m f g) {i j : Fin (m+1)}
    (e : (cell P i).2 = (cell P j).2) :
    P.1 i < P.1 j ↔ dir (g (cell P i).2) i < dir (g (cell P i).2) j := by
  have h := tied P.2.2.property (i := P.1 i) (j := P.1 j) e
  simpa [cell] using h

private theorem xtie (P : Pair m f g) {i j : Fin (m+1)}
    (e : (cell P i).1 = (cell P j).1) :
    i < j ↔ dir (f (cell P i).1) (P.1 i) < dir (f (cell P i).1) (P.1 j) :=
  tied P.2.1.property (i := i) (j := j) e

private theorem nodup (P : Pair m f g) {c : Cell r s} (hne : f c.1 ≠ g c.2)
    {i j : Fin (m+1)} (hi : cell P i = c) (hj : cell P j = c) : ¬ i < j := by
  intro hij
  have hi' := xtie P (congrArg Prod.fst (hi.trans hj.symm))
  have hj' := ytie P (congrArg Prod.snd (hi.trans hj.symm))
  rw [hi, dir_lt] at hi' hj'
  cases ea : f c.1 <;> cases eb : g c.2 <;> simp [ea, eb, hij, not_lt_of_ge hij.le] at hi' hj' hne
  · exact (not_lt_of_ge hj') hi'
  · exact (not_lt_of_ge hj'.le) hi'

theorem allowed (P : Pair m f g) : Allowed f g (mult (cell P)) := by
  intro c hne
  apply Fintype.card_le_one_iff_subsingleton.mpr
  exact ⟨fun i j => Subtype.ext (le_antisymm (not_lt.mp (nodup P hne j.property i.property))
    (not_lt.mp (nodup P hne i.property j.property)))⟩

def table (P : Pair m f g) : Mat (m+1) f g :=
  ⟨mult (cell P), mass _, allowed P⟩

/-- Fiberwise matching in position order. -/
private theorem match_cells {α : Type} [DecidableEq α] {a b : Fin n → α}
    (h : mult a = mult b) : ∃ e : Equiv.Perm (Fin n),
      (∀ i, b (e i) = a i) ∧ (∀ i j, a i = a j → i < j → e i < e j) := by
  let iso (c : α) : {i // a i = c} ≃o {i // b i = c} :=
    (Fintype.orderIsoFinOfCardEq _ (rfl : Fintype.card {i // a i = c} = mult a c)).symm.trans
      (Fintype.orderIsoFinOfCardEq _ (show Fintype.card {i // b i = c} = mult a c from
        congrFun h.symm c))
  let e := Equiv.ofFiberEquiv (fun c => (iso c).toEquiv)
  have he (i : Fin n) (c : α) (hc : a i = c) : e i = (iso c ⟨i,hc⟩).val := by
    subst c
    rfl
  refine ⟨e, fun i => (iso (a i) ⟨i,rfl⟩).property, ?_⟩
  intro i j hc hij
  rw [he i _ rfl, he j _ hc.symm]
  exact (iso _).strictMono (show (⟨i,rfl⟩ : {k // a k = a i}) < ⟨j,hc.symm⟩ from hij)

private theorem pos_eq (P Q : Pair m f g) (e : Equiv.Perm (Fin (m+1)))
    (he : ∀ i, cell Q (e i) = cell P i)
    (ht : ∀ i j, cell P i = cell P j → i < j → e i < e j) :
    e = 1 := by
  apply (Equiv.Perm.monotone_iff _).mp
  suffices StrictMono e from this.monotone
  intro i j hij
  by_cases hx : (cell P i).1 = (cell P j).1
  · by_cases hy : (cell P i).2 = (cell P j).2
    · exact ht i j (Prod.ext hx hy) hij
    have hu := (xtie P hx).mp hij
    have hq : (cell Q (e i)).1 = (cell Q (e j)).1 := by rw [he, he, hx]
    have hn : (cell Q (e i)).2 ≠ (cell Q (e j)).2 := by rw [he,he]; exact hy
    rw [xtie Q hq, he, dir_lt, ycmp Q hn, ycmp Q (Ne.symm hn), he, he]
    rw [dir_lt, ycmp P hy, ycmp P (Ne.symm hy)] at hu
    exact hu
  · have hn : (cell Q (e i)).1 ≠ (cell Q (e j)).1 := by rw [he,he]; exact hx
    have hl : (cell P i).1 < (cell P j).1 :=
      (distinct P.2.1.property (i := i) (j := j) hx).mp hij
    apply (distinct Q.2.1.property (i := e i) (j := e j) hn).mpr
    change (cell Q (e i)).1 < (cell Q (e j)).1
    rwa [he, he]

private theorem perm_eq (P Q : Pair m f g) (he : cell P = cell Q) : P.1 = Q.1 := by
  let e := P.1.symm.trans Q.1
  have h : StrictMono e := by
    intro i j hij
    obtain ⟨i, rfl⟩ := P.1.surjective i
    obtain ⟨j, rfl⟩ := P.1.surjective j
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    by_cases h : (cell P i).2 = (cell P j).2
    · have hq := h
      rw [he] at hq
      rwa [ytie P h, he, ← ytie Q hq] at hij
    · have hq := h
      rw [he] at hq
      rwa [ycmp P h, he, ← ycmp Q hq] at hij
  have hid := (Equiv.Perm.monotone_iff e).mp h.monotone
  exact Equiv.ext (fun i => by simpa [e] using (DFunLike.congr_fun hid (P.1 i)).symm)

theorem table_injective : Function.Injective (table (m := m) (f := f) (g := g)) := by
  intro P Q h
  have hc := congrArg Subtype.val h
  simp only [table] at hc
  obtain ⟨e, he, ht⟩ := match_cells (a := cell P) (b := cell Q) hc
  have hcell : cell P = cell Q := by
    rw [pos_eq P Q e he ht] at he
    exact funext (fun i => (he i).symm)
  have hp := perm_eq P Q hcell
  rcases P with ⟨p,x,y⟩
  rcases Q with ⟨q,u,v⟩
  change p = q at hp
  subst q
  have hx : x = u := Subtype.ext (funext fun i => congrArg Prod.fst (congrFun hcell i))
  have hy : y = v := by
    apply Subtype.ext
    funext j
    obtain ⟨i,rfl⟩ := p.surjective j
    exact congrArg Prod.snd (congrFun hcell i)
  rw [hx,hy]

private theorem realize {α : Type} [Fintype α] [DecidableEq α] (M : α → ℕ)
    (h : ∑ c, M c = n) : ∃ a : Fin n → α, mult a = M := by
  let e : (Σ c, Fin (M c)) ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using h)
  let a := fun i => (e.symm i).1
  refine ⟨a, ?_⟩
  funext c
  let u : Fin (M c) → {i // a i = c} :=
    fun j => ⟨e ⟨c,j⟩, by simp [a]⟩
  have hi : Function.Injective u := by
    intro i j he
    have hh : (Sigma.mk c i : Σ c, Fin (M c)) = Sigma.mk c j :=
      e.injective (congrArg Subtype.val he)
    simpa using hh
  have hs : Function.Surjective u := by
    rintro ⟨i, hi⟩
    obtain ⟨⟨d,j⟩,rfl⟩ := e.surjective i
    simp [a] at hi
    subst d
    exact ⟨j,rfl⟩
  simpa [mult] using (Fintype.card_congr (Equiv.ofBijective u ⟨hi,hs⟩)).symm

/-- Two lexicographic keys, (row, signed column, signed index)
and (column, signed row, index). -/
private theorem arrange (a : Fin n → Fin r) (b : Fin n → Fin s)
    (f : Word r) (t : Fin n → Bool)
    (hi : ∀ i j, a i = a j → b i = b j → t i = t j) :
    ∃ e : Equiv.Perm (Fin n), ∀ i j, e i < e j ↔ a i < a j ∨ a i = a j ∧
        (dir (f (a i)) (b i) < dir (f (a i)) (b j) ∨
        b i = b j ∧ dir (t i) i < dir (t j) j) := by
  let k := fun i => toLex (a i, toLex (dir (f (a i)) (b i), dir (t i) i))
  refine ⟨(Tuple.sort k).symm, ?_⟩
  intro i j
  have hs := Tuple.monotone_sort k
  have hk : Function.Injective k := by
    intro x y he
    have h₁ : a x = a y := congrArg (fun z => (ofLex z).1) he
    have h₂ : dir (f (a x)) (b x) = dir (f (a y)) (b y) :=
      congrArg (fun z => (ofLex (ofLex z).2).1) he
    have h₃ : dir (t x) x = dir (t y) y :=
      congrArg (fun z => (ofLex (ofLex z).2).2) he
    rw [h₁, dir_inj] at h₂
    rwa [hi x y h₁ h₂, dir_inj] at h₃
  have hm := hs.strictMono_of_injective (hk.comp (Tuple.sort k).injective)
  rw [← hm.lt_iff_lt]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  by_cases h : a i = a j <;> simp [k, Prod.Lex.lt_iff, h]

private theorem valid_order (a : Fin (m+1) → Fin r) (h v : Perm m)
    (ho : ∀ i j, h i < h j → a i < a j ∨
      a i = a j ∧ dir (f (a i)) (v i) < dir (f (a i)) (v j)) :
    Valid f (h.symm.trans v) (a ∘ h.symm) := by
  intro i j hij
  obtain ⟨i, rfl⟩ := h.surjective i
  obtain ⟨j, rfl⟩ := h.surjective j
  rw [Prod.Lex.lt_iff]
  rcases ho i j hij with ha | ⟨ha,hb⟩
  · left
    simpa using ha
  · right
    simpa [ha] using hb

private theorem from_word (c : Fin (m+1) → Cell r s)
    (ok : Allowed f g (mult c)) :
    ∃ P : Pair m f g, mult (cell P) = mult c := by
  let a := fun i => (c i).1
  let b := fun i => (c i).2
  obtain ⟨h,hh⟩ := arrange a b f (f ∘ a) (by intro i j e _; simp [e])
  obtain ⟨v,hv⟩ := arrange b a g (fun _ => false) (by simp)
  have th : Valid f (h.symm.trans v) (a ∘ h.symm) := by
    apply valid_order
    intro i j hij
    rcases (hh i j).mp hij with ha | ⟨ha,hb⟩
    · exact Or.inl ha
    right
    refine ⟨ha, ?_⟩
    rw [dir_lt]
    rcases hb with hlt | ⟨hb,hij'⟩
    · rw [dir_lt] at hlt
      cases he : f (a i) <;> simp [he] at hlt ⊢
      · exact (hv i j).mpr (Or.inl hlt)
      · exact (hv j i).mpr (Or.inl hlt)
    · simp only [Function.comp_apply, ← ha, dir_lt] at hij'
      cases he : f (a i) <;> simp [he] at hij' ⊢
      · exact (hv i j).mpr (Or.inr ⟨hb, Or.inr ⟨ha, by simpa [dir] using hij'⟩⟩)
      · exact (hv j i).mpr (Or.inr ⟨hb.symm, Or.inr ⟨ha.symm, by simpa [dir] using hij'⟩⟩)
  have tv : Valid g (v.symm.trans h) (b ∘ v.symm) := by
    apply valid_order
    intro i j hij
    rcases (hv i j).mp hij with hb | ⟨hb,ha⟩
    · exact Or.inl hb
    right
    refine ⟨hb, ?_⟩
    rw [dir_lt]
    rcases ha with hlt | ⟨ha,hij'⟩
    · rw [dir_lt] at hlt
      cases he : g (b i) <;> simp [he] at hlt ⊢
      · exact (hh i j).mpr (Or.inl hlt)
      · exact (hh j i).mpr (Or.inl hlt)
    · have hne : i ≠ j := fun e => hij.ne (congrArg v e)
      have same : f (a i) = g (b i) := by
        by_contra hn
        have hsub := Fintype.card_le_one_iff_subsingleton.mp (ok (c i) hn)
        have eq : c j = c i := Prod.ext ha.symm hb.symm
        exact hne (congrArg Subtype.val
          (hsub.elim (⟨i,rfl⟩ : {k // c k = c i}) ⟨j,eq⟩))
      rw [← same]
      simp [dir] at hij'
      cases he : f (a i)
      · exact (hh i j).mpr (Or.inr ⟨ha, Or.inr ⟨hb, by simpa [← ha, he, dir] using hij'⟩⟩)
      · exact (hh j i).mpr (Or.inr ⟨ha.symm, Or.inr ⟨hb.symm, by simpa [← ha, he, dir] using hij'⟩⟩)
  let P : Pair m f g := ⟨h.symm.trans v, ⟨_, th⟩, ⟨_, tv⟩⟩
  have he (i) : cell P (h i) = c i := by
    simp [cell, P, a, b]
  refine ⟨P, ?_⟩
  funext u
  exact Fintype.card_congr (Equiv.subtypeEquiv h
    (p := fun i => c i = u) (q := fun i => cell P i = u) (fun i => by rw [he])).symm

theorem table_surjective : Function.Surjective (table (m := m) (f := f) (g := g)) := by
  intro M
  obtain ⟨a,ha⟩ := realize M.val M.property.1
  obtain ⟨P,hP⟩ := from_word a (f := f) (g := g) (by rw [ha]; exact M.property.2)
  exact ⟨P, Subtype.ext (hP.trans ha)⟩

def correspondence (m : ℕ) (f : Word r) (g : Word s) :
    Pair m f g ≃ Mat (m+1) f g :=
  Equiv.ofBijective table ⟨table_injective, table_surjective⟩

end
end GesselZhuang.Joint
