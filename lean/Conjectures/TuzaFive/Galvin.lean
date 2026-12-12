import Conjectures.TuzaConjecture
import Mathlib.Combinatorics.Hall.Finite

/-!
## Bipartite list edge coloring

Edges are arbitrary labels with two endpoint maps. We prove the matching,
ordinary coloring and stable-kernel ingredients here, including when some
color classes are empty.
-/

open Finset
set_option linter.unusedSectionVars false
namespace TuzaFive
variable {E V C : Type*} [DecidableEq E] [DecidableEq V] [DecidableEq C]

theorem sdr [Nonempty C] {D : Finset E} {L : E → Finset C}
    (h : ∀ S ⊆ D, #S ≤ #(S.biUnion L)) :
    ∃ f : E → C, Set.InjOn f D ∧ ∀ x ∈ D, f x ∈ L x := by
  classical
  have ht : ∀ S : Finset ↥D, #S ≤ #(S.biUnion (fun x => L x)) := by
    intro S
    have hh := h (S.image Subtype.val) (by simp [image_subset_iff])
    rwa [card_image_of_injective _ Subtype.val_injective, image_biUnion] at hh
  obtain ⟨f, hf, he⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp ht
  refine ⟨fun x => if h : x ∈ D then f ⟨x,h⟩ else Classical.arbitrary _, ?_, ?_⟩
  · intro x hx y hy
    simp only [mem_coe] at hx hy
    simp [hx, hy, hf.eq_iff]
  · intro x hx
    simpa [hx] using he ⟨x,hx⟩

def row (l : E → V) (D : Finset E) (x : V) := D.filter (fun e => l e = x)
@[simp] theorem mem_row {l : E → V} {D : Finset E} {x : V} {e : E} :
    e ∈ row l D x ↔ e ∈ D ∧ l e = x := mem_filter

def Bdd (l : E → V) (D : Finset E) (d : ℕ) := ∀ x, #(row l D x) ≤ d
def Mat (l r : E → V) (D : Finset E) := Set.InjOn l D ∧ Set.InjOn r D

variable {l r : E → V} {D : Finset E} {d : ℕ}

theorem row_mono {A : Finset E} (h : A ⊆ D) (l : E → V) (x : V) :
    row l A x ⊆ row l D x := filter_subset_filter _ h

theorem Bdd.mono (h : Bdd l D d) {A : Finset E} (hs : A ⊆ D) :
    Bdd l A d := fun x => (card_le_card (row_mono hs _ x)).trans (h x)

theorem one_side (hd : 0 < d) (hr : Bdd r D d) (l : E → V) :
    ∃ M ⊆ D, Mat l r M ∧ ∀ x, #(row l D x) = d → x ∈ M.image l := by
  classical
  let A := (D.image l).filter (fun x => #(row l D x) = d)
  by_cases ha : A.Nonempty
  · let : Nonempty V := ⟨ha.choose⟩
    have hall : ∀ S ⊆ A, #S ≤ #(S.biUnion (fun x => (row l D x).image r)) := by
      intro S hS
      let F := S.biUnion (row l D)
      have eq : #F = #S * d := by
        unfold F
        rw [card_biUnion]
        · rw [sum_congr rfl (g := fun _ => d) (fun x hx => (mem_filter.mp (hS hx)).2)]
          simp
        · intro x hx y hy hxy
          simp only [Function.onFun, disjoint_left, mem_row]
          grind
      rw [← biUnion_image]
      apply Nat.le_of_mul_le_mul_right _ hd
      rw [← eq]
      exact (card_le_card (show F ⊆ (F.image r).biUnion (row r D) from by
        intro e he
        obtain ⟨x, _, hh⟩ := mem_biUnion.mp he
        exact mem_biUnion.mpr ⟨_,mem_image_of_mem r he, mem_row.mpr ⟨(mem_row.mp hh).1,rfl⟩⟩)
        ).trans (card_biUnion_le_card_mul _ _ _ (fun x _ => hr x))
    obtain ⟨f,hf,he⟩ := sdr hall
    have : ∀ x : ↥A, ∃ e, e ∈ row l D x ∧ r e = f x :=
      fun x => mem_image.mp (he _ x.property)
    choose g hg hr using this
    have hl (x : ↥A) : l (g x) = x := (mem_row.mp (hg x)).2
    refine ⟨univ.image g, ?_, ⟨?_,?_⟩, ?_⟩
    · exact image_subset_iff.mpr (fun x _ => (mem_row.mp (hg x)).1)
    · intro a ha b hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      obtain ⟨y,_,rfl⟩ := mem_image.mp hb
      simp only [hl]
      exact fun h => congrArg g (Subtype.ext h)
    · intro a ha b hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      obtain ⟨y,_,rfl⟩ := mem_image.mp hb
      simp only [hr]
      exact fun h => congrArg g (Subtype.ext (hf x.property y.property h))
    · intro x hx
      obtain ⟨e,he⟩ := card_pos.mp (hx.symm ▸ hd : 0 < #(row l D x))
      have h : x ∈ A := mem_filter.mpr ⟨mem_image.mpr ⟨e,mem_row.mp he⟩,hx⟩
      exact mem_image.mpr ⟨_, mem_image_of_mem g (mem_univ ⟨x,h⟩), hl _⟩
  · refine ⟨∅,empty_subset _,⟨by simp, by simp⟩,?_⟩
    intro x hx
    obtain ⟨e,he⟩ := card_pos.mp (hx.symm ▸ hd : 0 < #(row l D x))
    exact (ha ⟨x,mem_filter.mpr ⟨mem_image.mpr ⟨e,mem_row.mp he⟩,hx⟩⟩).elim

/-- Keep as many edges of A as possible without displacing a B-edge
whose right endpoint we have not taken. -/
theorem merge {A B : Finset E} (ha : Mat l r A) (hb : Mat l r B) :
    ∃ M ⊆ A ∪ B, Mat l r M ∧ A.image l ⊆ M.image l ∧ B.image r ⊆ M.image r := by
  let Q (U : Finset E) := ∀ b ∈ B, l b ∈ U.image l → r b ∈ U.image r
  classical
  obtain ⟨U,hU,hmax⟩ := exists_max_image (A.powerset.filter Q) card
    ⟨∅, by simp [Q]⟩
  obtain ⟨hs,hq⟩ := mem_filter.mp hU
  have sub := mem_powerset.mp hs
  let T := B.filter (fun b => r b ∉ U.image r)
  have st : T ⊆ B := filter_subset _ _
  have dr : ∀ b ∈ T, r b ∉ U.image r := fun _ h => (mem_filter.mp h).2
  have dl : ∀ b ∈ T, l b ∉ U.image l := fun b h p => dr b h (hq b (st h) p)
  have inj (f : E → V) (a : Set.InjOn f A) (b : Set.InjOn f B)
      (k : ∀ e ∈ T, f e ∉ U.image f) : Set.InjOn f ↑(U ∪ T) := by
    intro e he i hi hi'
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hi with hi | hi
    · exact a (sub he) (sub hi) hi'
    · exact (k i hi (hi' ▸ mem_image_of_mem f he)).elim
    · exact (k e he (hi'.symm ▸ mem_image_of_mem f hi)).elim
    · exact b (st he) (st hi) hi'
  refine ⟨U ∪ T,union_subset_union sub st,⟨inj _ ha.1 hb.1 dl,inj _ ha.2 hb.2 dr⟩,?_,?_⟩
  · rintro x hx
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    rw [image_union, mem_union]
    by_contra! h
    have hu : a ∉ U := fun p => h.1 (mem_image_of_mem _ p)
    have plus : Q (insert a U) := by
      intro b hb' hbl
      rw [image_insert, mem_insert] at hbl ⊢
      refine .inr ?_
      rcases hbl with hh|hh
      · by_contra hn
        exact h.2 (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb',hn⟩,hh⟩)
      exact hq _ hb' hh
    simpa [card_insert_of_notMem hu] using
      hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha' sub),plus⟩)
  · intro x hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
    rw [image_union,mem_union]
    exact or_iff_not_imp_left.mpr fun h => mem_image_of_mem _ (mem_filter.mpr ⟨hb',h⟩)

def Proper (l r : E → V) (D : Finset E) (f : E → C) :=
  ∀ ⦃e⦄, e ∈ D → ∀ ⦃i⦄, i ∈ D → f e = f i → l e = l i ∨ r e = r i → e = i

theorem lower (h : Bdd l D (d+1)) {M : Finset E}
    (hm : M ⊆ D) (hit : ∀ x, #(row l D x) = d+1 → x ∈ M.image l) : Bdd l (D \ M) d := by
  intro x
  have sub := row_mono (show D \ M ⊆ D from sdiff_subset) l x
  have hx := h x
  by_cases eq : #(row l D x) = d+1
  · have hs : row l (D \ M) x ⊂ row l D x := by
      refine ⟨sub,?_⟩
      intro h'
      -- A tight row is nonempty, and our match will be inside D.
      obtain ⟨a,ha,hl⟩ := mem_image.mp (hit x eq)
      exact (mem_sdiff.mp (mem_row.mp (h' (mem_row.mpr ⟨by exact hm ha,hl⟩))).1).2 ha
    exact Nat.le_of_lt_succ ((card_lt_card hs).trans_eq eq)
  have := card_le_card sub
  omega

theorem ordinary (hl : Bdd l D d) (hr : Bdd r D d) :
    ∃ c : E → ℕ, Proper l r D c ∧ ∀ e ∈ D, c e < d := by
  induction d generalizing D with
  | zero =>
    have : ∀ e, e ∉ D := by
      intro e he
      exact (card_pos.mpr ⟨e,mem_row.mpr ⟨he,rfl⟩⟩).not_ge (hl (l e))
    exact ⟨fun _ => 0, fun _ h => (this _ h).elim, fun _ h => (this _ h).elim⟩
  | succ d ih =>
    obtain ⟨A,sa,ha,ta⟩ := one_side (Nat.succ_pos d) hr l
    obtain ⟨B,sb,hb,tb⟩ := one_side (Nat.succ_pos d) hl r
    obtain ⟨M,sm,hm,ma,mb⟩ := merge ha (B := B) ⟨hb.2,hb.1⟩
    have ms := sm.trans (union_subset sa sb)
    obtain ⟨c,hc,tc⟩ := ih (lower hl ms fun x h => ma (ta x h))
      (lower hr ms fun x h => mb (tb x h))
    refine ⟨fun e => if e ∈ M then d else c e, ?_, ?_⟩
    · intro e he i hi eq inc
      dsimp only at eq
      split_ifs at eq with a b b
      · exact inc.elim (hm.1 a b) (hm.2 a b)
      · exact ((tc _ (mem_sdiff.mpr ⟨hi,b⟩)).ne eq.symm).elim
      · exact ((tc _ (mem_sdiff.mpr ⟨he,a⟩)).ne eq).elim
      exact hc (mem_sdiff.mpr ⟨he,a⟩) (mem_sdiff.mpr ⟨hi,b⟩) eq inc
    · intro e he
      dsimp only
      split
      · exact Nat.lt_succ_self _
      exact Nat.lt_succ_of_lt (tc _ (mem_sdiff.mpr ⟨he,by assumption⟩))

def Pref (l r : E → V) (c : E → ℕ) (e i : E) :=
  (l e = l i ∧ c i < c e) ∨ (r e = r i ∧ c e < c i)

/-- Reject a worse proposal and recurse. The better proposer cannot lose
on the left, so the right endpoint will do at least as well. -/
theorem stable {c : E → ℕ} (h : Proper l r D c) :
    ∃ M ⊆ D, Mat l r M ∧ ∀ e ∈ D, e ∉ M → ∃ i ∈ M, Pref l r c e i := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    let P := D.filter (fun e => ∀ i ∈ D, l e = l i → c e ≤ c i)
    have sub : P ⊆ D := filter_subset _ _
    have hl : Set.InjOn l P := by
      intro e he i hi eq
      exact h (sub he) (sub hi) (le_antisymm ((mem_filter.mp he).2 _ (sub hi) eq)
        ((mem_filter.mp hi).2 _ (sub he) eq.symm)) (.inl eq)
    by_cases hr : Set.InjOn r P
    · refine ⟨P, sub, ⟨hl,hr⟩, ?_⟩
      intro e he hn
      obtain ⟨i,hi,hm⟩ := exists_min_image (row l D (l e)) c ⟨e,mem_row.mpr ⟨he,rfl⟩⟩
      obtain ⟨hid,eq⟩ := mem_row.mp hi
      have hip : i ∈ P := mem_filter.mpr ⟨hid,fun j hj hj' =>
        hm _ (mem_row.mpr ⟨hj,hj'.symm.trans eq⟩)⟩
      have ne : c i ≠ c e := fun hc => hn (h hid he hc (.inl eq) ▸ hip)
      exact ⟨_,hip,.inl ⟨eq.symm,lt_of_le_of_ne (hm _ (mem_row.mpr ⟨he,rfl⟩)) ne⟩⟩
    have : ∃ e ∈ P, ∃ i ∈ P, r e = r i ∧ c e < c i := by
      unfold Set.InjOn at hr
      push Not at hr
      obtain ⟨e,he,i,hi,eq,ne⟩ := hr
      rcases lt_or_gt_of_ne (show c e ≠ c i from fun p => ne (h (sub he) (sub hi) p (.inr eq))) with k|k
      · exact ⟨_,he,_,hi,eq,k⟩
      exact ⟨_,hi,_,he,eq.symm,k⟩
    obtain ⟨e,he,i,hi,eq,k⟩ := this
    obtain ⟨M,sm,hm,hs⟩ := ih _ (erase_ssubset (sub he))
      (fun _ a _ b => h (mem_erase.mp a).2 (mem_erase.mp b).2)
    refine ⟨M,sm.trans (erase_subset _ _), hm, ?_⟩
    intro j hj hn
    by_cases je : j = e
    · subst j
      by_cases im : i ∈ M
      · exact ⟨_,im,.inr ⟨eq,k⟩⟩
      have ne : i ≠ e := fun p => k.ne (congrArg c p.symm)
      obtain ⟨a,ha,pa|pa⟩ := hs i (mem_erase.mpr ⟨ne,sub hi⟩) im
      · exact (pa.2.not_ge ((mem_filter.mp hi).2 _ (mem_erase.mp (sm ha)).2 pa.1)).elim
      exact ⟨_,ha,.inr ⟨eq.trans pa.1,k.trans pa.2⟩⟩
    exact hs j (mem_erase.mpr ⟨je,hj⟩) hn

instance (l r : E → V) (c : E → ℕ) (e i : E) : Decidable (Pref l r c e i) := by
  unfold Pref; infer_instance

theorem kernel [Nonempty C] {c : E → ℕ} (h : Proper l r D c)
    (L : E → Finset C)
    (hs : ∀ e ∈ D, #{i ∈ D | Pref l r c e i} < #(L e)) :
    ∃ f : E → C, Proper l r D f ∧ ∀ e ∈ D, f e ∈ L e := by
  classical
  induction D using Finset.strongInductionOn generalizing L with
  | _ D ih =>
    by_cases hd : D.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hd]
      exact ⟨fun _ => Classical.arbitrary _,by simp [Proper],by simp⟩
    obtain ⟨e,he⟩ := hd
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hs e he))
    let S := D.filter (fun i => x ∈ L i)
    have sub : S ⊆ D := filter_subset _ _
    obtain ⟨M,sm,hm,st⟩ := stable (l := l) (r := r) (c := c) (D := S)
      (fun _ a _ b => h (sub a) (sub b))
    have me : M.Nonempty := by
      by_cases h' : e ∈ M
      · exact ⟨_,h'⟩
      obtain ⟨i,hi,_⟩ := st _ (mem_filter.mpr ⟨he,hx⟩) h'
      exact ⟨_,hi⟩
    have strict : D \ M ⊂ D := by
      obtain ⟨i,hi⟩ := me
      exact ⟨sdiff_subset,fun t => (mem_sdiff.mp (t (sub (sm hi)))).2 hi⟩
    have step : ∀ a ∈ D \ M, #{i ∈ D \ M | Pref l r c a i} < #((L a).erase x) := by
      intro a ha
      obtain ⟨ad,am⟩ := mem_sdiff.mp ha
      have ss := filter_subset_filter (Pref l r c a) strict.1
      by_cases ax : x ∈ L a
      · obtain ⟨i,hi,pi⟩ := st _ (mem_filter.mpr ⟨ad,ax⟩) am
        have sc := card_lt_card (show (D \ M).filter (Pref l r c a) ⊂ D.filter (Pref l r c a) from ⟨ss, fun t =>
          (mem_sdiff.mp (mem_filter.mp (t (mem_filter.mpr ⟨sub (sm hi),pi⟩))).1).2 hi⟩)
        rw [card_erase_of_mem ax]
        have := hs a ad
        exact lt_of_lt_of_le sc (Nat.le_sub_one_of_lt this)
      rw [erase_eq_of_notMem ax]
      exact (card_le_card ss).trans_lt (hs a ad)
    obtain ⟨f,hf,tf⟩ := ih _ strict (fun _ a _ b => h (strict.1 a) (strict.1 b)) _ step
    refine ⟨fun i => if i ∈ M then x else f i, ?_, ?_⟩
    · intro a ha b hb eq inc
      dsimp only at eq
      split_ifs at eq with i j j
      · exact inc.elim (hm.1 i j) (hm.2 i j)
      · exact ((mem_erase.mp (tf _ (mem_sdiff.mpr ⟨hb,j⟩))).1 eq.symm).elim
      · exact ((mem_erase.mp (tf _ (mem_sdiff.mpr ⟨ha,i⟩))).1 eq).elim
      exact hf (mem_sdiff.mpr ⟨ha,i⟩) (mem_sdiff.mpr ⟨hb,j⟩) eq inc
    · intro i hi
      dsimp only
      split
      · exact (mem_filter.mp (sm (by assumption))).2
      exact (mem_erase.mp (tf _ (mem_sdiff.mpr ⟨hi,by assumption⟩))).2

/-- Galvin's bound: color from lists of size at least the maximum degree. -/
theorem galvin [Nonempty C] (hl : Bdd l D d) (hr : Bdd r D d)
    (L : E → Finset C) (hL : ∀ e ∈ D, d ≤ #(L e)) :
    ∃ f : E → C, Proper l r D f ∧ ∀ e ∈ D, f e ∈ L e := by
  obtain ⟨c,hc,tc⟩ := ordinary hl hr
  apply kernel hc
  intro e he
  let T := D.filter (Pref l r c e)
  have ss : T.image c ⊂ range d := by
    refine ⟨image_subset_iff.mpr (fun i hi => mem_range.mpr (tc _ (mem_filter.mp hi).1)),?_⟩
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp (h (mem_range.mpr (tc e he)))
    rcases (mem_filter.mp hi).2 with p|p
    · exact p.2.ne eq
    exact p.2.ne eq.symm
  have inj : Set.InjOn c T := by
    intro i hi j hj eq
    apply hc (mem_filter.mp hi).1 (mem_filter.mp hj).1 eq
    rcases (mem_filter.mp hi).2 with p|p <;> rcases (mem_filter.mp hj).2 with q|q
    · exact .inl (p.1.symm.trans q.1)
    · have := p.2; have := q.2; omega
    · have := p.2; have := q.2; omega
    exact .inr (p.1.symm.trans q.1)
  have hh := card_lt_card ss
  rw [card_range,card_image_of_injOn inj] at hh
  exact hh.trans_le (hL e he)

/-- Discard a smallest ordinary color class. -/
theorem discard (hl : Bdd l D (d+1)) (hr : Bdd r D (d+1)) :
    ∃ A ⊆ D, Bdd l A d ∧ Bdd r A d ∧ #D - #D / (d+1) ≤ #A := by
  obtain ⟨c,hc,tc⟩ := ordinary hl hr
  have ex : ∃ k ∈ range (d+1), #(row c D k) ≤ #D / (d+1) := by
    by_contra! h
    have hb := sum_le_sum (s := range (d+1)) (f := fun _ => #D / (d+1) + 1)
      (g := fun k => #(row c D k)) (fun k hk => h k hk)
    have hh' : #D = ∑ k ∈ range (d+1), #(row c D k) :=
      card_eq_sum_card_fiberwise (f := c) fun i hi => mem_range.mpr (tc i hi)
    rw [← hh', sum_const, smul_eq_mul,card_range,mul_comm] at hb
    exact Nat.not_succ_le_self _ ((Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mpr hb)
  obtain ⟨k,hk,hk'⟩ := ex
  let A := D \ row c D k
  have b (p : E → V) (hp : ∀ a b, p a = p b → l a = l b ∨ r a = r b) :
      Bdd p A d := by
    intro x
    have hh : #(row p A x) ≤ #((range (d+1)).erase k) := by
      apply card_le_card_of_injOn c
      · intro a ha
        obtain ⟨hd,hn⟩ := mem_sdiff.mp (mem_row.mp ha).1
        exact mem_erase.mpr ⟨fun eq => hn (mem_row.mpr ⟨hd,eq⟩),mem_range.mpr (tc a hd)⟩
      intro a ha b hb eq
      obtain ⟨ad,ax⟩ := mem_row.mp ha
      obtain ⟨bd,bx⟩ := mem_row.mp hb
      exact hc (mem_sdiff.mp ad).1 (mem_sdiff.mp bd).1 eq (hp _ _ (ax.trans bx.symm))
    simpa [card_erase_of_mem hk] using hh
  refine ⟨A,sdiff_subset,b l (fun _ _ h => .inl h),b r (fun _ _ h => .inr h),?_⟩
  unfold A
  rw [card_sdiff_of_subset (show row c D k ⊆ D from filter_subset _ _)]
  omega
end TuzaFive
