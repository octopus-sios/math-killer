import Conjectures.Schrijver.Components

/-! The independence consequence of Brooks, by an elementary reduction for
d ≥ 4. No graph coloring theorem needed. If a d-clique occurs, replace it
by one edge between its outside contacts. A new (d+1)-clique would exhibit
two nonadjacent vertices with two common neighbors in the original graph. -/
namespace SchrijverEulerianOrientations.Graph
open Finset
variable {V : Type*} [LinearOrder V] {G : Graph V} {s : Finset V} {d : ℕ}

def Indep (G : Graph V) (t : Finset V) := ∀ i ∈ t, ∀ j ∈ t, ¬ G.adj i j

def Clear (G : Graph V) (s : Finset V) (d : ℕ) :=
  ∀ t ⊆ s, Hex.Complete G t → t.card ≤ d

def Small (G : Graph V) (s : Finset V) (d : ℕ) := ∀ i ∈ s, G.deg s i ≤ d

def Enough (G : Graph V) (s : Finset V) (d k : ℕ) :=
  ∃ t ⊆ s, G.Indep t ∧ s.card + k ≤ d*t.card

theorem Small.sub {t} (h : G.Small s d) (ht : t ⊆ s) : G.Small t d :=
  fun i hi => (card_le_card (filter_subset_filter _ ht)).trans (h i (ht hi))

theorem Clear.sub {t} (h : G.Clear s d) (ht : t ⊆ s) : G.Clear t d :=
  fun b hb => h b (hb.trans ht)

theorem block_sub {x} (hx : x ∈ s) : G.block s x ⊆ s :=
  insert_subset hx (filter_subset _ _)
theorem block_card (G : Graph V) (s : Finset V) (x : V) :
    (G.block s x).card = G.deg s x + 1 := card_insert_of_notMem (by simp [G.irr])
theorem block_lt {x} (hx : x ∈ s) :
    (s \ G.block s x).card < s.card :=
  card_lt_card ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hx)).2 (mem_insert_self _ _)⟩

theorem Indep.ins {t : Finset V} {x} (h : G.Indep t)
    (hx : ∀ i ∈ t, ¬ G.adj x i) : G.Indep (insert x t) := by
  intro i hi j hj
  rcases mem_insert.mp hi with rfl|hi₁ <;> rcases mem_insert.mp hj with rfl|hj
  · exact G.irr _
  · exact hx _ hj
  · exact fun a => hx _ hi₁ (G.sym a)
  exact h _ hi₁ _ hj

theorem Enough.lift {x k l} (hx : x ∈ s) (h : G.Enough (s \ G.block s x) d l)
    (hl : G.deg s x + 1 + k ≤ d + l) : G.Enough s d k := by
  obtain ⟨t, ht, hi, hc⟩ := h
  have hn : x ∉ t := fun hx => (mem_sdiff.mp (ht hx)).2 (mem_insert_self _ _)
  refine ⟨insert x t,insert_subset hx (ht.trans sdiff_subset),hi.ins ?_,?_⟩
  · intro j hj ha
    obtain ⟨hj',hno⟩ := mem_sdiff.mp (ht hj)
    exact hno (mem_insert_of_mem (G.mem_N.mpr ⟨hj',ha⟩))
  · rw [card_insert_of_notMem hn, Nat.mul_add, Nat.mul_one]
    have he := card_sdiff_add_card_eq_card (block_sub (G := G) hx)
    rw [block_card] at he
    omega

/-- A greedy step starting at a low-degree vertex can save one unit
if no d-clique is present. -/
theorem frontier (hd : 4 ≤ d) (hs : G.Small s d) (hc : G.Clear s (d-1))
    (basic : ∀ t ⊂ s, G.Enough t d 0)
    (h : ∃ x ∈ s, G.deg s x < d) : G.Enough s d 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have small (t : Finset V) (ht : t ⊂ s)
        (hp : ∃ y ∈ t, G.deg t y < d) :=
      ih t ht (hs.sub ht.1) (hc.sub ht.1) (fun u hu => basic u (ssubset_trans hu ht)) hp
    obtain ⟨x,hx,hx'⟩ := h
    let b := G.block s x
    let t := s \ b
    have ht : t ⊂ s := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hx)).2 (mem_insert_self _ _)⟩
    by_cases H : ∃ y ∈ t, G.deg t y < d
    · exact Enough.lift hx (small t ht H) (by omega)
    -- If the remainder is regular it may still be nonempty; we need the
    -- ordinary (zero-credit) induction on it.
    have sep : G.Separate b t := by
      refine ⟨disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hj).2 hi),?_⟩
      intro i hi j hj ha
      apply H
      refine ⟨j,hj,lt_of_lt_of_le (card_lt_card ?_) (hs j (ht.1 hj))⟩
      refine ⟨filter_subset_filter _ ht.1,fun h => ?_⟩
      exact (mem_sdiff.mp (G.mem_N.mp (h (G.mem_N.mpr ⟨block_sub hx hi,G.sym ha⟩))).1).2 hi
    have hb : b ⊆ s := block_sub hx
    by_cases hmin : ∃ y ∈ s, G.deg s y + 1 < d
    · obtain ⟨y,hy,hy'⟩ := hmin
      exact Enough.lift hy (basic _ ⟨sdiff_subset,
        fun h => (mem_sdiff.mp (h hy)).2 (mem_insert_self _ _)⟩) (by omega)
    push Not at hmin
    have hc' : Hex.Complete G b := by
      intro i hi j hj hn
      have hh := hmin i (hb hi)
      have hd' : G.deg b i = G.deg s i := by
        have he : b ∪ t = s := union_sdiff_of_subset hb
        exact (he ▸ sep.deg hi : G.deg s i = G.deg b i).symm
      have he : G.N b i = b.erase i := by
        apply eq_of_subset_of_card_le
        · intro z hz
          exact mem_erase.mpr ⟨by rintro rfl; exact G.irr _ (G.mem_N.mp hz).2,(G.mem_N.mp hz).1⟩
        rw [card_erase_of_mem hi]
        change b.card - 1 ≤ G.deg b i
        rw [hd',block_card]
        omega
      exact (G.mem_N.mp (he.symm ▸ (mem_erase.mpr ⟨hn.symm,hj⟩) : j ∈ G.N b i)).2
    have := hc b hb hc'
    rw [block_card] at this
    specialize hmin x hx
    omega

def extra (G : Graph V) (x y : V) (hn : x ≠ y) : Graph V where
  adj i j := G.adj i j ∨ i=x ∧ j=y ∨ i=y ∧ j=x
  dec := by unfold DecidableRel; infer_instance
  sym := by
    intro i j h
    rcases h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl (G.sym h)
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inr (.inl ⟨rfl,rfl⟩)
  irr := by intro i; simp [G.irr]; grind

theorem independence (hd : 4 ≤ d) (hs : G.Small s d) (hc : G.Clear s d) :
    G.Enough s d 0 := by
  induction n : s.card using Nat.strong_induction_on generalizing s G with
  | h n ih =>
    subst n
    have basic (t) (ht : t ⊂ s) :=
      ih t.card (card_lt_card ht) (hs.sub ht.1) (hc.sub ht.1) rfl
    rcases s.eq_empty_or_nonempty with h|h
    · subst s; exact ⟨∅,by simp, by simp [Indep],by simp⟩
    by_cases hl : ∃ x ∈ s, G.deg s x < d
    · obtain ⟨x,hx,hx'⟩ := hl
      exact Enough.lift hx (basic _ ⟨sdiff_subset,
        fun h => (mem_sdiff.mp (h hx)).2 (mem_insert_self _ _)⟩) (by omega)
    push Not at hl
    have reg (x) (hx : x ∈ s) := le_antisymm (hs x hx) (hl x hx)
    by_cases h2 : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ¬G.adj x y ∧ 2 ≤ (G.N s x ∩ G.N s y).card
    · obtain ⟨x,hx,y,hy,hn,ha,hc⟩ := h2
      let t := s \ G.block s x
      have ht : t ⊂ s := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hx)).2 (mem_insert_self _ _)⟩
      have hy' : y ∈ t := mem_sdiff.mpr ⟨hy,by simp [block,hn.symm,ha]⟩
      have hu : t \ G.block t y ⊂ t :=
        ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hy')).2 (mem_insert_self _ _)⟩
      have hsum : G.deg t y + 2 ≤ d := by
        have he := card_le_card (show G.N t y ∪ (G.N s x ∩ G.N s y) ⊆ G.N s y from
          union_subset (filter_subset_filter _ ht.1) inter_subset_right)
        have hdis : Disjoint (G.N t y) (G.N s x ∩ G.N s y) := disjoint_left.mpr
          fun i hi hj => (mem_sdiff.mp (G.mem_N.mp hi).1).2 (mem_insert_of_mem (mem_inter.mp hj).1)
        rw [card_union_of_disjoint hdis] at he
        exact (Nat.add_le_add_left hc _).trans (he.trans (hs _ hy))
      exact Enough.lift hx (Enough.lift hy' (basic _ (ssubset_trans hu ht))
        (by omega : G.deg t y + 1 + 1 ≤ d + 0)) (by rw [reg _ hx])
    by_cases hn : G.Clear s (d-1)
    · obtain ⟨x,hx⟩ := h
      let b := G.block s x
      let t := s \ b
      have hb : b ⊆ s := block_sub hx
      have ht : t ⊂ s := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hx)).2 (mem_insert_self _ _)⟩
      have hp : ∃ y ∈ t, G.deg t y < d := by
        by_contra! hreg
        have H : Hex.Complete G b := by
          intro i hi j hj hne
          have he : G.N s i = b.erase i := by
            apply eq_of_subset_of_card_le
            · intro y hy
              obtain ⟨hy',ha⟩ := G.mem_N.mp hy
              refine mem_erase.mpr ⟨by rintro rfl; exact G.irr _ ha,?_⟩
              by_contra hyb
              have hh := hreg y (mem_sdiff.mpr ⟨hy',hyb⟩)
              have hu : G.N t y = G.N s y := eq_of_subset_of_card_le
                (filter_subset_filter _ ht.1) ((hs _ hy').trans hh)
              exact (mem_sdiff.mp (G.mem_N.mp (hu.symm ▸ G.mem_N.mpr ⟨hb hi,G.sym ha⟩ :
                i ∈ G.N t y)).1).2 hi
            rw [card_erase_of_mem hi,block_card,reg _ hx,Nat.add_sub_cancel]
            exact hl _ (hb hi)
          exact (G.mem_N.mp (he.symm ▸ (mem_erase.mpr ⟨hne.symm,hj⟩) : j ∈ G.N s i)).2
        have := hc b hb H
        rw [block_card,reg _ hx] at this
        omega
      exact Enough.lift hx (frontier hd (hs.sub ht.1) (hn.sub ht.1)
        (fun u hu => basic _ (ssubset_trans hu ht)) hp) (by rw [reg _ hx])
    unfold Clear at hn
    push Not at hn
    obtain ⟨b,hb,hb',hdb⟩ := hn
    have hbd : b.card = d := by have := hc b hb hb'; omega
    let t := s \ b
    have contact (i) (hi : i ∈ b) : ∃ x ∈ t, G.adj i x ∧
        ∀ y ∈ t, G.adj i y → y=x := by
      have hh : G.N t i = G.N s i \ G.N b i := by ext; simp [t]; tauto
      have hk : (G.N t i).card = 1 := by
        rw [hh, card_sdiff_of_subset (show G.N b i ⊆ G.N s i from filter_subset_filter _ hb)]
        change G.deg s i - G.deg b i = _
        rw [reg _ (hb hi),Hex.degree hb' hi,hbd]
        omega
      obtain ⟨x,hx⟩ := card_eq_one.mp hk
      obtain ⟨hx',ha⟩ := G.mem_N.mp (show x ∈ G.N t i by simp [hx])
      exact ⟨x,hx',ha,fun y hy a => mem_singleton.mp (hx ▸ G.mem_N.mpr ⟨hy,a⟩ : y ∈ ({x}:Finset V))⟩
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < b.card)
    obtain ⟨x,hx,hix,hux⟩ := contact i hi
    have hh : ∃ j ∈ b, ¬G.adj j x := by
      by_contra! h
      have he : Hex.Complete G (insert x b) := by
        intro u hu v hv hne
        rcases mem_insert.mp hu with rfl|hu₁ <;> rcases mem_insert.mp hv with rfl|hv
        · contradiction
        · exact G.sym (h _ hv)
        · exact h _ hu₁
        exact hb' _ hu₁ _ hv hne
      have := hc _ (insert_subset (mem_sdiff.mp hx).1 hb) he
      rw [card_insert_of_notMem (mem_sdiff.mp hx).2,hbd] at this
      omega
    obtain ⟨j,hj,hjx⟩ := hh
    obtain ⟨y,hy,hjy,huy⟩ := contact j hj
    have hxy : x ≠ y := by rintro rfl; contradiction
    let J := G.extra x y hxy
    have ht : t ⊂ s := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (hb hi))).2 hi⟩
    have hjd : J.Small t d := by
      intro z hz
      have aux {w k} (hk : k ∈ b) (ha : G.adj k z) (hp : J.N t z ⊆ insert w (G.N t z)) :
          J.deg t z ≤ d := by
        have hlt : G.deg t z < G.deg s z := card_lt_card
          ⟨filter_subset_filter _ ht.1,fun h => (mem_sdiff.mp (G.mem_N.mp
            (h (G.mem_N.mpr ⟨hb hk,G.sym ha⟩))).1).2 hk⟩
        have hm : J.deg t z ≤ G.deg t z + 1 := (card_le_card hp).trans (card_insert_le _ _)
        exact hm.trans (hlt.trans_le (hs _ (ht.1 hz)))
      by_cases hz' : z=x
      · subst z; apply aux (w := y) hi hix; intro u hu
        simp [J,extra] at hu; simp; grind
      by_cases hz'' : z=y
      · subst z; apply aux (w := x) hj hjy; intro u hu
        simp [J,extra] at hu; simp; grind
      apply le_trans _ (hs _ (ht.1 hz))
      apply card_le_card
      intro u hu
      exact G.mem_N.mpr ⟨ht.1 (J.mem_N.mp hu).1,by
        have := (J.mem_N.mp hu).2; simpa [J,extra,hz',hz''] using this⟩
    have hjc : J.Clear t d := by
      intro r hr hr'
      by_contra! hrsize
      have bad : ¬ Hex.Complete G r := fun h => hrsize.not_ge (hc _ (hr.trans ht.1) h)
      have ex : x ∈ r ∧ y ∈ r ∧ ¬G.adj x y := by
        unfold Hex.Complete at bad
        push Not at bad
        obtain ⟨u,hu,v,hv,hn,ha⟩ := bad
        have he : G.adj u v ∨ u=x ∧ v=y ∨ u=y ∧ v=x := hr' u hu v hv hn
        rcases he.resolve_left ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨hu,hv,ha⟩
        · exact ⟨hv,hu,fun h => ha (G.sym h)⟩
      apply h2
      refine ⟨x,ht.1 hx,y,ht.1 hy,hxy,ex.2.2,?_⟩
      have hn : (r.erase x).erase y ⊆ G.N s x ∩ G.N s y := by
        intro u hu
        obtain ⟨huy,hu⟩ := mem_erase.mp hu
        obtain ⟨hux,hu⟩ := mem_erase.mp hu
        have hx' := hr' x ex.1 u hu hux.symm
        have hy' := hr' y ex.2.1 u hu huy.symm
        simp [J,extra,hux,huy,hxy,hxy.symm] at hx' hy'
        exact mem_inter.mpr ⟨G.mem_N.mpr ⟨ht.1 (hr hu),hx'⟩,G.mem_N.mpr ⟨ht.1 (hr hu),hy'⟩⟩
      apply le_trans _ (card_le_card hn)
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,ex.2.1⟩),card_erase_of_mem ex.1]
      omega
    obtain ⟨r,hr,hr',hrc⟩ := ih _ (card_lt_card ht) hjd hjc rfl
    have hi' : G.Indep r := fun u hu v hv ha => hr' u hu v hv (.inl ha)
    have ext {z w} (hz : z ∈ b) (hne : w ∉ r)
        (hu : ∀ u ∈ t, G.adj z u → u=w) : G.Enough s d 0 := by
      have hn : z ∉ r := fun h => (mem_sdiff.mp (hr h)).2 hz
      refine ⟨insert z r,insert_subset (hb hz) (hr.trans ht.1),
        hi'.ins (fun u hu' ha => hne (hu u (hr hu') ha ▸ hu')),?_⟩
      rw [card_insert_of_notMem hn, Nat.mul_add, Nat.mul_one]
      have he : t.card + b.card = s.card := card_sdiff_add_card_eq_card hb
      omega
    by_cases h : x ∈ r
    · exact ext hj (fun h' => hr' _ h _ h' (.inr (.inl ⟨rfl,rfl⟩))) huy
    exact ext hi h hux

end SchrijverEulerianOrientations.Graph
