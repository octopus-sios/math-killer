import Conjectures.Alspach.Augment

/-! Completing a partial matching by repeated switching. The rows still
available to switch are the active ones; the other rows are repacked
away from the active vertices. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach


structure Scale (d N t a b f L i : ℕ) : Prop where
  ht : 0 < t
  ha : 0 < a
  hl : 0 < L
  hb : b = L*a
  hf : 4*(2+2*i) ≤ f
  grow : N ≤ L^i
  upper : N ≤ 2*d + t*a
  lower : 2*d + 4*t ≤ N
  dense : d ≤ 200000*t*b

lemma split {V : Type*} {A : Finset V} {t : ℕ} (h : 2*t ≤ #A) :
    ∃ U D : Finset V, U ∪ D ⊆ A ∧ #U = t ∧ #D = t ∧ Disjoint U D := by
  obtain ⟨U,hu,cu⟩ := exists_subset_card_eq (show t ≤ #A by omega)
  obtain ⟨D,hd,cd⟩ := exists_subset_card_eq
    (show t ≤ #(A \ U) by rw [card_sdiff_of_subset hu]; omega)
  exact ⟨U,D,union_subset hu (hd.trans sdiff_subset),cu,cd,
    disjoint_left.mpr fun _ h' h'' => (mem_sdiff.mp (hd h'')).2 h'⟩

variable {I V : Type*} [Fintype I] [Fintype V] {e : I → V → V → Prop}
    {W U : Finset V} {p : V → I} {t a b f : ℕ}

variable {L i : ℕ}

lemma install (h : Factors e) (m : Active e W p)
    (r : Scale (Fintype.card I) (Fintype.card V) t a b f L i)
    (hs : 100000*t*b ≤ #W) (big : Fintype.card V ≤ #W + 10000*t*b)
    (mix : Rich e W p t a b (64*a*f))
    {j : I} (nj : j ∉ W.image p) {A : Finset V}
    (ca : 4*t ≤ #A) (da : Disjoint A W) :
    ∃ T ⊆ W.image p, #T ≤ f ∧ Pack e (insert j T) (A ∪ area W p T) := by
  obtain ⟨U,D,ua,cu,cd,ud⟩ := split (t := 2*t) (A := A) (by omega)
  have both (X : Finset V) (cx : #X = 2*t) (xs : X ⊆ A) :
      ∃ B ⊆ W, #W ≤ #B + 1024*t*a ∧
        ∀ y ∈ B, Loose e W p X (2*(2+2*i)) y := by
    obtain ⟨Y,Z,yz,cy,cz,dy⟩ := split cx.ge
    have eq := eq_of_subset_of_card_le yz (by rw [card_union_of_disjoint dy]; omega)
    rw [← eq]
    exact loose_many h m r.ht r.ha r.hl r.hb r.hf hs
      ((card_le_univ W).trans r.grow) r.upper mix cy cz dy (da.mono_left (yz.trans xs))
  obtain ⟨P,hP,cP,gP⟩ := both U cu (subset_union_left.trans ua)
  obtain ⟨Q,hQ,cQ,gQ⟩ := both D cd (subset_union_right.trans ua)
  have ab : a ≤ b := by rw [r.hb]; exact Nat.le_mul_of_pos_left _ r.hl
  have large : Fintype.card V < #P + #Q := by
    have pos := Nat.mul_pos r.ht r.ha
    linarith [Nat.mul_le_mul_left t ab]
  obtain ⟨x,hx,y,hy,xy⟩ := h.cross j large
  obtain ⟨T,ts,cT,k⟩ := join_loose h m ud (da.mono_left ua)
    nj (hP hx) (hQ hy) xy (gP x hx) (gQ y hy) (by omega)
  exact ⟨T,ts,cT.trans (by have := r.hf; omega),k.mono (union_subset_union ua Subset.rfl)⟩

omit [Fintype V] [Fintype I] in
lemma Active.remove (m : Active e W p) (T : Finset I) :
    Active e (W \ area W p T) p ∧ (W \ area W p T).image p = W.image p \ T := by
  constructor
  · constructor
    · intro x hx
      simp only [area,mem_sdiff,mem_filter,not_and] at hx
      obtain ⟨y,hy,eq,edge⟩ := m.pair x hx.1
      exact ⟨y,by simp [area,hy,eq,hx.2 hx.1],eq,edge⟩
    · exact fun i => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (m.fiber i)
  · ext i
    simp only [mem_sdiff,mem_image,area,mem_filter]
    constructor
    · rintro ⟨x,⟨hx,hT⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,fun ht => hT ⟨hx,ht⟩⟩
    · rintro ⟨⟨x,hx,rfl⟩,ht⟩
      exact ⟨x,⟨hx,fun hx' => ht hx'.2⟩,rfl⟩

set_option maxHeartbeats 800000 in
private lemma finish (h : Factors e)
    (r : Scale (Fintype.card I) (Fintype.card V) t a b f L i)
    {k : ℕ} {J : Finset I} (m : Active e W p)
    (cr : #(W.image p) + #J + k = Fintype.card I) (dj : Disjoint J (W.image p))
    (pack : Pack e J (univ \ W))
    (hs : 100000*t*b + 2*f*k ≤ #W)
    (big : Fintype.card V + 2*f*k ≤ #W + 10000*t*b)
    (mix : Rich e W p t a b (64*a*f + 2*f*k)) :
    Pack e univ univ := by
  induction k generalizing W J with
  | zero =>
    have eq : J ∪ W.image p = univ := eq_univ_of_card _
      (by rw [card_union_of_disjoint dj]; omega)
    rw [← eq]
    exact (pack.union m.complete sdiff_disjoint).mono (subset_univ _)
  | succ k ih =>
    have lt : #(J ∪ W.image p) < #(univ : Finset I) := by
      rw [card_union_of_disjoint dj,card_univ]
      omega
    obtain ⟨j,_,nj⟩ := exists_mem_notMem_of_card_lt_card lt
    rw [mem_union,not_or] at nj
    obtain ⟨B,hB,cB,kB⟩ := pack.small
    let A := univ \ (W ∪ B)
    have ca : 4*t ≤ #A := by
      have lo := r.lower
      have wc := m.card_eq h
      have ct := card_union_le W B
      unfold A
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      omega
    have da : Disjoint A W := sdiff_disjoint.mono_right subset_union_left
    obtain ⟨T,ts,ct,new⟩ := install h m r (by omega) (by omega)
      (mix.delete (by simp)) nj.2 ca da
    obtain ⟨m',eq⟩ := m.remove T
    let W' := W \ area W p T
    have dis : Disjoint B (A ∪ area W p T) :=
      disjoint_union_right.mpr ⟨(sdiff_disjoint.mono_right subset_union_right).symm,
        (sdiff_disjoint.mono_left hB).mono_right (filter_subset _ _)⟩
    have pp : Pack e (J ∪ insert j T) (univ \ W') := by
      apply (kB.union new dis).mono
      intro x hx
      rcases mem_union.mp hx with bx|hx
      · exact mem_sdiff.mpr ⟨mem_univ _,fun hw => (mem_sdiff.mp (hB bx)).2 (sdiff_subset hw)⟩
      rcases mem_union.mp hx with ax|ax
      · exact mem_sdiff.mpr ⟨mem_univ _,fun hw => disjoint_left.mp da ax (sdiff_subset hw)⟩
      exact mem_sdiff.mpr ⟨mem_univ _,fun hw => (mem_sdiff.mp hw).2 ax⟩
    have jd : Disjoint J (insert j T) := disjoint_insert_right.mpr ⟨nj.1,dj.mono_right ts⟩
    have nt : j ∉ T := fun ht => nj.2 (ts ht)
    have lost : #(W \ W') ≤ 2*f := by
      have sub : W \ W' ⊆ area W p T := fun x hx => by
        obtain ⟨hw,n⟩ := mem_sdiff.mp hx
        exact Classical.byContradiction fun ha => n (mem_sdiff.mpr ⟨hw,ha⟩)
      exact (card_le_card sub).trans ((fiber_le m.fiber).trans (by omega))
    have ch : #W ≤ #W' + 2*f := by
      have : #W ≤ #(W \ W') + #W' := card_le_card_sdiff_add_card
      omega
    rw [Nat.mul_succ] at hs big mix
    refine ih m' ?_ ?_ pp (by change _ ≤ #W'; omega) (by change _ ≤ #W' + _; omega)
      (mix.delete (by change _ + #(W \ W') ≤ _; omega))
    · rw [eq,card_union_of_disjoint jd,card_insert_of_notMem nt,card_sdiff_of_subset ts]
      have := card_le_card ts
      omega
    · rw [eq]
      exact disjoint_union_left.mpr ⟨dj.mono_right sdiff_subset,disjoint_insert_left.mpr
        ⟨fun h' => nj.2 (sdiff_subset h'),sdiff_disjoint.symm⟩⟩

theorem switching (h : Factors e)
    (r : Scale (Fintype.card I) (Fintype.card V) t a b f L i)
    (m : Active e W p)
    (hs : 100000*t*b + 2*f*(Fintype.card I - #(W.image p)) ≤ #W)
    (big : Fintype.card V + 2*f*(Fintype.card I - #(W.image p)) ≤ #W + 10000*t*b)
    (mix : Rich e W p t a b (64*a*f + 2*f*(Fintype.card I - #(W.image p)))) :
    Pack e univ univ :=
  finish h r (J := ∅) (k := Fintype.card I - #(W.image p)) m (by have := card_le_univ (W.image p); simp; omega)
    (by simp) ⟨p,by simp⟩ hs big mix

end Alspach
