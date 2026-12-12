import Conjectures.TuzaFive.Galvin

/-! ## Packing operations and local structure in an edge-minimal counterexample -/

open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
abbrev Ed (V : Type*) := Finset (Sym2 V)
def pk (G : Ed V) := packingNumber (trianglesOn G)
def cv (G : Ed V) := transversalNumber (trianglesOn G)
def Simple (G : Ed V) := ∀ v, s(v,v) ∉ G

structure Critical (G : Ed V) : Prop where
  simple : Simple G
  bad : 2 * pk G < cv G
  smaller : ∀ H ⊂ G, cv H ≤ 2 * pk H

def nb (G : Ed V) (x : V) := univ.filter (fun y => s(x,y) ∈ G)
def star (x : V) (S : Finset V) := S.image (fun y => s(x,y))
variable {G H K : Ed V} {x y z v : V} {S : Finset V}
@[simp] theorem mem_nb : y ∈ nb G x ↔ s(x,y) ∈ G := by simp [nb]
theorem rev (h : s(x,y) ∈ G) : s(y,x) ∈ G := Sym2.eq_swap ▸ h
theorem Simple.ne (h : Simple G) (a : s(x,y) ∈ G) : x ≠ y := by
  rintro rfl; exact h x a
theorem Simple.mono (h : Simple G) (a : H ⊆ G) : Simple H := fun v k => h v (a k)
theorem Simple.out (h : Simple G) (x : V) : x ∉ nb G x := by simpa using h x
theorem spoke (x : V) (p : y ∈ S) : s(x,y) ∈ star x S := mem_image_of_mem _ p
theorem star_le (x : V) (S : Finset V) : #(star x S) ≤ #S := card_image_le

theorem pk_mono (h : H ⊆ G) : pk H ≤ pk G := by
  obtain ⟨P,hP⟩ := exists_maximumPacking (trianglesOn H)
  exact hP.card_eq.symm.le.trans (hP.1.mono_family (trianglesOn_mono h)).card_le

theorem pk_add (h : Disjoint H K) (a : H ⊆ G) (b : K ⊆ G) :
    pk H + pk K ≤ pk G := by
  obtain ⟨P,hP⟩ := exists_maximumPacking (trianglesOn H)
  obtain ⟨Q,hQ⟩ := exists_maximumPacking (trianglesOn K)
  rw [pk,pk,← hP.card_eq,← hQ.card_eq]
  apply deleted_packing_card_add_le (hP.1.mono_family (trianglesOn_mono a))
  apply hQ.1.mono_family
  apply trianglesOn_mono
  intro e he
  refine mem_sdiff.mpr ⟨b he,?_⟩
  intro he'
  obtain ⟨T,ht,t⟩ := mem_support.mp he'
  exact disjoint_left.mp h ((mem_trianglesOn.mp (hP.1.1 ht)).2 t) he

theorem tri_pk (h : Simple G) (a : s(x,y) ∈ G) (b : s(x,z) ∈ G) (c : s(y,z) ∈ G) :
    1 ≤ pk G := by
  have t := isTriangle_triangleEdges (h.ne a) (h.ne b) (h.ne c)
  have ht : triangleEdges x y z ∈ trianglesOn G :=
    mem_trianglesOn.mpr ⟨t,by simp [triangleEdges,insert_subset_iff,a,b,c]⟩
  have hp : IsPacking (trianglesOn G) {triangleEdges x y z} := ⟨singleton_subset_iff.mpr ht,by simp⟩
  simpa [pk] using hp.card_le

theorem pack_family {ι : Type*} [DecidableEq ι] {D : Finset ι} (F : ι → Ed V)
    (h : ∀ i ∈ D, F i ∈ trianglesOn G)
    (hd : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (F i) (F j)) :
    #D ≤ pk G := by
  have hi : Set.InjOn F D := by
    intro i p j q eq
    obtain ⟨e,he⟩ := trianglesOn_nonempty (h _ p)
    by_contra hn
    exact disjoint_left.mp (hd _ p _ q hn) he (eq ▸ he)
  rw [← card_image_of_injOn hi]
  apply IsPacking.card_le
  refine ⟨image_subset_iff.mpr h,?_⟩
  intro a ha b hb hn
  obtain ⟨i,p,rfl⟩ := mem_image.mp ha
  obtain ⟨j,q,rfl⟩ := mem_image.mp hb
  exact hd i p j q (fun k => hn (congrArg F k))

theorem cover {X : Ed V}
    (h : ∀ a b c, s(a,b) ∈ G → s(a,c) ∈ G → s(b,c) ∈ G →
      s(a,b) ∈ X ∨ s(a,c) ∈ X ∨ s(b,c) ∈ X) :
    cv G ≤ #X := by
  apply IsCover.number_le
  intro T ht
  obtain ⟨⟨a,b,c,_,_,_,rfl⟩,hs⟩ := mem_trianglesOn.mp ht
  simp [triangleEdges,insert_subset_iff] at hs
  rcases h a b c hs.1 hs.2.1 hs.2.2 with m|m|m <;> refine ⟨_,mem_inter.mpr ⟨?_,m⟩⟩ <;> simp

theorem third {T : Ed V} (ht : IsTriangle T) (h : s(x,y) ∈ T) :
    ∃ z, s(x,z) ∈ T ∧ s(y,z) ∈ T := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := ht
  simp only [mem_triangleEdges,Sym2.eq_iff] at h ⊢
  rcases h with (h|h)|(h|h)|(h|h) <;> first | exact ⟨c,by grind⟩ | exact ⟨a,by grind⟩ | exact ⟨b,by grind⟩

/-- Pay X, discard the spokes to R for free. K hosts the new triangles. -/
theorem Critical.charge (h : Critical G) (v : V) (R : Finset V) (X K : Ed V)
    (hn : R.Nonempty) (hs : R ⊆ nb G v) (sub : K ⊆ G)
    (paid : K ⊆ X ∪ star v R) (cost : #X ≤ 2 * pk K)
    (hit : ∀ y ∈ R, ∀ z ∈ nb G v, s(y,z) ∈ G →
      s(v,y) ∈ X ∨ s(v,z) ∈ X ∨ s(y,z) ∈ X) : False := by
  let D := X ∪ star v R
  let L := G \ D
  obtain ⟨y,hy⟩ := hn
  have st : L ⊂ G := ⟨sdiff_subset,fun t =>
    (mem_sdiff.mp (t (mem_nb.mp (hs hy)))).2 (mem_union_right _ (spoke v hy))⟩
  have add := pk_add (disjoint_left.mpr fun _ he p => (mem_sdiff.mp p).2 (paid he)) sub st.1
  obtain ⟨C,hC,eq⟩ := exists_minimumCover (trianglesOn L) (fun _ => trianglesOn_nonempty)
  have hc : IsCover (trianglesOn G) (C ∪ X) := by
    intro T ht
    obtain ⟨tri,t⟩ := mem_trianglesOn.mp ht
    by_cases tl : T ⊆ L
    · exact hC.mono (subset_union_left) T (mem_trianglesOn.mpr ⟨tri,tl⟩)
    obtain ⟨e,he,ne⟩ := not_subset.mp tl
    have ed : e ∈ D := by simpa [L,t he] using ne
    rcases mem_union.mp ed with p|p
    · exact ⟨_,mem_inter.mpr ⟨he,mem_union_right _ p⟩⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp p
    obtain ⟨z,hz,hz'⟩ := third tri he
    rcases hit _ hu _ (mem_nb.mpr (t hz)) (t hz') with a|a|a
    · exact ⟨_,mem_inter.mpr ⟨he,mem_union_right _ a⟩⟩
    · exact ⟨_,mem_inter.mpr ⟨hz,mem_union_right _ a⟩⟩
    exact ⟨_,mem_inter.mpr ⟨hz',mem_union_right _ a⟩⟩
  have c : cv G ≤ #C + #X := hc.number_le.trans (card_union_le _ _)
  have eq' : #C = cv L := eq
  change pk K + pk L ≤ pk G at add
  have := h.bad
  have := h.smaller _ st
  omega

def Indep (G : Ed V) (Y : Finset V) := ∀ a ∈ Y, ∀ b ∈ Y, s(a,b) ∉ G

/-- Strict Hall on every independent set of rows in a link. -/
theorem Critical.hall (h : Critical G) (hv : S ⊆ nb G v) (hi : Indep G S)
    (hn : S.Nonempty) :
    #S < #(S.biUnion (fun y => nb G v ∩ nb G y)) := by
  classical
  let L := fun y => nb G v ∩ nb G y
  by_contra! hle
  let types := S.powerset.filter (fun T => T.Nonempty ∧ #(T.biUnion L) ≤ #T)
  obtain ⟨T,ht,hm⟩ := exists_min_image types card ⟨S,mem_filter.mpr ⟨mem_powerset.mpr
    (Subset.refl _),hn,hle⟩⟩
  obtain ⟨ts,tn,small⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp ts
  let U := T.biUnion L
  have dj (a) (ha : a ∈ T) (b) (hb : b ∈ U) : a ≠ b := by
    obtain ⟨y,hy,p⟩ := mem_biUnion.mp hb
    rintro rfl
    exact hi _ (sub hy) _ (sub ha) (mem_nb.mp (mem_inter.mp p).2)
  have hall : ∀ A ⊆ T, #A ≤ #(A.biUnion L) := by
    intro A a
    by_contra! bad
    have ane := card_pos.mp (Nat.zero_lt_of_lt bad)
    have ca := hm _ (mem_filter.mpr ⟨mem_powerset.mpr (a.trans sub),ane,bad.le⟩)
    obtain ⟨x,hx⟩ := ane
    by_cases hh : #(A.biUnion L) = 0
    · have ha : L x = ∅ := eq_empty_of_forall_notMem fun y hy =>
        notMem_empty y (card_eq_zero.mp hh ▸ mem_biUnion.mpr ⟨x,hx,hy⟩)
      apply h.charge v {x} ∅ ∅ (by simp) (singleton_subset_iff.mpr (hv (sub (a hx))))
        (empty_subset _) (empty_subset _) (by simp)
      intro y hy z hz hyz
      obtain rfl := mem_singleton.mp hy
      have : z ∈ L y := mem_inter.mpr ⟨hz,mem_nb.mpr hyz⟩
      simp [ha] at this
    have er := card_erase_of_mem hx
    have bound := card_le_card (biUnion_subset_biUnion_of_subset_left (erase_subset x A) (t := L))
    have ea := (erase_subset x A).trans (a.trans sub)
    have epos : (A.erase x).Nonempty := card_pos.mp (by omega)
    have := hm _ (mem_filter.mpr ⟨mem_powerset.mpr ea,epos,by omega⟩)
    have := card_le_card a
    omega
  let : Nonempty V := ⟨v⟩
  obtain ⟨f,hf,tf⟩ := sdr hall
  let B := T.image (fun y => s(y,f y))
  let X := star v U ∪ B
  let K := X ∪ star v T
  have hy (y) (p : y ∈ T) : f y ∈ U := mem_biUnion.mpr ⟨y,p,tf y p⟩
  have no (y) (p : y ∈ T) : v ≠ y := h.simple.ne (mem_nb.mp (hv (sub p)))
  have no' (y) (p : y ∈ T) : v ≠ f y := h.simple.ne (mem_nb.mp (mem_inter.mp (tf y p)).1)
  have sk : K ⊆ G := by
    intro e he
    rcases mem_union.mp he with a|a
    · rcases mem_union.mp a with b|b
      · obtain ⟨y,p,rfl⟩ := mem_image.mp b
        obtain ⟨i,_,m⟩ := mem_biUnion.mp p
        exact mem_nb.mp (mem_inter.mp m).1
      obtain ⟨y,p,rfl⟩ := mem_image.mp b
      exact mem_nb.mp (mem_inter.mp (tf y p)).2
    obtain ⟨y,p,rfl⟩ := mem_image.mp a
    exact mem_nb.mp (hv (sub p))
  have pack : #T ≤ pk K := by
    apply pack_family (fun y => triangleEdges v y (f y))
    · intro y p
      refine mem_trianglesOn.mpr ⟨isTriangle_triangleEdges (no y p) (no' y p)
        (dj _ p _ (hy y p)),?_⟩
      simp only [triangleEdges,insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_union_right _ (spoke _ p),mem_union_left _ (mem_union_left _ (spoke _ (hy y p))),
        mem_union_left _ (mem_union_right _ (mem_image_of_mem _ p))⟩
    intro a pa b pb ne
    have nn := no a pa; have nn' := no b pb
    have ff := no' a pa; have ff' := no' b pb
    have na := dj _ pa _ (hy b pb); have nb' := dj _ pb _ (hy a pa)
    have nf : f a ≠ f b := fun p => ne (hf pa pb p)
    simp only [disjoint_left,mem_triangleEdges]
    grind [Sym2.eq_iff]
  apply h.charge v T X K tn (sub.trans hv) sk (Subset.refl _)
  · have := (card_union_le (star v U) B).trans (Nat.add_le_add (star_le _ _) (card_image_le : #B ≤ #T))
    exact this.trans (by change #U ≤ #T at small; omega)
  intro y p z q yz
  exact .inr (.inl (mem_union_left _ (spoke _ (show z ∈ U from
    mem_biUnion.mpr ⟨y,p,mem_inter.mpr ⟨q,mem_nb.mpr yz⟩⟩))))

theorem Critical.indep (h : Critical G) (a : S ⊆ nb G v) (i : Indep G S)
    (n : S.Nonempty) : 2 * #S < #(nb G v) := by
  have t := h.hall a i n
  have u : (S.biUnion fun y => nb G v ∩ nb G y) ⊆ nb G v \ S := by
    intro x hx
    obtain ⟨y,hy,p⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp p).1,fun k =>
      i _ hy _ k (mem_nb.mp (mem_inter.mp p).2)⟩
  have := card_le_card u
  have := card_sdiff_add_card_eq_card a
  omega

theorem Critical.pair (h : Critical G) (a : S ⊆ nb G v) (n : S.Nonempty)
    (t : #(nb G v) ≤ 2 * #S) : ∃ x ∈ S, ∃ y ∈ S, s(x,y) ∈ G := by
  by_contra! p
  exact (h.indep a p n).not_ge t

theorem Critical.link (h : Critical G) (hn : (nb G v).Nonempty)
    (U : Finset V) (hu : U ⊆ nb G v)
    (a : x ∈ U) (b : y ∈ U) (xy : s(x,y) ∈ G)
    (only : ∀ i ∈ U, ∀ j ∈ U, s(i,j) ∈ G → s(i,j) = s(x,y)) :
    2 < #(nb G v \ U) := by
  let Q := nb G v \ U
  let Y : Ed V := {s(x,y)}
  let T := triangleEdges v x y
  have vx := mem_nb.mp (hu a)
  have vy := mem_nb.mp (hu b)
  have st : T ⊆ G := by simp [T,triangleEdges,insert_subset_iff,vx,vy,xy]
  have sub : T ⊆ Y ∪ star v (nb G v) := by
    simp only [T,triangleEdges,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_union_right _ (spoke _ (hu a)), mem_union_right _ (spoke _ (hu b)),
      mem_union_left _ (mem_singleton_self _)⟩
  have pay (K Z : Ed V) (sk : K ⊆ G) (ss : K ⊆ Z ∪ star v (nb G v))
      (yz : Y ⊆ Z) (cost : #Q + #Z ≤ 2 * pk K) : False := by
    apply h.charge v (nb G v) (star v Q ∪ Z) K hn (Subset.refl _) sk
      (ss.trans (union_subset_union subset_union_right (Subset.refl _)))
    · exact (card_union_le _ _).trans ((Nat.add_le_add_right (star_le _ _) _).trans cost)
    intro i p j q ij
    by_cases g : i ∈ U
    · by_cases f : j ∈ U
      · exact .inr (.inr (mem_union_right _ (yz (mem_singleton.mpr (only _ g _ f ij)))))
      exact .inr (.inl (mem_union_left _ (spoke _ (mem_sdiff.mpr ⟨q,f⟩))))
    exact .inl (mem_union_left _ (spoke _ (mem_sdiff.mpr ⟨p,g⟩)))
  have one : 1 ≤ pk T := tri_pk (h.simple.mono st) (x := v) (y := x) (z := y)
    (by simp [T]) (by simp [T]) (by simp [T])
  by_contra! small
  change #Q ≤ 2 at small
  by_cases sm : #Q ≤ 1
  · exact pay T Y st sub (Subset.refl _) (by simp only [Y,card_singleton]; omega)
  -- A second packed link edge may use *any* vertices other than x and y.
  let R := nb G v \ {x,y}
  have eq := card_sdiff_add_card_eq_card (show ({x,y} : Finset V) ⊆ nb G v from
    insert_subset (hu a) (singleton_subset_iff.mpr (hu b)))
  rw [card_pair (h.simple.ne xy)] at eq
  have cr : #Q ≤ #R :=
    card_le_card (sdiff_subset_sdiff (Subset.refl _)
      (insert_subset a (singleton_subset_iff.mpr b)))
  change #R + 2 = _ at eq
  obtain ⟨i,p,j,q,ij⟩ := h.pair (show R ⊆ nb G v from sdiff_subset)
    (card_pos.mp (by omega)) (by omega)
  have vi := mem_nb.mp (mem_sdiff.mp p).1
  have vj := mem_nb.mp (mem_sdiff.mp q).1
  let B := triangleEdges v i j
  have sb : B ⊆ G := by simp [B,triangleEdges,insert_subset_iff,vi,vj,ij]
  have dj : Disjoint T B := by
    have := h.simple.ne vx; have := h.simple.ne vy
    have := h.simple.ne vi; have := h.simple.ne vj
    simp only [R,mem_sdiff,mem_insert,mem_singleton] at p q
    simp only [T,B,disjoint_left,mem_triangleEdges]
    grind [Sym2.eq_iff]
  have two : 1 ≤ pk B := tri_pk (h.simple.mono sb) (x := v) (y := i) (z := j)
    (by simp [B]) (by simp [B]) (by simp [B])
  have add := pk_add dj (G := T ∪ B) subset_union_left subset_union_right
  apply pay (T ∪ B) {s(i,j),s(x,y)} (union_subset st sb) _ (by simp [Y])
  · have := @card_le_two _ _ s(i,j) s(x,y)
    omega
  apply union_subset (sub.trans (union_subset_union (by simp [Y]) (Subset.refl _)))
  simp only [B,triangleEdges,insert_subset_iff,singleton_subset_iff]
  exact ⟨mem_union_right _ (spoke _ (mem_sdiff.mp p).1),
    mem_union_right _ (spoke _ (mem_sdiff.mp q).1),mem_union_left _ (mem_insert_self ..)⟩

theorem Critical.degree (h : Critical G) (hn : (nb G v).Nonempty) : 5 ≤ #(nb G v) := by
  obtain ⟨x,a,y,b,xy⟩ := h.pair (Subset.refl _) hn (by omega)
  have sub : ({x,y} : Finset V) ⊆ nb G v := insert_subset a (singleton_subset_iff.mpr b)
  have hh := h.link hn _ sub (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self _)) xy
    (by
      have := h.simple x; have := h.simple y
      simp only [mem_insert,mem_singleton,Sym2.eq_iff]
      grind)
  have eq := card_sdiff_add_card_eq_card sub
  rw [card_pair (h.simple.ne xy)] at eq
  omega

/-- In a five-vertex link each vertex misses at most one other vertex. -/
theorem Critical.rich (h : Critical G) (d : #(nb G v) = 5)
    (a : x ∈ nb G v) (b : y ∈ nb G v) (c : z ∈ nb G v)
    (u : x ≠ y) (w : x ≠ z) (ne : y ≠ z)
    (miss : s(z,x) ∉ G) : s(z,y) ∈ G := by
  by_contra bad
  let U : Finset V := {x,y,z}
  have su : U ⊆ nb G v := by simp [U,insert_subset_iff,a,b,c]
  have eq : #U = 3 := by simp [U,u,w,ne]
  have nn : U.Nonempty := ⟨x,by simp [U]⟩
  have m := h.simple x; have n := h.simple y; have o := h.simple z
  have m' : s(x,z) ∉ G := fun p => miss (rev p)
  have n' : s(y,z) ∉ G := fun p => bad (rev p)
  have only : ∀ i ∈ U, ∀ j ∈ U, s(i,j) ∈ G → s(i,j) = s(x,y) := by
    simp only [U,mem_insert,mem_singleton,Sym2.eq_iff]
    grind
  obtain ⟨i,p,j,q,ij⟩ := h.pair su nn (by omega)
  have xy : s(x,y) ∈ G := only i p j q ij ▸ ij
  have := h.link ⟨x,a⟩ U su (by simp [U]) (by simp [U]) xy only
  have := card_sdiff_add_card_eq_card su
  omega
end
end TuzaFive
