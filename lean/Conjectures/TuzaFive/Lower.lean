import Conjectures.TuzaFive.Padding
import Conjectures.TuzaFive.Bridge

/-! ## The quantization lower bound (both parities) -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

variable {W : Type*} [DecidableEq W] [Fintype W]

def asGraph (G : Ed V) (s : Simple G) : SimpleGraph V where
  Adj x y := s(x,y) ∈ G
  symm := ⟨fun _ _ h => rev h⟩
  loopless := ⟨s⟩

theorem asGraph_edges (G : Ed V) (s : Simple G) : graphEdges (asGraph G s) = G := by
  ext e
  induction e using Sym2.ind with
  | _ x y => exact mem_graphEdges

def liftEdges (f : V → W) (G : Ed V) := G.image (Sym2.map f)
@[simp] theorem map_mk (f : V → W) (a b : V) : Sym2.map f s(a,b) = s(f a,f b) := rfl

theorem map_tri (f : V → W) {D : Ed W} (s : Simple D)
    (h : liftEdges f G ⊆ D) (p : F ∈ trianglesOn G) :
    liftEdges f F ∈ trianglesOn D := by
  obtain ⟨⟨a,b,c,_,_,_,rfl⟩,sub⟩ := mem_trianglesOn.mp p
  have t : liftEdges f (triangleEdges a b c) ⊆ D :=
    (image_mono _ sub).trans h
  have eq : liftEdges f (triangleEdges a b c) = triangleEdges (f a) (f b) (f c) := by
    simp [triangleEdges,liftEdges]
  rw [eq] at t ⊢
  simp only [triangleEdges,insert_subset_iff,singleton_subset_iff] at t
  exact mem_trianglesOn.mpr ⟨isTriangle_triangleEdges (s.ne t.1) (s.ne t.2.1) (s.ne t.2.2),
    by simpa only [triangleEdges,insert_subset_iff,singleton_subset_iff]⟩

theorem lift_simple (f : V → W) (hf : Function.Injective f) (s : Simple G) :
    Simple (liftEdges f G) := by
  intro i hi
  obtain ⟨e,he,h⟩ := mem_image.mp hi
  induction e using Sym2.ind with
  | _ a b =>
    rw [map_mk] at h
    rcases Sym2.eq_iff.mp h with k|k <;> exact s.ne he (hf (k.1.trans k.2.symm))

theorem lift_bad (f : V → W) (r : W → V) (id : Function.LeftInverse r f) (s : Simple G)
    (bad : 2 * pk G < cv G) : 2 * pk (liftEdges f G) < cv (liftEdges f G) := by
  let L := liftEdges f G
  have re (i : Sym2 V) : Sym2.map r (Sym2.map f i) = i := by
    induction i using Sym2.ind with
    | _ a b => simp only [map_mk,id a,id b]
  have rev' (i) (hi : i ∈ L) : Sym2.map f (Sym2.map r i) = i := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    rw [re]
  have sub : liftEdges r L ⊆ G := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    rw [re];exact hu
  obtain ⟨P,hP⟩ := exists_maximumPacking (trianglesOn L)
  have p : #P ≤ pk G := by
    apply pack_family (liftEdges r) (fun _ h => map_tri r s sub (hP.1.1 h))
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro e he k
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,eq⟩ := mem_image.mp k
    have t := congrArg (Sym2.map f) eq
    rw [rev' v ((mem_trianglesOn.mp (hP.1.1 hj)).2 hv),
        rev' u ((mem_trianglesOn.mp (hP.1.1 hi)).2 hu)] at t
    exact disjoint_left.mp (hP.1.2 hi hj ne) hu (t ▸ hv)
  obtain ⟨C,c,k⟩ := exists_minimumCover (trianglesOn L) (fun _ => trianglesOn_nonempty)
  have q : IsCover (trianglesOn G) (liftEdges r C) := by
    intro T ht
    obtain ⟨e,he⟩ := c _ (map_tri f (lift_simple f id.injective s) (Subset.refl _) ht)
    obtain ⟨a,b⟩ := mem_inter.mp he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    exact ⟨Sym2.map r (Sym2.map f i),mem_inter.mpr ⟨(by rw [re];exact hi),mem_image_of_mem (Sym2.map r) b⟩⟩
  have t : cv G ≤ cv L := q.number_le.trans (card_image_le.trans k.le)
  have := (show #P = pk L from hP.card_eq)
  change 2 * pk L < cv L
  omega

theorem padded_bound {n a b j p q e : ℕ} (size : j + p + q = n) (ab : a ≤ b) (ba : b ≤ a + 1)
    (low : a*q + b*(p+a) ≤ e) :
    (n+a+b)^2 ≤ 4*e + 2*j*(n+a+b) + (n+1)^2 := by
  rcases Nat.eq_or_lt_of_le ab with rfl|lt
  · rw [← size]
    nlinarith
  have eq : b = a + 1 := by omega
  rw [← size,eq]
  rw [eq] at low
  nlinarith

/-- Add a or b vertices to the two sides. The conclusion compares edge counts
at the exact scale of the quantization law (with both sides multiplied by four). -/
theorem padding_lower (G : SimpleGraph V) (bad : 2 * tuzaNu G < tuzaTau G)
    (S : Finset V) (bip : Bipartizer G S) (a b : ℕ) (ab : a ≤ b) (ba : b ≤ a+1) :
    ∃ H : SimpleGraph (V ⊕ Fin a ⊕ Fin b),
      2 * tuzaNu H < tuzaTau H ∧
      (Fintype.card V+a+b)^2 ≤ 4*#(graphEdges H) + 2*#S*(Fintype.card V+a+b) +
        (Fintype.card V+1)^2 := by
  let W := V ⊕ Fin a ⊕ Fin b
  let f : V → W := Sum.inl
  have s : Simple (graphEdges G) := fun x e => G.loopless.irrefl x (mem_graphEdges.mp e)
  have old : 2 * pk (graphEdges G) < cv (graphEdges G) := bad
  have non : 0 < #(graphEdges G) := by
    have : cv (graphEdges G) ≤ #(graphEdges G) := cover (fun _ _ _ a _ _ => .inl a)
    omega
  obtain ⟨z,_,_⟩ := edge_of_pos non
  have inv : Function.LeftInverse (Sum.elim id (fun _ : Fin a ⊕ Fin b => z)) f := fun _ => rfl
  let F := liftEdges f (graphEdges G)
  have h : 2 * pk F < cv F := lift_bad f _ inv s old
  obtain ⟨c,hc⟩ := bip
  let P := (univ \ S).filter (fun x => c x = false)
  let Q := (univ \ S).filter (fun x => c x ≠ false)
  have sizes : #S + #P + #Q = Fintype.card V := by
    have x := card_filter_add_card_filter_not (s := univ \ S) (fun x => c x = false)
    change #P + #Q = #(univ \ S) at x
    have y := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ] at y
    omega
  let I := univ.image f
  let X := (univ : Finset (Fin a)).image (fun i => (Sum.inr (Sum.inl i) : W))
  let Y := (univ : Finset (Fin b)).image (fun i => (Sum.inr (Sum.inr i) : W))
  have o : On F I := by
    apply image_subset_iff.mpr
    intro e he
    induction e using Sym2.ind with
    | _ i j => rw [map_mk];exact mk_sym.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
  have ind (D : Finset V) (k : Indep (graphEdges G) D) : Indep F (D.image f) := by
    intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu,eq⟩ := mem_image.mp e
    apply k i hi j hj
    induction u using Sym2.ind with
    | _ l m =>
      have t : s(l,m) = s(i,j) := by
        rw [map_mk] at eq
        rcases Sym2.eq_iff.mp eq with k|k
        · exact Sym2.eq_iff.mpr (.inl ⟨inv.injective k.1,inv.injective k.2⟩)
        exact Sym2.eq_iff.mpr (.inr ⟨inv.injective k.1,inv.injective k.2⟩)
      exact t ▸ hu
  have left : Indep (graphEdges G) P := by
    intro i hi j hj e
    obtain ⟨r,pi⟩ := mem_filter.mp hi
    obtain ⟨t,pj⟩ := mem_filter.mp hj
    exact hc i j (mem_sdiff.mp r).2 (mem_sdiff.mp t).2 (mem_graphEdges.mp e) (pi.trans pj.symm)
  have right : Indep (graphEdges G) Q := by
    intro i hi j hj e
    obtain ⟨r,pi⟩ := mem_filter.mp hi
    obtain ⟨t,pj⟩ := mem_filter.mp hj
    exact hc i j (mem_sdiff.mp r).2 (mem_sdiff.mp t).2 (mem_graphEdges.mp e) (by simp at pi pj;rw [pi,pj])
  have dj : Disjoint (P.image f) (Q.image f) := by
    apply disjoint_left.mpr
    intro x hp hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,t⟩ := mem_image.mp hq
    exact (mem_filter.mp hj).2 ((inv.injective t).symm ▸ (mem_filter.mp hi).2)
  have xi : Disjoint I X := by simp [disjoint_left,I,X,f]
  have yi : Disjoint I Y := by simp [disjoint_left,I,Y,f]
  have xy : Disjoint X Y := by simp [disjoint_left,X,Y]
  obtain ⟨E,he,eq,n⟩ := pad (lift_simple f inv.injective s) o (image_mono f (subset_univ _))
    (image_mono f (subset_univ _)) dj (ind P left) (ind Q right) xi yi xy
  have xa : #X = a := by
    unfold X;rw [card_image_of_injective _ (by intro i j; simp),card_univ,Fintype.card_fin]
  have yb : #Y = b := by
    unfold Y;rw [card_image_of_injective _ (by intro i j; simp),card_univ,Fintype.card_fin]
  rw [xa,yb,card_image_of_injective _ inv.injective,card_image_of_injective _ inv.injective] at n
  refine ⟨asGraph E he,?_,?_⟩
  · change 2 * pk (graphEdges (asGraph E he)) < cv (graphEdges (asGraph E he))
    rw [asGraph_edges,pk,cv,eq]
    exact h
  rw [asGraph_edges]
  exact padded_bound sizes ab ba (by omega)

end
end TuzaFive
