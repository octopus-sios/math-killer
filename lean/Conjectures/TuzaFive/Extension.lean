import Conjectures.TuzaFive.Peel
import Conjectures.TuzaFiveVertexBipartizer

/-! ## Counting edges outside the triangle core -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

def Links (G : Ed V) (X Y : Finset V) := X.biUnion (fun x => star x (A G Y x))

theorem inLinks {X Y : Finset V} (e : s(x,y) ∈ G) (a : x ∈ X) (b : y ∈ Y) :
    s(x,y) ∈ Links G X Y := mem_biUnion.mpr ⟨_,a,spoke _ (mem_A.mpr ⟨e,b⟩)⟩

theorem links_size {X Y : Finset V} {k : ℕ} (h : ∀ i ∈ X, #(A G Y i) ≤ k) :
    #(Links G X Y) ≤ #X * k :=
  card_biUnion_le_card_mul _ _ _ (fun i a => (star_le _ _).trans (h i a))

theorem Core.ind {K : Finset V} (p : Core G K) (s : Simple G) (hx : x ∉ K) :
    Indep G (nb G x) := by
  intro i hi j hj ij
  have xi := mem_nb.mp hi
  have xj := mem_nb.mp hj
  have t : triangleEdges x i j ∈ trianglesOn G :=
    mem_trianglesOn.mpr ⟨isTriangle_triangleEdges (s.ne xi) (s.ne xj) (s.ne ij),
      by simp [triangleEdges,insert_subset_iff,xi,xj,ij]⟩
  exact hx (mk_sym.mp (p _ t (show s(x,i) ∈ triangleEdges x i j by simp))).1

def Threshold (G : Ed V) (j : ℕ) := ∀ H ⊆ G, 2 * pk H < cv H →
  ∀ R : Finset V, Two (J H (univ \ R)) → j ≤ #R

def SameThreshold (G : Ed V) (j : ℕ) := ∀ H ⊆ G, trianglesOn H = trianglesOn G → 2 * pk H < cv H →
  ∀ R : Finset V, Two (J H (univ \ R)) → j ≤ #R

theorem six_threshold (G : Ed V) (s : Simple G) : Threshold G 6 := by
  intro H sub h R b
  obtain ⟨D,d,p⟩ := critical_sub (s.mono sub) h
  by_contra! n
  apply p.obstruction (s := R) (by omega)
  obtain ⟨c,hc⟩ := b
  refine ⟨c,fun x y e => ?_⟩
  obtain ⟨k,i,t⟩ := mem_J.mp e
  exact hc x y (mem_J.mpr ⟨d k,i,t⟩)

theorem Core.delete {K I L : Finset V} {j : ℕ} (p : Core G K)
    (b : 2 * pk G < cv G) (obs : SameThreshold G j) (i : Indep G I) (l : Indep G L) :
    j ≤ #(K \ (I ∪ L)) := by
  let H := inside G K
  have eq : trianglesOn H = trianglesOn G := by
    refine Subset.antisymm (trianglesOn_mono (inside_sub _ _)) ?_
    intro T ht
    obtain ⟨t,a⟩ := mem_trianglesOn.mp ht
    exact mem_trianglesOn.mpr ⟨t,subset_inter a (p _ ht)⟩
  have bad : 2 * pk H < cv H := by unfold pk cv; rw [eq]; exact b
  apply obs H (inside_sub _ _) eq bad
  refine ⟨fun x => decide (x ∈ I),?_⟩
  intro x y e
  obtain ⟨a,u,v⟩ := mem_J.mp e
  obtain ⟨xy,xk,yk⟩ := mem_inside.mp a
  have xi : x ∈ I ∨ x ∈ L := by apply or_iff_not_imp_left.mpr; simpa [xk] using u
  have yi : y ∈ I ∨ y ∈ L := by apply or_iff_not_imp_left.mpr; simpa [yk] using v
  have no (h : x ∈ I) (k : y ∈ I) := i _ h _ k xy
  have no' (h : x ∈ L) (k : y ∈ L) := l _ h _ k xy
  simp; tauto

theorem inside_count {K I L : Finset V} (i : Indep G I) (l : Indep G L) :
    #(inside G K) ≤ #(K \ (I ∪ L)) * #K + #I * #L := by
  let R := K \ (I ∪ L)
  have ss : inside G K ⊆ Links G R K ∪ Links G I L := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ab,p,q⟩ := mem_inside.mp he
      by_cases h : a ∈ I ∪ L
      · by_cases k : b ∈ I ∪ L
        · apply mem_union_right
          rcases mem_union.mp h with h|h
          · exact inLinks ab h ((mem_union.mp k).resolve_left (fun u => i _ h _ u ab))
          exact rev (inLinks (rev ab) ((mem_union.mp k).resolve_right (fun u => l _ h _ u ab)) h)
        exact mem_union_left _ (rev (inLinks (rev ab) (mem_sdiff.mpr ⟨q,k⟩) p))
      exact mem_union_left _ (inLinks ab (mem_sdiff.mpr ⟨p,h⟩) q)
  exact (card_le_card ss).trans ((card_union_le _ _).trans (Nat.add_le_add
    (links_size (fun _ _ => card_le_card inter_subset_right))
    (links_size (fun _ _ => card_le_card inter_subset_right))))

theorem extension_arith {h n j d r t i l e : ℕ} (large : 3*h+j ≤ n) (jd : j ≤ d)
    (dh : d + (i+l) = h) (sz : r+t+h = n)
    (a : e ≤ d*h+i*l+r*(t+i)+t*l) :
    4*e + 2*j*n ≤ n^2+j^2+4*j*h := by
  have sub : 0 ≤ (d : ℤ) - j := by omega
  have gap : 0 ≤ 2*(n : ℤ) - (d+j+4*h) := by omega
  zify at a dh sz ⊢
  rw [← sz,← dh] at gap ⊢
  rw [← dh] at a
  nlinarith [sq_nonneg ((r : ℤ)+l-(t+i)),mul_nonneg sub gap]

theorem Core.extension {K : Finset V} {j : ℕ} (p : Core G K) (s : Simple G)
    (b : 2 * pk G < cv G) (obs : SameThreshold G j)
    (large : 3*#K+j ≤ Fintype.card V) (nonempty : #K < Fintype.card V) :
    4*#G + 2*j*Fintype.card V ≤ (Fintype.card V)^2+j^2+4*j*#K := by
  let R := univ \ K
  have sz : #R + #K = Fintype.card V :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  obtain ⟨a,ha,top⟩ := exists_max_image R (fun x => #(nb G x)) (card_pos.mp (by omega))
  let I := A G K a
  let Y := nb G a \ K
  let X := R \ Y
  have ar := p.ind s (mem_sdiff.mp ha).2
  have i : Indep G I := fun _ h _ k => ar _ (mem_inter.mp h).1 _ (mem_inter.mp k).1
  have y : Indep G Y := fun _ h _ k => ar _ (mem_sdiff.mp h).1 _ (mem_sdiff.mp k).1
  have side : Y ⊆ R := fun _ h => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩
  obtain ⟨L,lk,l,dj,most⟩ : ∃ L ⊆ K, Indep G L ∧ Disjoint I L ∧ ∀ x ∈ Y, #(A G K x) ≤ #L := by
    by_cases h : Y.Nonempty
    · obtain ⟨z,hz,m⟩ := exists_max_image Y (fun x => #(A G K x)) h
      have zr := p.ind s (mem_sdiff.mp hz).2
      refine ⟨A G K z,inter_subset_right,fun _ u _ v =>
        zr _ (mem_inter.mp u).1 _ (mem_inter.mp v).1,?_,m⟩
      exact disjoint_left.mpr (fun x u v =>
        ar _ (mem_sdiff.mp hz).1 _ (mem_inter.mp u).1 (mem_nb.mp (mem_inter.mp v).1))
    exact ⟨∅,empty_subset _,by simp [Indep],by simp,fun x u => (h ⟨x,u⟩).elim⟩
  have sub : G ⊆ inside G K ∪ Links G X univ ∪ Links G Y K := by
    intro e he
    induction e using Sym2.ind with
    | _ x z =>
      by_cases h : x ∈ X
      · exact mem_union_left _ (mem_union_right _ (inLinks he h (mem_univ _)))
      by_cases k : z ∈ X
      · exact mem_union_left _ (mem_union_right _ (rev (inLinks (rev he) k (mem_univ _))))
      have a (i) (n : i ∉ X) : i ∈ K ∨ i ∈ Y := by simp [X,R] at n; tauto
      rcases a x h with u|u <;> rcases a z k with v|v
      · exact mem_union_left _ (mem_union_left _ (mem_inside.mpr ⟨he,u,v⟩))
      · exact mem_union_right _ (rev (inLinks (rev he) v u))
      · exact mem_union_right _ (inLinks he u v)
      exact (y x u z v he).elim
  have bound : #(Links G X univ) ≤ #X * (#Y+#I) := by
    apply links_size
    intro x h
    have eq : #Y + #I = #(nb G a) := card_sdiff_add_card_inter _ _
    exact (card_le_card inter_subset_left).trans ((top _ (mem_sdiff.mp h).1).trans eq.ge)
  have m := card_sdiff_add_card_eq_card (union_subset (show I ⊆ K from inter_subset_right) lk)
  rw [card_union_of_disjoint dj] at m
  exact extension_arith large (p.delete b obs i l) m
    (congrArg (· + #K) (card_sdiff_add_card_eq_card side) |>.trans sz)
    ((card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (inside_count i l) bound)) (links_size most))))

/-- Quantitative core estimate for a counterexample after peeling.
The packing number of the *peeled* graph controls the additive term. -/
theorem core_bound {H : Ed V} {j : ℕ} (s : Simple G) (o : SameThreshold H j)
    (sub : H ⊆ G) (flat : Flat H) (bad : 2 * pk H < cv H)
    (k : ℕ) (bound : pk H ≤ k) (lost : #G ≤ #H + k)
    (large : 3 * (3*k*(6*k+2))+j+1 ≤ Fintype.card V) :
    4*#G + 2*j*Fintype.card V ≤ (Fintype.card V)^2+j^2+4*j*(3*k*(6*k+2))+4*k := by
  obtain ⟨K,h,n⟩ := flat.core
  have t := n.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 bound)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 6 bound) 2))
  have := h.extension (s.mono sub) bad o (by omega) (by omega)
  have := Nat.mul_le_mul_left (4*j) t
  omega

/-- The upper quantization estimate in the bounded-packing regime. -/
theorem bounded_quantization {j k : ℕ} (s : Simple G) (obs : Threshold G j)
    (bad : 2 * pk G < cv G) (bound : pk G ≤ k)
    (large : 3 * (3*k*(6*k+2))+j+1 ≤ Fintype.card V) :
    4*#G + 2*j*Fintype.card V ≤ (Fintype.card V)^2+j^2+4*j*(3*k*(6*k+2))+4*k := by
  obtain ⟨H,sub,h,b,eq⟩ := peel bad
  exact core_bound s (j := j) (fun _ a _ => obs _ (a.trans sub)) sub h b k ((pk_mono sub).trans bound) (by omega) large

/-- The exact endpoint constant of §5, here for graphs with at most
3645 edge-disjoint triangles. Here 240540133549 is (693600 choose 2) + 349. The edge condition is written without
division or truncated subtraction. -/
theorem near_mantel_bounded (G : SimpleGraph V)
    (large : 800000000 ≤ Fintype.card V)
    (bound : tuzaNu G ≤ 3645)
    (density : (Fintype.card V)^2 + 4*240540133549 ≤
      4*#(graphEdges G) + 12*Fintype.card V) :
    tuzaTau G ≤ 2 * tuzaNu G := by
  by_contra! h
  have s : Simple (graphEdges G) := fun x e => G.loopless.irrefl x (mem_graphEdges.mp e)
  have a := bounded_quantization (k := 3645) s (six_threshold _ s) h bound (by omega)
  omega

end
end TuzaFive
