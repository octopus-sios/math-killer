import Conjectures.TuzaFive.Layer

/-! ## A quantitative tripartite gap -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

def Trip (G : Ed V) (S : Finset V) := Indep G S ∧ Two (J G (univ \ S))

theorem Two.sub (h : Two G) (s : F ⊆ G) : Two F := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun a b e => hc a b (s e)⟩

theorem Two.zero (h : Two G) : cv G = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [← card_empty (α := Sym2 V)]
  apply cover
  intro i j k ij ik jk
  exact (indep_link h i j (mem_nb.mpr ij) k (mem_nb.mpr ik) jk).elim

theorem Trip.empty (h : Trip G ∅) : cv G = 0 := by
  apply Two.zero (h.2.sub ?_)
  intro e he
  induction e using Sym2.ind with
  | _ i j => simp [he]

theorem Trip.link_two (t : Trip G S) (a : x ∈ S) : Two (layer G x) := by
  apply t.2.sub
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨ij,xi,xj⟩ := layer_mem.mp he
    exact mem_J.mpr ⟨ij,mem_sdiff.mpr ⟨mem_univ _,fun h => t.1 _ a _ h xi⟩,
      mem_sdiff.mpr ⟨mem_univ _,fun h => t.1 _ a _ h xj⟩⟩

theorem Trip.reduce (t : Trip G S) (x : V) (M : Ed V) : Trip (rest G x M) (S.erase x) := by
  refine ⟨fun i a j b e => t.1 _ (mem_erase.mp a).2 _ (mem_erase.mp b).2 (mem_sdiff.mp e).1,?_⟩
  apply t.2.sub
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨ij,h,k⟩ := mem_J.mp he
    obtain ⟨g,n⟩ := mem_sdiff.mp ij
    have ne : ¬ (i = x ∨ j = x) := fun r => n (mem_union_right _ (hub_iff.mpr ⟨g,r⟩))
    exact mem_J.mpr ⟨g,mem_sdiff.mpr ⟨mem_univ _,fun r =>
      (mem_sdiff.mp h).2 (mem_erase.mpr ⟨fun p => ne (.inl p),r⟩)⟩,mem_sdiff.mpr ⟨mem_univ _,fun r =>
      (mem_sdiff.mp k).2 (mem_erase.mpr ⟨fun p => ne (.inr p),r⟩)⟩⟩

theorem gap_arith {p q a b c d k t w : ℕ} (hw : 1 ≤ w)
    (pa : p + a ≤ k) (qb : q + b ≤ k) (tc : t ≤ c + p + q) (td : t ≤ d + q + p)
    (a' : w * c + a ≤ 2*w*a) (b' : w * d + b ≤ 2*w*b) (qp : q ≤ p) (le : p ≤ a+b) :
    w*3*t+k ≤ 2*(w*3)*k := by
  have n : p+q+a+b ≤ 2*k := by omega
  have m := Nat.mul_le_mul_left w (show 2*t ≤ c+d+2*(p+q) by omega)
  have f : (6*w-1)*(p+q+a+b) ≤ (6*w-1)*(2*k) :=
    Nat.mul_le_mul_left _ n
  zify [show 1 ≤ 6*w by omega] at f
  zify at m a' b' le qp ⊢
  nlinarith only [m,f,a',b',le,qp]

theorem other_sum (s : Simple G) (miss : s(x,y) ∉ G) (ne : y ≠ x)
    {M N W : Ed V} (m : M ⊆ layer G x) (n : N ⊆ layer G x)
    (d : Disjoint M N) (w : W ⊆ layer G y) (k : Matching W) :
    #W ≤ pk (rest G x M) + pk (rest G x N) := by
  have per (H) (u : H ⊆ layer G x) : #(W \ H) ≤ pk (rest G x H) := by
    have a : Matching (W \ H) := fun _ _ _ a b => k _ _ _ (mem_sdiff.mp a).1 (mem_sdiff.mp b).1
    exact a.pack (s.mono sdiff_subset) ((sdiff_subset_sdiff w (Subset.refl _)).trans (layer_other ne miss u))
  have sub : W ⊆ W \ M ∪ W \ N := by
    intro i hi
    by_cases h : i ∈ M
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,disjoint_left.mp d h⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (per _ m) (per _ n)))

/-- A quantitative tripartite gap without an external strict-gap theorem. -/
theorem Trip.gap (t : Trip G S) (s : Simple G) :
    3 ^ #S * cv G + pk G ≤ 2*3 ^ #S * pk G := by
  classical
  induction S using Finset.strongInductionOn generalizing G with
  | _ S ih =>
    by_cases empty : S = ∅
    · subst S; rw [t.empty];simp;omega
    have ex (i : ↥S) : ∃ M ⊆ layer G i, Matching M ∧ ∃ Q, #Q ≤ #M ∧ VC (layer G i) Q :=
      konig (t.link_two i.property)
    choose L hs hm Q hq hc using ex
    obtain ⟨i,_,best⟩ := exists_min_image (univ : Finset ↥S) (fun u => #(L u))
      ⟨⟨_,(nonempty_iff_ne_empty.mpr empty).choose_spec⟩,mem_univ _⟩
    let x := i.val
    let M := L i
    have xi : x ∈ S := i.property
    have mm : Matching M := hm i
    have ms : M ⊆ layer G x := hs i
    by_cases zero : S.erase x = ∅
    · have h := t.reduce x ∅
      rw [zero] at h
      have pay := layer_cv (x := x) (F := ∅) (G := G) (Q := Q i)
        (fun _ _ k => hc i _ _ (mem_sdiff.mp k).1)
      rw [h.empty,card_empty] at pay
      have r : #M ≤ pk G := mm.pack s ms
      have hq' : #(Q i) ≤ #M := hq i
      have a : cv G ≤ pk G := by omega
      nlinarith [Nat.mul_le_mul_left (3 ^ #S) a, Nat.mul_le_mul_right (pk G) (show 1 ≤ 3 ^ #S by exact Nat.one_le_pow _ _ (by decide))]
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr zero
    obtain ⟨ne,sy⟩ := mem_erase.mp hy
    let j : ↥S := ⟨y,sy⟩
    obtain ⟨N,n,mn,R,u,v⟩ := konig ((t.link_two xi).sub (show layer G x \ M ⊆ layer G x from sdiff_subset))
    have ns := n.trans sdiff_subset
    have dj : Disjoint M N := disjoint_right.mpr fun _ h => (mem_sdiff.mp (n h)).2
    have size : #M ≤ #(L j) := best j (mem_univ _)
    have sum := size.trans (other_sum s (t.1 _ xi _ sy) ne ms ns dj (hs j) (hm j))
    have less : #N ≤ #M := (mn.le ns (hc i)).trans (hq i)
    have payA := layer_cv v
    have payB := layer_cv (x := x) (F := N) (G := G) (Q := Q i)
      (fun _ _ k => hc i _ _ (mem_sdiff.mp k).1)
    have a := ih _ (erase_ssubset xi) (t.reduce x M) (s.mono sdiff_subset)
    have b := ih _ (erase_ssubset xi) (t.reduce x N) (s.mono sdiff_subset)
    rw [← card_erase_add_one xi,pow_succ]
    exact gap_arith (by exact Nat.one_le_pow _ _ (by decide)) (mm.layer_pk s ms) (mn.layer_pk s ns)
      (payA.trans (Nat.add_le_add_left u _))
      (payB.trans (Nat.add_le_add_left (hq i) _)) a b less sum

end
end TuzaFive
