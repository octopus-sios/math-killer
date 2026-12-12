import Conjectures.TuzaFive.Coarse
import Conjectures.TuzaFive.Trip

/-! ## The small-packing regime reduces to bounded packing -/
open Finset TuzaBound
set_option linter.unusedSectionVars false
namespace TuzaFive
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G D F : Ed V} {S T U : Finset V} {x y z v : V} {f : Sym2 V → V}

theorem cv_transfer (G F : Ed V) : cv G ≤ cv (G \ F) + #F := by
  obtain ⟨C,c,k⟩ := exists_minimumCover (trianglesOn (G \ F)) (fun _ => trianglesOn_nonempty)
  have hc : IsCover (trianglesOn G) (C ∪ F) := by
    intro T ht
    obtain ⟨tri,sub⟩ := mem_trianglesOn.mp ht
    by_cases small : T ⊆ G \ F
    · exact c.mono subset_union_left T (mem_trianglesOn.mpr ⟨tri,small⟩)
    obtain ⟨e,he,hn⟩ := not_subset.mp small
    have d : e ∈ F := by simpa [sub he] using hn
    exact ⟨e,mem_inter.mpr ⟨he,mem_union_right _ d⟩⟩
  exact hc.number_le.trans ((card_union_le _ _).trans (Nat.add_le_add_right k.le _))

theorem gap_reduce (s : Simple G) (b : Two (J G (univ \ S))) (bad : 2*pk G < cv G) :
    pk G < 3 ^ #S * #(inside G S) := by
  let F := inside G S
  let H := G \ F
  have t : Trip H S := by
    constructor
    · intro i p j q e
      exact (mem_sdiff.mp e).2 (mem_inside.mpr ⟨(mem_sdiff.mp e).1,p,q⟩)
    apply b.sub
    exact inter_subset_inter sdiff_subset (Subset.refl _)
  have step : cv G ≤ cv H + #F := cv_transfer G F
  have l := t.gap (s.mono sdiff_subset)
  have m : pk H ≤ pk G := pk_mono sdiff_subset
  let w := 3 ^ #S
  have hw : 1 ≤ w := Nat.one_le_pow _ _ (by decide)
  have p := Nat.mul_le_mul_left w (bad.trans_le step)
  have q := Nat.mul_le_mul_right (pk G - pk H) hw
  change w * cv H + pk H ≤ 2*w*pk H at l
  change pk G < w * #F
  have r : (pk H : ℤ) ≤ pk G := by exact_mod_cast m
  zify [m] at p q l ⊢
  nlinarith only [p,q,l,show (1:ℤ) ≤ w by exact_mod_cast hw,r]

theorem gap_six (s : Simple G) (b : Two (J G (univ \ S))) (bad : 2*pk G < cv G)
    (n : #S ≤ 6) : pk G ≤ 10935 := by
  have cnt := TuzaFive.bound (s.mono (inside_sub G S)) (inside_on G S)
  have up : #(inside G S) ≤ 15 := by
    interval_cases eq : #S <;> norm_num only [eq,Nat.choose,Nat.reduceAdd] at cnt <;> omega
  exact (gap_reduce s b bad).le.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 3) n) up)

def budget (c : ℕ) := let m := 64*(c+1); 3^m*(m*m)

theorem Flat.kbound (p : Flat G) (s : Simple G) (bad : 2*pk G < cv G)
    (c : ℕ) (large : 100*(c+1) ≤ Fintype.card V)
    (low : (Fintype.card V)^2 ≤ 4*#G + 4*c*Fintype.card V)
    (small : 100 * pk G ≤ Fintype.card V) : pk G ≤ budget c := by
  obtain ⟨A,h,b⟩ := p.coarse s c large low small
  have inside_le : #(inside G A) ≤ #A * #A := by
    have sub : inside G A ⊆ Links G A A := by
      intro e he
      induction e using Sym2.ind with
      | _ i j =>
        obtain ⟨g,u,v⟩ := mem_inside.mp he
        exact inLinks g u v
    exact (card_le_card sub).trans (links_size (fun _ _ => card_le_card inter_subset_right))
  exact (gap_reduce s b bad).le.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 3) h) (inside_le.trans (Nat.mul_le_mul h h)))

theorem peel_bound (s : Simple G) (bad : 2*pk G < cv G) (c : ℕ)
    (large : 100*(c+2) ≤ Fintype.card V)
    (low : (Fintype.card V)^2 ≤ 4*#G + 4*c*Fintype.card V)
    (small : 100 * pk G ≤ Fintype.card V) :
    ∃ H ⊆ G, Flat H ∧ 2 * pk H < cv H ∧ pk H ≤ budget (c+1) ∧ #G ≤ #H + pk H := by
  obtain ⟨H,sub,p,b,eq⟩ := peel bad
  have m := pk_mono sub
  have step : cv G ≤ cv H + #(G \ H) := by
    have k := cv_transfer G (G \ H)
    have eq : G \ (G \ H) = H := by
      ext e
      have : e ∈ H → e ∈ G := fun h => sub h
      simp only [mem_sdiff]; tauto
    rw [eq] at k
    exact k
  have n : cv H ≤ 3 * pk H :=
    transversalNumber_le_three_packingNumber _ (fun _ h => trianglesOn_card h)
  have cnt := card_sdiff_add_card_eq_card sub
  have e : (Fintype.card V)^2 ≤ 4*#H + 4*(c+1)*Fintype.card V := by nlinarith
  exact ⟨H,sub,p,b,p.kbound (s.mono sub) b (c+1) large e (by omega),by omega⟩

end
end TuzaFive
