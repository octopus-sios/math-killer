import Conjectures.TuzaFive.Dense
import Conjectures.TuzaFive.Density

/-!
## The near-Mantel threshold and the quantization law

The statements use the parameters of `TuzaConjecture`. The two bounds
with a squared order can be read after dividing through by four. This
avoids any rounding convention for odd orders.
-/
open TuzaBound Finset
noncomputable section
namespace TuzaFive
universe u

theorem endpoint_constant : Nat.choose 693600 2 + 349 = 240540133549 := by
  rw [Nat.choose_two_right]

/-- The §5 endpoint, without a packing or codegree assumption. -/
theorem near_mantel :
    ∃ N : ℕ, ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V →
      (Fintype.card V)^2 + 4*(Nat.choose 693600 2 + 349) ≤
        4* #(graphEdges G) + 12*Fintype.card V →
      tuzaTau G ≤ 2*tuzaNu G := by
  obtain ⟨N,h⟩ := Smooth.dense_case.{u}
  refine ⟨max N endpointOrder,?_⟩
  intro V _ _ G large count
  rw [endpoint_constant] at count
  obtain ⟨a,b⟩ := max_le_iff.mp large
  rcases le_total (100000 * tuzaNu G) ((Fintype.card V)^2) with k|k
  · exact near_mantel_sparse G b k count
  exact h (graphEdges G) (fun x e => G.loopless.irrefl x (mem_graphEdges.mp e)) a k

/-- The coefficient improvement from c < 2 to c < 3. -/
theorem near_mantel_coefficient (c : ℝ) (hc : c < 3) :
    ∃ N : ℕ, ∀ {V : Type u} [DecidableEq V] [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V →
      (Fintype.card V:ℝ)^2 / 4 - c * Fintype.card V ≤ #(graphEdges G) →
      tuzaTau G ≤ 2*tuzaNu G := by
  obtain ⟨N,h⟩ := near_mantel.{u}
  obtain ⟨m,r⟩ := exists_nat_gt ((240540133549:ℝ)/(3-c))
  refine ⟨max N m,?_⟩
  intro V _ _ G large count
  obtain ⟨a,b⟩ := max_le_iff.mp large
  apply h G a
  rw [endpoint_constant]
  have z := (div_lt_iff₀ (by linarith : 0 < 3-c)).mp (r.trans_le (Nat.cast_le.mpr b))
  have eq : (Fintype.card V:ℝ)^2 + 4*240540133549 ≤
      4* #(graphEdges G) + 12*(Fintype.card V:ℝ) := by linarith
  exact_mod_cast eq

/-- A counterexample on n vertices with exactly e edges. -/
def BadSize (n e : ℕ) : Prop :=
  ∃ (V : Type u) (_ : DecidableEq V) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V = n ∧ #(graphEdges G) = e ∧ 2*tuzaNu G < tuzaTau G

/-- j occurs as the size of a deletion set to bipartiteness in
some counterexample. Its least possible value is the minimum
bipartization number over all counterexamples. -/
def BadDeletion (j : ℕ) : Prop :=
  ∃ (V : Type u) (_ : DecidableEq V) (_ : Fintype V) (G : SimpleGraph V) (S : Finset V),
    2*tuzaNu G < tuzaTau G ∧ #S = j ∧ Bipartizer G S

theorem BadSize.le_square {n e : ℕ} (h : BadSize.{u} n e) : e ≤ n^2 := by
  obtain ⟨V,dec,fin,G,rfl,rfl,_⟩ := h
  have s : Simple (graphEdges G) := fun x e => G.loopless.irrefl x (mem_graphEdges.mp e)
  exact_mod_cast Smooth.sq_bound s

theorem upper_quantization {j : ℕ} (minj : IsLeast {i | BadDeletion.{u} i} j) :
    ∃ N C : ℕ, ∀ n ≥ N, ∀ e, BadSize.{u} n e → 4*e + 2*j*n ≤ n^2+C := by
  obtain ⟨N,h⟩ := Smooth.dense_case.{u}
  refine ⟨max N (100*(j+2)+cutoff j (budget (j+1))+middle_cutoff j),
    errorTerm j (budget (j+1)),?_⟩
  rintro n large e ⟨V,dec,fin,G,rfl,rfl,bad⟩
  obtain ⟨a,b⟩ := max_le_iff.mp large
  have s : Simple (graphEdges G) := fun x e => G.loopless.irrefl x (mem_graphEdges.mp e)
  have cap : 100000 * tuzaNu G ≤ (Fintype.card V)^2 :=
    le_of_not_ge fun k => bad.not_ge (h _ s a k)
  apply quantization_sparse s bad j _ cap b
  intro H sub k S two
  let L := asGraph H (s.mono sub)
  have eq : graphEdges L = H := asGraph_edges _ _
  apply minj.2
  refine ⟨V,dec,fin,L,S,?_,rfl,?_⟩
  · change 2*pk (graphEdges L) < cv (graphEdges L)
    rw [eq]; exact k
  obtain ⟨c,hc⟩ := two
  exact ⟨c,fun x y i j e => hc x y (mem_J.mpr ⟨e,by simp [i],by simp [j]⟩)⟩

theorem lower_quantization {j : ℕ} (a : BadDeletion.{u} j) :
    ∃ N C : ℕ, ∀ n ≥ N, ∃ e, BadSize.{u} n e ∧ n^2 ≤ 4*e + 2*j*n+C := by
  obtain ⟨V,dec,fin,G,S,bad,rfl,bip⟩ := a
  refine ⟨Fintype.card V,(Fintype.card V+1)^2,?_⟩
  intro n large
  let a := (n-Fintype.card V)/2
  let b := n-Fintype.card V-a
  have sz : Fintype.card V + a + b = n := by unfold b a;omega
  obtain ⟨H,k,t⟩ := padding_lower G bad S bip a b (by unfold b a;omega) (by unfold b a;omega)
  rw [sz] at t
  exact ⟨_,⟨V ⊕ Fin a ⊕ Fin b,inferInstance,inferInstance,H,
    by simp [← add_assoc,sz],rfl,k⟩,t⟩

/-- If counterexamples exist, let j be their least bipartization number.
For every sufficiently large n there is a maximum edge count m of
n-vertex counterexamples, and m = n²/4 - jn/2 + O(1). -/
theorem quantization
    (existsBad : ∃ (V : Type u) (_ : DecidableEq V) (_ : Fintype V) (G : SimpleGraph V),
      2*tuzaNu G < tuzaTau G) :
    ∃ j N C : ℕ, IsLeast {i | BadDeletion.{u} i} j ∧ 6 ≤ j ∧
      ∀ n ≥ N, ∃ m, IsGreatest {e | BadSize.{u} n e} m ∧
        n^2 ≤ 4*m + 2*j*n+C ∧ 4*m + 2*j*n ≤ n^2+C := by
  classical
  have ex : ∃ j, BadDeletion.{u} j := by
    obtain ⟨V,dec,fin,G,b⟩ := existsBad
    exact ⟨_,V,dec,fin,G,univ,b,rfl,fun _ => false,by simp⟩
  let j := Nat.find ex
  have k : IsLeast {i | BadDeletion.{u} i} j :=
    ⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩
  have six : 6 ≤ j := by
    obtain ⟨V,dec,fin,G,S,b,t,c⟩ := (show BadDeletion.{u} j from k.1)
    by_contra! h
    exact b.not_ge (tuza_five_vertex_bipartizer G ⟨S,by omega,c⟩)
  obtain ⟨N,C,upper⟩ := upper_quantization k
  obtain ⟨M,B,lower⟩ := lower_quantization k.1
  refine ⟨j,max N M,max B C,k,six,?_⟩
  intro n large
  obtain ⟨a,b⟩ := max_le_iff.mp large
  obtain ⟨e,t,p⟩ := lower n b
  let S := {e | BadSize.{u} n e}
  have bd : BddAbove S := ⟨n^2,fun _ h => BadSize.le_square h⟩
  have mx : IsGreatest S (sSup S) := ⟨Nat.sSup_mem ⟨e,t⟩ bd,fun _ h => le_csSup bd h⟩
  have := mx.2 (show e ∈ S from t)
  have := upper n a _ mx.1
  exact ⟨_,mx,by omega,by omega⟩
end TuzaFive
end
