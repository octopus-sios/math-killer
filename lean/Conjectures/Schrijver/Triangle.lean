import Conjectures.Schrijver.Sidorenko
import Conjectures.Schrijver.BiTests
namespace SchrijverEulerianOrientations
open Finset
noncomputable section

variable {V : Type*} [LinearOrder V] [Fintype V] {G : Graph V} {s : Finset V}

namespace Four

set_option maxHeartbeats 0 in
theorem alias_count (h : ∀ i ∈ s, EvenTo 10 (G.deg s i)) :
    G.count s * (4:ℝ)^s.card ≤ four.S G s := by
  classical
  let m := fun (j k : ℕ) => if j%8=k%8 then 4 else 0
  have ht : ∀ j k : Fin 11, EvenTo 10 (j.val + k.val) →
      four.Check j.val k.val (m j.val k.val) := by
    unfold m
    decide +kernel
  have hz : Complex.I^2 = four.D := by simp [four]
  rw [Grid.identity G s hz m (by
    intro v hv j k he
    have hh := h v hv
    rw [← he] at hh
    exact ht ⟨j,by omega⟩ ⟨k,by omega⟩ hh),Graph.count,← sum_boole,sum_mul]
  apply sum_le_sum
  intro o _
  split
  · next ho =>
    rw [one_mul,← prod_const]
    apply le_of_eq
    apply prod_congr rfl
    intro i hi
    simp [m,ho i hi]
  · rw [zero_mul]; exact prod_nonneg fun _ _ => Nat.cast_nonneg _

theorem upper (h : ∀ i ∈ s, EvenTo 10 (G.deg s i)) :
    G.count s * (4:ℝ)^s.card ≤ sys.Z G s (start G s) := by
  apply (alias_count h).trans
  rw [Grid.S, System.Z, Graph.spin, Graph.spin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro σ _
  unfold Graph.term
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have he : ∀ i j, (four.mat i j).natAbs = M i j := by decide +kernel
  apply le_trans (le_abs_self _)
  rw [abs_prod]
  apply le_of_eq
  apply prod_congr rfl
  intro e _
  change |((four.mat _ _ : ℤ):ℝ)| = (M _ _:ℝ)
  rw [← he, ← Int.cast_abs]; norm_cast; simp

end Four

omit [Fintype V] in
theorem Graph.endpoint (G : Graph V) (s : Finset V) (f : V → ℝ) :
    (∏ e ∈ G.edges s, f e.1 * f e.2) = ∏ i ∈ s, f i ^ G.deg s i := by
  induction s using Finset.induction_on with
  | empty => simp [Graph.edges]
  | @insert w s hw ih =>
    have h := mem_insert_self w s
    rw [G.edges_prod h (fun i j => f i * f j) (fun _ _ => mul_comm _ _),
      erase_insert hw,ih,prod_insert hw,prod_mul_distrib,prod_const]
    have he (i) (hi : i ∈ s) : f i ^ G.deg (insert w s) i =
        f i ^ G.deg s i * if G.adj w i then f i else 1 := by
      have hh := G.deg_erase h i
      rw [erase_insert hw] at hh
      split
      · next ha =>
        have := System.adj_pos h ha
        rw [← pow_succ, show G.deg s i + 1 = G.deg (insert w s) i by
          rw [ite_eq_left ha] at hh; omega]
      · next ha => rw [ite_eq_right ha] at hh; rw [hh,mul_one]
    rw [prod_congr rfl he,prod_mul_distrib,← prod_filter,← G.N_erase (s := insert w s),
      erase_insert hw, Graph.deg,← G.N_erase (s := insert w s),erase_insert hw,Graph.N]
    ring

private theorem all_strict {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, f i < g i) :
    (∏ i ∈ s, f i) < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    have h := mem_insert_self i s
    have he (j) (hj : j ∈ s) : j ∈ insert i s := mem_insert_of_mem hj
    rw [prod_insert hi,prod_insert hi]
    rcases s.eq_empty_or_nonempty with h'|h'
    · simpa [h'] using hg i h
    have ht := ih h' (fun j hj => hf j (he j hj)) (fun j hj => hg j (he j hj))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.le (hf i h))
      (mul_lt_mul_of_pos_right (hg i h) (lt_of_le_of_lt
        (prod_nonneg fun j hj => hf j (he j hj)) ht))

open Bi in
theorem triangle_free_strict (h : ∀ i ∈ s, EvenTo 10 (G.deg s i))
    (hf : G.Free s) (he : (G.edges s).Nonempty) : (G.count s:ℝ) < G.rhs s := by
  let u := Four.start G s
  let f (i) := rate (G.deg s i)
  have ht : (∏ e ∈ G.edges s, link G s u e.1 e.2) <
      ∏ e ∈ G.edges s, f e.1 * f e.2 := by
    apply all_strict he (fun _ _ => B_nn _ _ _ _)
    intro e he
    obtain ⟨⟨hi,hj⟩,_,ha⟩ := G.mem_edges.mp he
    exact pair (h _ hi) (h _ hj) (System.adj_pos hj (G.sym ha)) (System.adj_pos hi ha)
  have hc (i) (hi : i ∈ s) : iso G s u i * f i ^ G.deg s i = c (G.deg s i) * 4 := by
    by_cases hz : G.deg s i = 0
    · norm_num [iso,hz,u,Four.start,wt,Weight.get,initial,Color,Fin.sum_univ_succ,c,tour]
    rw [iso,ite_eq_right hz,one_mul,show f i = rate (G.deg s i) from rfl,rate_pow (h i hi) (by omega),mul_comm]
  have hp (i) (_ : i ∈ s) : 0 < iso G s u i := by
    unfold iso
    split
    · simp [wt,u,Four.start,initial,Weight.get,Color,Fin.sum_univ_succ]; positivity
    exact one_pos
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (4:ℝ)^s.card)
  apply (Four.upper h).trans_lt
  apply (reverse_sidorenko hf u).trans_lt
  rw [G.endpoint] at ht
  have hk := mul_lt_mul_of_pos_left ht (prod_pos hp)
  rw [← prod_mul_distrib (f := iso G s u) (g := fun i => f i ^ G.deg s i),
    prod_congr rfl hc,prod_mul_distrib,prod_const] at hk
  exact hk

/-- The non-strict version includes edgeless graphs. -/
theorem triangle_free (h : ∀ i ∈ s, EvenTo 10 (G.deg s i))
    (hf : G.Free s) : (G.count s:ℝ) ≤ G.rhs s := by
  by_cases he : (G.edges s).Nonempty
  · exact (triangle_free_strict h hf he).le
  apply (degree_six (G := G) (s := s) ?_).1
  intro i hi
  have hn : G.N s i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨hj',ha⟩ := G.mem_N.mp hj
    rcases lt_or_ge i j with hij|hij
    · exact he ⟨(i,j),G.mem_edges.mpr ⟨⟨hi,hj'⟩,hij,ha⟩⟩
    exact he ⟨(j,i),G.mem_edges.mpr ⟨⟨hj',hi⟩,hij.lt_of_ne (by rintro rfl; exact G.irr _ ha),G.sym ha⟩⟩
  simp [EvenTo, Graph.deg,hn]

end
end SchrijverEulerianOrientations
