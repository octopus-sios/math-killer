import Conjectures.Schrijver.Filter
import Conjectures.Schrijver.Five

/-! Regular degree eight and ten, including equality. -/
namespace SchrijverEulerianOrientations
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] {G : Graph V} {s : Finset V} {d : ℕ}

namespace Graph

omit [Fintype V] in
theorem clear_of_no_block (hm : G.Small s d)
    (hn : ∀ w ∈ s, (∀ i ∈ s, G.deg s i ≤ G.deg s w) → ¬ Hex.Complete G (G.block s w)) :
    G.Clear s d := by
  intro t ht hc
  by_contra! h
  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < t.card)
  have he : t ⊆ G.block s w := by
    intro x hx
    by_cases hwx : w=x
    · exact mem_insert.mpr (.inl hwx.symm)
    exact mem_insert_of_mem (G.mem_N.mpr ⟨ht hx,hc _ hw _ hx hwx⟩)
  have hb := card_le_card he
  rw [block_card] at hb
  have hd := hm _ (ht hw)
  have hq : t = G.block s w := eq_of_subset_of_card_le he (by rw [block_card]; omega)
  apply hn w (ht hw) (fun i hi => (hm i hi).trans (by omega))
  rwa [← hq]

end Graph

theorem credit_gap {r p q : ℝ} {n i : ℕ}
    (hr : 0 < r) (hr' : r ≤ 1) (hp : 0 ≤ p) (hq : 0 < q)
    (hg : p^d * r < q^d) (hn : 0 < n) (hi : n ≤ d*i) :
    p^n * r^((d+1)*i) < q^n * r^n := by
  apply lt_of_pow_lt_pow_left₀ d (by positivity)
  have hh : (p^d*r)^n * r^(n*d) < (q^d)^n * r^(n*d) :=
    mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hg (by positivity) hn.ne') (by positivity)
  rw [mul_pow,← pow_mul,mul_assoc,← pow_add,← pow_mul,mul_comm d n] at hh
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  apply lt_of_le_of_lt _ hh
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one hr.le hr'
  calc
    _ = (d+1)*n := by ring
    _ ≤ (d+1)*(d*i) := Nat.mul_le_mul_left _ hi
    _ = _ := by ring

namespace Five

def nonePinned : Pins := ⟨0,0,0,0,0⟩

theorem budget_gap (h : Large d) :
    (price d d nonePinned:ℝ)^d * (99/100) < ((987:ℝ)^(d/2)*5*c d)^d := by
  have hp := c_pos (show EvenTo 10 d by rcases h with rfl|rfl <;> decide)
  apply lt_of_pow_lt_pow_left₀ (d+1) (by positivity)
  rw [mul_pow,← pow_mul _ d,← pow_mul _ d, mul_comm d (d+1),pow_mul,pow_mul,mul_pow _ (c d),c_pow]
  rcases h with rfl|rfl
  · rw [show price 8 8 nonePinned = 25106708970413 by decide +kernel]
    norm_num [tour]
  · rw [show price 10 10 nonePinned = 43874067142008295 by decide +kernel]
    norm_num [tour]

theorem strict_graph (h : Large d) (hd : ∀ v ∈ s, G.deg s v = d) (hs : s.Nonempty)
    (hn : ∀ w ∈ s, (∀ i ∈ s, G.deg s i ≤ G.deg s w) → ¬ Hex.Complete G (G.block s w)) :
    (G.count s : ℝ) < G.rhs s := by
  have h4 : 4 ≤ d := by omega
  have hm : G.Small s d := fun v hv => (hd v hv).le
  obtain ⟨I,hi,hn',hc⟩ := Graph.independence h4 hm (Graph.clear_of_no_block hm hn)
  have he : G.high s d = s := filter_true_of_mem hd
  let u := fun (_:V) => nonePinned
  have hv : (sys h).Valid G s u := by
    intro i hi
    rw [hd i hi]
    change 0 + d = d
    omega
  have hb := System.saving (save h) hv hv hm (by omega)
    (I := I) (by rw [he]; exact hi) hn'
  have hx : (sys h).budget G s u = (price d d nonePinned:ℝ)^s.card := by
    rw [System.budget,← prod_const]
    apply prod_congr rfl
    intro i hi
    rw [System.cost,hd i hi]
    rfl
  rw [he,hx] at hb
  let q := (987:ℝ)^(d/2)*5
  have hp := c_pos (show EvenTo 10 d by rcases h with rfl|rfl <;> decide)
  have hgap := credit_gap (by norm_num : (0:ℝ)<99/100) (by norm_num)
    (Nat.cast_nonneg _) (by positivity) (budget_gap h) (card_pos.mpr hs) (i := I.card) hc
  have ha := filter_bound (G := G) (s := s) (by intro i hi; rw [hd i hi]; omega)
  rw [prod_congr rfl (fun i hi => show (987:ℝ)^(G.deg s i/2)*5 = q by rw [hd i hi]),
    prod_const] at ha
  have hz : (G.count s:ℝ) * q^s.card ≤ (sys h).Z G s u := by
    convert ha using 1
    unfold System.Z
    apply Graph.spin_congr
    intro i hi x
    change (get (field nonePinned) x:ℝ) = 1
    fin_cases x <;> norm_num [nonePinned,get,field]
  have hr := lt_of_le_of_lt hz (lt_of_mul_lt_mul_right (hb.trans_lt hgap)
    (by positivity : 0 ≤ ((99:ℝ)/100)^s.card))
  rw [Graph.rhs,prod_congr rfl (fun i hi => congrArg c (hd i hi)),prod_const]
  rw [mul_pow _ (c d),mul_comm (((987:ℝ)^(d/2)*5)^s.card)] at hr
  exact lt_of_mul_lt_mul_right hr (by unfold q; positivity)

end Five

/-- Sharp Schrijver bound for regular graphs in the two higher degrees. -/
theorem regular (h : Five.Large d) (hd : ∀ v ∈ s, G.deg s v = d) : G.Sharp s := by
  have hh : ∀ i ∈ s, EvenTo d (G.deg s i) := by
    intro i hi
    rw [hd i hi]
    unfold EvenTo
    omega
  apply Graph.sharp_restricted (by omega : d ≤ 10) hh
    (fun t => ∀ v ∈ t, G.deg t v = d) hd
  · intro b t hs h i hi
    rw [← hs.rev.deg hi, union_comm]
    exact h i (mem_union_right _ hi)
  intro t ht _
  exact Five.strict_graph h ht

end
end SchrijverEulerianOrientations
