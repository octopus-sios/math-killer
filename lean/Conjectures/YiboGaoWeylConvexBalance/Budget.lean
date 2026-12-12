import Conjectures.YiboGaoWeylConvexBalance.Numbers

namespace YiboGaoWeylConvexBalance.Diagram

/-! Local consequences of strict superharmonicity. The cost of
a neighbour is at least half the vertex weight, or at least the
whole weight across a multiple edge. -/

noncomputable section
open Real Finset

lemma bond_le {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b ∨ b = 0) : bond a ≤ bond b := by
  have p : (1 : ℝ) ≤ a := by exact_mod_cast ha
  unfold bond
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (div_le_self pi_pos.le p)
  rcases h with l|rfl
  · exact div_le_div_of_nonneg_left pi_pos.le (by linarith) (by exact_mod_cast l)
  simp; positivity

lemma unit_bond {m : ℕ} (h : m ≠ 1) (k : m ≠ 2) : 1 ≤ bond m := by
  have := bond_le (a := 3) (b := m) (by decide) (by omega)
  norm_num [bond,cos_pi_div_three] at this
  exact this

lemma multi_bond {m : ℕ} (h : m ≠ 1) (k : m ≠ 2) (l : m ≠ 3) :
    2 ≤ bond m ^ 2 := by
  have := bond_le (a := 4) (b := m) (by decide) (by omega)
  norm_num only [bond,Nat.cast_ofNat,cos_pi_div_four] at this
  unfold bond
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),sqrt_nonneg (2 : ℝ)]

lemma five_bond : 13 / 5 ≤ bond 5 ^ 2 := by
  norm_num only [bond,Nat.cast_ofNat,cos_pi_div_five]
  have h : (11 : ℝ) / 5 ≤ √5 := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num),sqrt_nonneg (5 : ℝ)]
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

lemma six_bond {m : ℕ} (h : 6 ≤ m ∨ m = 0) : 3 ≤ bond m ^ 2 := by
  have := bond_le (a := 6) (b := m) (by decide) h
  norm_num only [bond,Nat.cast_ofNat,cos_pi_div_six] at this
  unfold bond
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),sqrt_nonneg (3 : ℝ)]

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def Adj (M : CoxeterMatrix B) (i j : B) := i ≠ j ∧ M i j ≠ 2

variable {i j k l : B}

lemma Adj.symm (e : Adj M i j) : Adj M j i :=
  ⟨Ne.symm e.1,by rw [M.symmetric]; exact e.2⟩

lemma Adj.one (e : Adj M i j) : 1 ≤ c M i j := by
  have := M.off_diagonal i j e.1
  rw [c,if_neg this]
  exact unit_bond this e.2

lemma Adj.multi (e : Adj M i j) (h : M i j ≠ 3) : 2 ≤ c M i j ^ 2 := by
  have := M.off_diagonal i j e.1
  rw [c,if_neg this]
  exact multi_bond this e.2 h

lemma c_nn (M : CoxeterMatrix B) (i j : B) : 0 ≤ c M i j := by
  by_cases e : i = j
  · simp [e]
  by_cases f : M i j = 2
  · rw [c_comm M f]
  exact zero_le_one.trans (Adj.one ⟨e,f⟩)

structure Budget (M : CoxeterMatrix B) where
  x : B → ℝ
  pos : ∀ i, 0 < x i
  bound : ∀ (i : B) (s : Finset B), ∑ j ∈ s, c M i j * x j < 2 * x i

theorem hasBudget [Finite W] [Fintype B] (cs : CoxeterSystem M W) : Nonempty (Budget M) := by
  obtain ⟨x,h,g⟩ := weights M cs
  have b (i : B) (s : Finset B) : ∑ j ∈ s, c M i j * x j < 2 * x i :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => mul_nonneg (c_nn M i j) (h j))) (g i)
  refine ⟨x,fun i => ?_,b⟩
  have := b i ∅; rw [sum_empty] at this; linarith

namespace Budget

variable (q : Budget M)

def fee (i j : B) := c M i j * q.x j

lemma single (i j : B) : q.fee i j < 2 * q.x i := by
  simpa [fee] using q.bound i {j}

lemma pair (i : B) (ne : j ≠ k) : q.fee i j + q.fee i k < 2 * q.x i := by
  classical
  simpa [fee,ne] using q.bound i {j,k}

lemma triple (i : B) (a : j ≠ k) (b : j ≠ l) (d : k ≠ l) :
    q.fee i j + (q.fee i k + q.fee i l) < 2 * q.x i := by
  classical
  simpa [fee,a,b,d] using q.bound i {j,k,l}

lemma base (e : Adj M i j) : q.x j ≤ q.fee i j :=
  le_mul_of_one_le_left (q.pos _).le e.one

lemma reverse_lt (e : Adj M i j) : c M i j ^ 2 * q.x i < 2 * q.fee i j := by
  have l := q.single j i
  unfold fee at *
  rw [c_symm M j i] at l
  nlinarith [mul_lt_mul_of_pos_left l (zero_lt_one.trans_le e.one)]

lemma half (e : Adj M i j) : q.x i < 2 * q.fee i j :=
  (q.base e.symm).trans_lt ((q.single _ _).trans_le (by linarith [q.base e]))

lemma heavy (e : Adj M i j) (h : M i j ≠ 3) : q.x i < q.fee i j := by
  linarith [q.reverse_lt e,mul_le_mul_of_nonneg_right (e.multi h) (q.pos i).le]

/-- Once a parent spends a full unit, only a simple chain can follow. -/
lemma forward (h : q.x i ≤ q.fee i j) (e : Adj M i k) (ne : k ≠ j) :
    M i k = 3 ∧ q.x k < q.x i := by
  have p := q.pair i ne
  exact ⟨by by_contra no; linarith [q.heavy e no],by linarith [q.base e]⟩

lemma unique (h : q.x i ≤ q.fee i j) (e : Adj M i k) (f : Adj M i l)
    (nk : k ≠ j) (nl : l ≠ j) : k = l := by
  by_contra ne
  linarith [q.triple i ne nk nl,q.half e,q.half f]

lemma parent (h : q.x i ≤ q.fee i j) (f : q.x i ≤ q.fee i k) : j = k := by
  by_contra ne
  linarith [q.pair i ne]

end Budget
end

end YiboGaoWeylConvexBalance.Diagram
