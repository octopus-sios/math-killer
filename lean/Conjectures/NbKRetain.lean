import Conjectures.NbKProfile

/-! A finite resistance bound using only the two scales (within and across)
of a disjoint family. No asymptotic or regularity hypotheses. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false


namespace Net
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}

/-- Total mass outside the regions will only need a crude linear diameter. -/
theorem crude (h : G.Admissible) (s t : V) :
    G.R s t ≤ 6*(Fintype.card V : ℝ) := by
  obtain ⟨J, v, e⟩ := solveUnit h s t
  have step (x y : V) (hy : y ∈ G.N x) : v y - v x ≤ 6 := by
    have le : G.r x y ≤ 1 := by unfold r; linarith [(inv_bounds h x).1, (inv_bounds h y).1]
    have hn := rn h x y
    have he := e.ohm x y hy
    have hu : -6 ≤ J x y := by
      have hh := (abs_le.mp (e.bound h x y hy)).1
      linarith [unit_abs s t]
    linarith only [mul_le_mul_of_nonneg_left hu hn, le, he]
  let P (x : V) := ∃ S : Finset V, x ∈ S ∧ ∀ z ∈ S, v z - v t ≤ 6*(S.card : ℝ)
  have ht : P t := by
    refine ⟨{t}, mem_singleton_self _, fun z hz => ?_⟩
    obtain rfl := mem_singleton.mp hz
    simp
  have hp : ∀ x y, P x → y ∈ G.N x → P y := by
    rintro x y ⟨S,hx,hs⟩ hy
    by_cases hm : y ∈ S
    · exact ⟨S,hm,hs⟩
    refine ⟨insert y S, mem_insert_self _ _, fun z hz => ?_⟩
    rw [card_insert_of_notMem hm, Nat.cast_add, Nat.cast_one]
    rcases mem_insert.mp hz with he | hz
    · subst z; linarith [step x y hy, hs x hx]
    · linarith [hs z hz]
  obtain ⟨S,hs,hS⟩ := G.conn P t ht hp s
  rw [e.drop h]
  exact (hS s hs).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ S)
    (by norm_num))

variable {ι : Type*} [Fintype ι]

/-- m_i(x) is any retained mass assigned to region i, w_i its total.
The constant C bounds resistance inside one region, C+L between any
two retained points. -/
theorem retain (h : G.Admissible) (p : Profile ι) (m : ι → V → ℝ)
    (hm : ∀ i x, 0 ≤ m i x)
    (hw : ∀ i, ∑ x, m i x = p.w i)
    (hd : ∀ x, ∑ i, m i x ≤ G.d x)
    {C L : ℝ} (hc : 0 ≤ C) (hl : 0 ≤ L)
    (within : ∀ i x y, 0 < m i x → 0 < m i y → G.R x y ≤ C)
    (across : ∀ i j x y, 0 < m i x → 0 < m j y → G.R x y ≤ C+L) :
    G.mainTerm ≤ 6*(Fintype.card V : ℝ)*(G.D-p.S) + C*G.D + L*p.F := by
  let B : ℝ := 6*(Fintype.card V : ℝ)
  let b (x : V) := ∑ i, m i x
  have bn (x : V) : 0 ≤ b x := sum_nonneg fun i _ => hm i x
  have bs : ∑ x, b x = p.S := by
    unfold b
    rw [sum_comm]
    exact sum_congr rfl fun i _ => hw i
  have sd : p.S ≤ G.D := bs.ge.trans (sum_le_sum fun x _ => hd x)
  have each (x y : V) (i : ι) :
      m i x * b y * G.R x y ≤ m i x * b y * (C+L) - L * (m i x * m i y) := by
    rcases (hm i x).eq_or_lt with hz | hx
    · simp [← hz]
    rcases (hm i y).eq_or_lt with hz | hy
    · rw [← hz, mul_zero, mul_zero, sub_zero]
      rcases (bn y).eq_or_lt with he | hb
      · simp [← he]
      have hex : ∃ j, 0 < m j y := by
        by_contra! hle
        exact hb.not_ge (sum_nonpos fun j _ => hle j)
      obtain ⟨j,hj⟩ := hex
      exact mul_le_mul_of_nonneg_left (across i j x y hx hj) (mul_nonneg hx.le hb.le)
    have hiy : m i y ≤ b y := single_le_sum (f := fun j => m j y)
      (fun j _ => hm j y) (mem_univ i)
    linarith only [mul_le_mul_of_nonneg_left (within i x y hx hy)
      (mul_nonneg hx.le (bn y)), mul_le_mul_of_nonneg_left hiy (mul_nonneg hl hx.le)]
  have point (x y : V) : G.d x * (G.d y * G.R x y) ≤
      B * (G.d x * G.d y - b x * b y) + b x * b y * (C+L) -
        L * ∑ i, m i x * m i y := by
    have hb : b x * b y ≤ G.d x * G.d y :=
      mul_le_mul (hd x) (hd y) (bn y) (dp h x).le
    have le : b x * b y * G.R x y ≤ b x * b y * (C+L) - L * ∑ i, m i x * m i y := by
      have hh := sum_le_sum (s := univ) (fun i _ => each x y i)
      rw [sum_sub_distrib, ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul, ← mul_sum] at hh
      exact hh
    have hu : G.R x y ≤ B := crude h x y
    linarith only [le, mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hb)]
  have prod (f : V → ℝ) : (∑ x, ∑ y, f x * f y) = (∑ x, f x)^2 := by
    simp only [← mul_sum, ← sum_mul, sq]
  have diag : (∑ x, ∑ y, ∑ i, m i x * m i y) = ∑ i, p.w i ^ 2 := by
    rw [show (∑ x, ∑ y, ∑ i, m i x * m i y) =
      ∑ x, ∑ i, ∑ y, m i x * m i y from sum_congr rfl fun x _ => sum_comm, sum_comm]
    exact sum_congr rfl fun i _ => by rw [prod, hw]
  have hg : G.total G.R ≤ B*(G.D^2-p.S^2) + p.S^2*(C+L) - L*(∑ i, p.w i ^ 2) := by
    have hh := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ)
      (fun y _ => point x y))
    have lhs : (∑ x, ∑ y, G.d x * (G.d y * G.R x y)) = G.total G.R := by
      rw [← G.total_swap G.R]
      simp only [total, mul_sum]
    rw [lhs] at hh
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul] at hh
    rw [diag, bs] at hh
    simpa only [sq, D] using hh
  have bb : 0 ≤ B := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have he : p.S^2 ≤ G.D^2 := pow_le_pow_left₀ p.S_nn sd 2
  have hf := mul_le_mul_of_nonneg_right sd (mul_nonneg hl p.F_nn)
  have hfe := congrArg (fun z => L*z) p.F_eq
  rw [mainTerm, div_le_iff₀ (by linarith [Dp h] : 0 < 2*G.D)]
  change G.total G.R ≤ (B*(G.D-p.S) + C*G.D + L*p.F)*(2*G.D)
  linarith only [hg, hf, hfe, mul_nonneg bb (sq_nonneg (G.D-p.S)),
    mul_le_mul_of_nonneg_left he hc, mul_nonneg hc (sq_nonneg G.D)]

end Net
end NbK
