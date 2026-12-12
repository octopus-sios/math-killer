import Conjectures.TuzaFive.Energy

/-! ## Approximate prices at the smooth optimum -/
open Finset TuzaBound
open scoped Classical
noncomputable section
namespace TuzaFive
namespace Smooth
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : Ed V} {w : Ed V → ℝ}
  {l d : ℝ} {a b e : Sym2 V} {T : Ed V}

structure Param (l d : ℝ) : Prop where
  pos : 0 < d
  tiny : d ≤ 1/100
  big : 1 ≤ l
  safe : 2 ≤ l * d^2

theorem Param.lp (p : Param l d) : 0 < l := lt_of_lt_of_le zero_lt_one p.big

theorem slope {u c x : ℝ} (m : 0 < c) (a : 0 < x)
    (h : ∀ r : ℝ, 0 < r → r ≤ x → r*u ≤ r^2*c) : u ≤ 0 := by
  by_contra! h'
  let r := min x (u/(2*c))
  have p : 0 < r := lt_min a (by positivity)
  have := h r p (min_le_left _ _)
  have q := (le_div_iff₀ (by positivity : 0 < 2*c)).mp (min_le_right x (u/(2*c)))
  change r * (2*c) ≤ u at q
  nlinarith [mul_le_mul_of_nonneg_left q p.le,mul_pos p h']

theorem rate_nn (p : Param l d) (G : Ed V) (w : Ed V → ℝ) (e : Sym2 V) :
    0 ≤ rate G w d e := price_nn p.pos _

theorem Best.dual (h : Best G w l d) (p : Param l d) (ht : T ∈ trianglesOn G) :
    1 ≤ 2*l*w T + ∑ e ∈ T, rate G w d e := by
  by_cases a : w T < 1
  · have aux : ∀ r : ℝ, 0 < r → r ≤ 1-w T →
        r*(1-2*l*w T-∑ e ∈ T, rate G w d e) ≤ r^2*(l+3/(2*d)) := by
      intro r u b
      exact h.perturb p.pos ht r ⟨add_nonneg (h.unit _).1 u.le,by linarith⟩
    have := p.lp; have := p.pos
    linarith [slope (by positivity) (sub_pos.mpr a) aux]
  have := p.big
  nlinarith [sum_nonneg (s := T) (fun e _ => rate_nn p G w e)]

theorem Best.stat (h : Best G w l d) (p : Param l d) (ht : T ∈ trianglesOn G)
    (a : 0 < w T) : 2*l*w T + ∑ e ∈ T, rate G w d e = 1 := by
  have aux : ∀ r : ℝ, 0 < r → r ≤ w T →
      r*(2*l*w T+(∑ e ∈ T, rate G w d e)-1) ≤ r^2*(l+3/(2*d)) := by
    intro r u b
    have := h.perturb p.pos ht (-r) ⟨by linarith,by linarith [(h.unit T).2]⟩
    linarith
  have := p.lp; have := p.pos
  exact le_antisymm (by linarith [slope (by positivity) a aux]) (h.dual p ht)

theorem Best.light (h : Best G w l d) (p : Param l d) (ht : T ∈ trianglesOn G) :
    2*l*w T ≤ 1 := by
  rcases (h.unit T).1.eq_or_lt with a|a
  · simp [← a]
  exact (le_add_of_nonneg_right (sum_nonneg fun e _ => rate_nn p G w e)).trans_eq (h.stat p ht a)

theorem Best.rate_le (h : Best G w l d) (p : Param l d) (e : Sym2 V) :
    rate G w d e ≤ 1 := by
  by_cases k : ∃ t ∈ trianglesOn G, e ∈ t ∧ 0 < w t
  · obtain ⟨t,a,b,c⟩ := k
    have := p.lp
    exact (single_le_sum (f := rate G w d) (fun i _ => rate_nn p G w i) b).trans
      ((le_add_of_nonneg_left (by positivity : 0 ≤ 2*l*w t)).trans_eq (h.stat p a c))
  push Not at k
  have eq : load G w e = 0 := by
    apply sum_eq_zero
    intro i hi
    split
    · exact le_antisymm (k _ hi (by assumption)) (h.unit _).1
    rfl
  simp [rate,price,eq]

theorem Best.capacity (h : Best G w l d) (p : Param l d) (e : Sym2 V) :
    load G w e ≤ 1+d := by
  have t := h.rate_le p e
  unfold rate price at t
  linarith [(div_le_iff₀ p.pos).mp t,le_max_left (load G w e-1) (0:ℝ)]

theorem Best.total (h : Best G w l d) (p : Param l d) :
    2 * tax G w l + (∑ e ∈ G, load G w e * rate G w d e) = mass G w := by
  rw [← charge,tax,mass,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  rcases (h.unit t).1.eq_or_lt with a|a
  · rw [← a];ring
  linarith only [congrArg (fun x => w t * x) (h.stat p ht a)]

theorem Best.limit (h : Best G w l d) (p : Param l d) :
    mass G w ≤ (#G : ℝ) := by
  have t := sum_le_card_nsmul G (load G w) (1+d) (fun e _ => h.capacity p e)
  rw [load_total,nsmul_eq_mul] at t
  nlinarith [mul_le_mul_of_nonneg_left p.tiny (Nat.cast_nonneg (α := ℝ) #G)]

theorem Best.refund (h : Best G w l d) (p : Param l d) :
    ∑ e ∈ G, rate G w d e ≤ gain G w l d := by
  have r : ∑ e ∈ G, rate G w d e + ∑ e ∈ G, toll d (load G w e) ≤
      ∑ e ∈ G, load G w e * rate G w d e := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro e _
    unfold rate toll price
    have := p.pos
    field_simp
    rcases le_total (load G w e-1) 0 with k|k
    · rw [max_eq_right k];nlinarith
    rw [max_eq_left k];nlinarith [sq_nonneg (load G w e-1)]
  have t : 0 ≤ tax G w l := sum_nonneg fun _ _ => mul_nonneg p.lp.le (sq_nonneg _)
  rw [gain,sum_sub_distrib]
  change _ ≤ mass G w - tax G w l - _
  linarith [h.total p]

theorem Best.charge_le (h : Best G w l d) (p : Param l d) :
    ∑ e ∈ G, rate G w d e ≤ mass G w := by
  apply (h.refund p).trans
  unfold gain mass
  rw [sum_sub_distrib]
  exact (sub_le_self _ (sum_nonneg fun i _ => toll_nn p.pos _)).trans
    (sub_le_self _ (sum_nonneg fun i _ => mul_nonneg p.lp.le (sq_nonneg _)))

end Smooth
end TuzaFive
end
