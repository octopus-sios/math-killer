import Conjectures.TuzaFive.Loss

/-! ## Charging the lost potential of a triangle deletion -/
open Finset TuzaBound
open scoped Classical
noncomputable section
namespace TuzaFive
namespace Smooth
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : Ed V} {w : Ed V → ℝ}
  {l d : ℝ} {a b e : Sym2 V} {T : Ed V}

def fee (G : Ed V) (w : Ed V → ℝ) (l d : ℝ) (i : Sym2 V) (T : Ed V) :=
  w T * (l*w T + rate G w d i + 3*d)

def bill (G : Ed V) (w : Ed V → ℝ) (l d : ℝ) (i : Sym2 V) :=
  ∑ t ∈ trianglesOn G, if i ∈ t then fee G w l d i t else 0

theorem fee_nn (p : Param l d) (u : UnitW w) (G : Ed V) (i) (T) :
    0 ≤ fee G w l d i T := by
  have := p.lp; have := (u T).1; have := rate_nn p G w i; have := p.pos
  unfold fee; positivity

theorem bill_nn (p : Param l d) (u : UnitW w) (G : Ed V) (i) :
    0 ≤ bill G w l d i :=
  sum_nonneg fun t _ => ite_nonneg (fee_nn p u G i t) le_rfl

theorem Best.each (h : Best G w l d) (p : Param l d)
    {A : Ed V} (t : T ∈ killed G A) :
    w T - l*w T^2 - w T * (∑ e ∈ T \ A, (rate G w d e - d)) ≤
      ∑ e ∈ A, if e ∈ T then fee G w l d e T else 0 := by
  have ht := killed_sub G A t
  obtain ⟨i,hi,ia⟩ := killed_hit t
  rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  have low : 1 ≤ (#(T ∩ A) : ℝ) := by
    exact_mod_cast card_pos.mpr (show (T ∩ A).Nonempty from ⟨_,mem_inter.mpr ⟨hi,ia⟩⟩)
  have size : (#(T \ A) : ℝ) ≤ 3 := by
    exact_mod_cast (card_le_card sdiff_subset).trans (trianglesOn_card ht).le
  have r : w T = 2*l*w T^2 + w T * ∑ e ∈ T, rate G w d e := by
    rcases (h.unit T).1.eq_or_lt with a|a
    · rw [← a];ring
    linarith only [congrArg (fun x => w T * x) (h.stat p ht a)]
  have split : (∑ e ∈ T \ A, rate G w d e) + (∑ e ∈ T ∩ A, rate G w d e) =
      ∑ e ∈ T, rate G w d e := by
    rw [← sum_union (by simp [disjoint_left];tauto : Disjoint (T \ A) (T ∩ A))]
    congr 1;ext;simp;tauto
  unfold fee
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,sum_add_distrib,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have nn := (h.unit T).1
  have := p.lp;have := p.pos
  linarith only [r,congrArg (fun x => w T*x) split,
    mul_le_mul_of_nonneg_right low (show 0 ≤ l*w T^2 + 3*d*w T by positivity),
    mul_le_mul_of_nonneg_right size (show 0 ≤ w T*d by positivity)]

theorem Best.drift (h : Best G w l d) (p : Param l d)
    {A : Ed V} (ha : A ∈ trianglesOn G) :
    gain G w l d - gain (G \ A) w l d ≤ ∑ e ∈ A, bill G w l d e := by
  have k := sum_le_sum (s := killed G A) (fun _ t => h.each p t)
  rw [sum_sub_distrib,sum_comm (s := killed G A) (t := A)] at k
  have v : (∑ e ∈ A, ∑ t ∈ killed G A, if e ∈ t then fee G w l d e t else 0) ≤
      ∑ e ∈ A, bill G w l d e :=
    sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (killed_sub G A)
      (fun t _ _ => ite_nonneg (fee_nn p h.unit G i t) le_rfl)
  have q : (∑ t ∈ killed G A, (w t - l*w t^2)) +
      (∑ t ∈ trianglesOn (G \ A), (w t - l*w t^2)) =
      ∑ t ∈ trianglesOn G, (w t - l*w t^2) := sum_sdiff (trianglesOn_mono sdiff_subset)
  unfold gain
  linarith only [k,v,q,h.toll_loss p ha]

theorem Best.billing (h : Best G w l d) (p : Param l d) :
    ∑ e ∈ G, bill G w l d e = (1+9*d)*mass G w + tax G w l := by
  have eq (t) (ht : t ∈ trianglesOn G) :
      ∑ e ∈ t, fee G w l d e t =
        (1+9*d)*w t + l*w t^2 := by
    unfold fee
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,trianglesOn_card ht]
    push_cast
    rcases (h.unit t).1.eq_or_lt with a|a
    · rw [← a];ring
    linarith only [congrArg (fun x => w t * x) (h.stat p ht a)]
  have k := incidence (trianglesOn G) G (fun _ ht => (mem_trianglesOn.mp ht).2)
    (fun t e => fee G w l d e t)
  rw [sum_congr rfl eq,sum_add_distrib,← mul_sum] at k
  exact k.symm

def score (G : Ed V) (w : Ed V → ℝ) (l d : ℝ) :=
  (1-30*d)*gain G w l d - pk G

theorem Param.scale (p : Param l d) : 0 < 1-30*d := by linarith [p.tiny]

theorem drift_arith {x y d : ℝ} (p : 0 < d) (_q : d ≤ 1/100) (u : 0 ≤ x) (v : 0 ≤ y)
    (m : x ≤ (1-30*d)*((1+d)*((1+9*d)*x+y))) : d*x ≤ y := by
  have a : (1-30*d)*(1+d) ≤ 1-29*d := by nlinarith
  have b : (1-30*d)*(1+d)*(1+9*d) ≤ 1-d := by
    nlinarith [mul_le_mul_of_nonneg_right a (show 0 ≤ 1+9*d by positivity)]
  linarith only [m,mul_le_mul_of_nonneg_right b u,mul_le_mul_of_nonneg_right
    (a.trans (by linarith : 1-29*d ≤ 1)) v]

theorem Best.drift_tax (h : Best G w l d) (p : Param l d)
    (mx : ∀ H ⊆ G, score H w l d ≤ score G w l d) :
    d * mass G w ≤ tax G w l := by
  have step (A) (ha : A ∈ trianglesOn G) : 1 ≤ (1-30*d)* ∑ e ∈ A, bill G w l d e := by
    have one : 1 ≤ pk A := by
      have m : IsPacking (trianglesOn A) {A} :=
        ⟨singleton_subset_iff.mpr (mem_trianglesOn.mpr ⟨(mem_trianglesOn.mp ha).1,Subset.refl _⟩),by simp⟩
      simpa [pk] using m.card_le
    have k := pk_add (disjoint_left.mpr fun _ q r => (mem_sdiff.mp r).2 q)
      (mem_trianglesOn.mp ha).2 (show G \ A ⊆ G from sdiff_subset)
    have mn : 1 + (pk (G \ A) : ℝ) ≤ pk G := by exact_mod_cast (Nat.add_le_add_right one _).trans k
    have m := mx (G \ A) sdiff_subset
    unfold score at m
    linarith only [mn,m,mul_le_mul_of_nonneg_left (h.drift p ha) p.scale.le]
  have b : mass G w ≤ (1-30*d)* ∑ A ∈ trianglesOn G, w A * ∑ e ∈ A, bill G w l d e := by
    rw [mul_sum]
    exact sum_le_sum (fun A ha => by
      linarith only [mul_le_mul_of_nonneg_left (step A ha) (h.unit A).1])
  have t := sum_le_sum (s := G) fun e _ =>
    mul_le_mul_of_nonneg_right (h.capacity p e) (bill_nn p h.unit G e)
  rw [← mul_sum,h.billing p] at t
  rw [charge] at b
  exact drift_arith p.pos p.tiny (sum_nonneg fun i _ => (h.unit i).1)
    (sum_nonneg fun i _ => mul_nonneg p.lp.le (sq_nonneg _))
    (b.trans (mul_le_mul_of_nonneg_left t p.scale.le))

end Smooth
end TuzaFive
end
