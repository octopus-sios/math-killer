import Conjectures.TuzaFive.Drift

/-! ## A multiscale fractional cover with few underpaid triangles -/
open Finset TuzaBound
open scoped Classical
noncomputable section
namespace TuzaFive
namespace Smooth
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : Ed V} {w : Ed V → ℝ}
  {l d : ℝ} {a b e : Sym2 V} {T : Ed V}

theorem Best.score_le (h : Best G w l d) (p : Param l d) :
    score G w l d ≤ mass G w := by
  have t : gain G w l d ≤ mass G w := by
    unfold gain mass
    rw [sum_sub_distrib]
    exact (sub_le_self _ (sum_nonneg fun i _ => toll_nn p.pos _)).trans
      (sub_le_self _ (sum_nonneg fun _ _ => mul_nonneg p.lp.le (sq_nonneg _)))
  have b : 0 ≤ mass G w := sum_nonneg fun i _ => (h.unit i).1
  unfold score
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left t p.scale.le).trans
      (mul_le_of_le_one_left b (by linarith [p.pos])))

theorem champion (G : Ed V) (p : Param l d) :
    ∃ H ⊆ G, ∃ w, Best H w l d ∧
      ∀ F ⊆ G, ∀ u, UnitW u → score F u l d ≤ score H w l d := by
  choose v hv using (fun F : Ed V => best_ex F l d)
  obtain ⟨H,h,m⟩ := exists_max_image G.powerset (fun F => score F (v F) l d) ⟨∅,by simp⟩
  refine ⟨H,mem_powerset.mp h,v H,hv H,?_⟩
  intro F s u a
  exact (sub_le_sub (mul_le_mul_of_nonneg_left ((hv F).opt u a) p.scale.le) (le_refl (pk F : ℝ))).trans
    (m F (mem_powerset.mpr s))

theorem dyadic (G : Ed V) (pos : 0 < (#G : ℝ)) (p : Param l d)
    {m : ℕ} (big : 8 < m*d^2) :
    ∃ L : ℝ, Param L d ∧ L ≤ 2^m*l ∧
      ∀ w, UnitW w → score G w L d ≤ d * #G := by
  let l' (i : ℕ) := 2^i*l
  have q (i) : Param (l' i) d := by
    have le : l ≤ l' i := le_mul_of_one_le_left p.lp.le (one_le_pow₀ (by norm_num))
    exact ⟨p.pos,p.tiny,p.big.trans le,p.safe.trans (mul_le_mul_of_nonneg_right le (sq_nonneg d))⟩
  choose H sub w best mx using (fun i : ℕ => champion G (q i))
  let Z i := score (H i) (w i) (l' i) d
  let b := d^2 * #G / 8
  obtain ⟨i,r,top⟩ := exists_max_image (range (m+1)) (fun i => Z i + (i:ℝ)*b)
    ⟨m,mem_range.mpr (by omega)⟩
  have hi : i ≤ m := Nat.le_of_lt_succ (mem_range.mp r)
  have nonneg : 0 ≤ Z m := by
    have a : UnitW (fun _ : Ed V => 0) := fun _ => ⟨le_rfl,zero_le_one⟩
    have u := mx m ∅ (empty_subset _) _ a
    have eq : trianglesOn (∅ : Ed V) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨e,he⟩ := trianglesOn_nonempty ht
      exact notMem_empty e ((mem_trianglesOn.mp ht).2 he)
    have pk0 : pk (∅ : Ed V) = 0 := by
      obtain ⟨P,hP⟩ := exists_maximumPacking (trianglesOn (∅ : Ed V))
      have z := card_le_card hP.1.1
      rw [eq,card_empty] at z
      exact hP.card_eq.symm.trans (Nat.eq_zero_of_le_zero z)
    exact le_trans (by simp [score,gain,eq,pk0]) u
  cases i with
  | zero =>
    have h := top m (mem_range.mpr (by omega))
    have upper : Z 0 ≤ #G := ((best 0).score_le (q 0)).trans
      (((best 0).limit (q 0)).trans (Nat.cast_le.mpr (card_le_card (sub _))))
    simp only [Nat.cast_zero,zero_mul,add_zero] at h
    unfold b at h
    exfalso
    linarith only [upper,h,nonneg,mul_lt_mul_of_pos_right big pos]
  | succ i =>
    have cmp := top i (mem_range.mpr (by omega))
    have alt : score (H (i+1)) (w (i+1)) (l' i) d ≤ Z i :=
      mx i _ (sub _) _ (best _).unit
    let W := w (i+1)
    let D := H (i+1)
    have step : score D W (l' i) d =
        Z (i+1) + (1-30*d) * tax D W (l' (i+1)) / 2 := by
      have eq : l' (i+1) = 2*l' i := by unfold l';rw [pow_succ];ring
      change score D W _ _ = score D W (l' (i+1)) _ + _
      unfold score gain tax
      rw [eq,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
      ring
    have drop : (1-30*d)*tax D W (l' (i+1)) ≤ 2*b := by
      push_cast at cmp
      change score D W _ _ ≤ _ at alt
      linarith only [step,cmp,alt]
    have core : Best D W (l' (i+1)) d := best _
    have dt := core.drift_tax (q (i+1)) (fun F a => mx _ _ (a.trans (sub _)) W core.unit)
    have nn : 0 ≤ tax D W (l' (i+1)) :=
      sum_nonneg fun t _ => mul_nonneg (q _).lp.le (sq_nonneg _)
    have low : 1/2 ≤ 1-30*d := by linarith [p.tiny]
    have size : mass D W ≤ d * #G := by
      apply le_of_mul_le_mul_left _ p.pos
      unfold b at drop
      linarith only [drop,dt,mul_le_mul_of_nonneg_right low nn,mul_nonneg (sq_nonneg d) pos.le]
    refine ⟨l' (i+1),q _,mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi)
      p.lp.le,fun u t => ?_⟩
    exact (mx (i+1) _ (Subset.refl _) u t).trans ((core.score_le (q _)).trans size)

theorem prices (G : Ed V) (pos : 0 < (#G : ℝ)) (p : Param l d)
    {m : ℕ} (big : 8 < m*d^2) :
    ∃ L : ℝ, Param L d ∧ L ≤ 2^m*l ∧ ∃ w, Best G w L d ∧
      ∑ e ∈ G, rate G w d e ≤ (pk G : ℝ) + 31*d * #G := by
  obtain ⟨L,q,b,t⟩ := dyadic G pos p big
  obtain ⟨w,h⟩ := best_ex G L d
  refine ⟨L,q,b,w,h,?_⟩
  have a := t w h.unit
  unfold score at a
  have k := (h.charge_le q).trans (h.limit q)
  linarith only [a,mul_le_mul_of_nonneg_left (h.refund q) q.scale.le,
    mul_le_mul_of_nonneg_left k q.pos.le]

end Smooth
end TuzaFive
end
