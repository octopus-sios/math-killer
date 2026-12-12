import Conjectures.TuzaFive.Stationary

/-! ## Controlling off-triangle price erosion -/
open Finset TuzaBound
open scoped Classical
noncomputable section
namespace TuzaFive
namespace Smooth
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : Ed V} {w : Ed V → ℝ}
  {l d : ℝ} {a b e : Sym2 V} {T : Ed V}

variable {A : Ed V}

def killed (G A : Ed V) := trianglesOn G \ trianglesOn (G \ A)

theorem killed_sub (G A : Ed V) : killed G A ⊆ trianglesOn G := sdiff_subset

theorem killed_hit (h : T ∈ killed G A) : ∃ e ∈ T, e ∈ A := by
  obtain ⟨t,n⟩ := mem_sdiff.mp h
  obtain ⟨tri,s⟩ := mem_trianglesOn.mp t
  by_contra! no
  exact n (mem_trianglesOn.mpr ⟨tri,fun e he => mem_sdiff.mpr ⟨s he,no e he⟩⟩)

theorem shared_eq {U : Ed V} {l' : Sym2 V} (t : IsTriangle T) (u : IsTriangle U)
    (a : e ∈ T) (b : e ∈ U) (x : l' ∈ T) (y : l' ∈ U) (ne : e ≠ l') : T = U := by
  obtain ⟨z,h,k⟩ := t.edges_incident a x
  obtain ⟨i,rfl⟩ := Sym2.mem_iff_exists.mp h
  obtain ⟨j,rfl⟩ := Sym2.mem_iff_exists.mp k
  have ij : i ≠ j := fun r => ne (Sym2.congr_right.mpr r)
  exact (t.eq_of_spokes (t.ne_of_mem a) (t.ne_of_mem x) ij a x).trans
    (u.eq_of_spokes (t.ne_of_mem a) (t.ne_of_mem x) ij b y).symm

theorem killed_degree (ha : A ∈ trianglesOn G) (he : e ∉ A) :
    #((killed G A).filter (fun t => e ∈ t)) ≤ 3 := by
  classical
  rw [← trianglesOn_card ha]
  let F := (killed G A).filter (fun t => e ∈ t)
  have ex (t : ↥F) : ∃ i ∈ (t : Ed V), i ∈ A := killed_hit (mem_filter.mp t.property).1
  choose i m n using ex
  rw [← card_attach]
  apply card_le_card_of_injOn i (fun t _ => n t)
  intro x _ y _ eq
  have tri (t : ↥F) := (mem_trianglesOn.mp (killed_sub G A (mem_filter.mp t.property).1)).1
  exact Subtype.ext (shared_eq (tri x) (tri y) (mem_filter.mp x.property).2
    (mem_filter.mp y.property).2 (m x) (eq.symm ▸ m y) (fun r => he (r.symm ▸ n x)))

def loss (G A : Ed V) (w : Ed V → ℝ) (e : Sym2 V) : ℝ :=
  ∑ t ∈ killed G A, if e ∈ t then w t else 0

theorem loss_eq (G A : Ed V) (w : Ed V → ℝ) (e : Sym2 V) :
    loss G A w e + load (G \ A) w e = load G w e :=
  sum_sdiff (trianglesOn_mono sdiff_subset)

theorem Best.small_loss (h : Best G w l d) (p : Param l d) (ha : A ∈ trianglesOn G)
    (he : e ∉ A) : loss G A w e ≤ 2*d^2 := by
  have bound : 2*l*loss G A w e ≤ 3 := by
    rw [loss,← sum_filter,mul_sum]
    have t := sum_le_card_nsmul ((killed G A).filter (fun t => e ∈ t)) (fun t => 2*l*w t) 1
      (fun t ht => h.light p (killed_sub G A (mem_filter.mp ht).1))
    rw [nsmul_eq_mul,mul_one] at t
    exact t.trans (by exact_mod_cast killed_degree ha he)
  nlinarith [p.safe,p.lp]

theorem Best.toll_loss (h : Best G w l d) (p : Param l d) (ha : A ∈ trianglesOn G) :
    ∑ t ∈ killed G A, w t * (∑ e ∈ t \ A, (rate G w d e - d)) ≤
      (∑ e ∈ G, toll d (load G w e)) - ∑ e ∈ G \ A, toll d (load (G \ A) w e) := by
  have z : ∑ t ∈ killed G A, w t * (∑ e ∈ t \ A, (rate G w d e - d)) =
      ∑ e ∈ G \ A, loss G A w e * (rate G w d e - d) := by
    have eq (t) (ht : t ∈ killed G A) :
        w t * (∑ e ∈ t \ A, (rate G w d e - d)) =
        ∑ e ∈ G \ A, (if e ∈ t then w t else 0) * (rate G w d e - d) := by
      simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,mul_sum]
      have sub := (mem_trianglesOn.mp (killed_sub G A ht)).2
      have : (G \ A) ∩ t = t \ A := by ext i; simp;have : i ∈ t → i ∈ G := fun h => sub h; tauto
      rw [this]
    rw [sum_congr rfl eq,sum_comm]
    simp only [loss,sum_mul]
  rw [z,le_sub_iff_add_le,← sum_add_distrib]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show G \ A ⊆ G from sdiff_subset) (fun _ _ _ => toll_nn p.pos _))
  apply sum_le_sum
  intro i hi
  have n : 0 ≤ loss G A w i := sum_nonneg fun t _ => ite_nonneg (h.unit t).1 le_rfl
  have m := h.small_loss p ha (mem_sdiff.mp hi).2
  have b := toll_step p.pos (load G w i) (-loss G A w i)
  rw [show load G w i + -loss G A w i = load (G \ A) w i by linarith [loss_eq G A w i]] at b
  have t : (-loss G A w i)^2/(2*d) ≤ loss G A w i*d := by
    have := p.pos
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left m n]
  unfold rate
  linarith

end Smooth
end TuzaFive
end
