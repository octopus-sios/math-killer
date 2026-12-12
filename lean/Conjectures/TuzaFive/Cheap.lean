import Conjectures.TuzaFive.Prices
import Conjectures.TuzaFive.Reduction
import Conjectures.TuzaFive.Lower

/-! ## Few deficient triangles, globally and locally -/
open Finset TuzaBound
open scoped Classical
noncomputable section
namespace TuzaFive
namespace Smooth
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : Ed V} {w : Ed V → ℝ}
  {l d : ℝ} {a b e : Sym2 V} {T : Ed V}

variable {g : Sym2 V → ℝ}
def Cheap (H : Ed V) (g : Sym2 V → ℝ) :=
  ∀ x y z, s(x,y) ∈ H → s(x,z) ∈ H → s(y,z) ∈ H →
    g s(x,y) + g s(x,z) + g s(y,z) < 1

def Clean (G : Ed V) (g : Sym2 V → ℝ) (err : ℝ) :=
  ∀ H ⊆ G, Cheap H g → (cv G : ℝ) + #H ≤ #G + err

def Thin (G : Ed V) (g : Sym2 V → ℝ) (err : ℝ) :=
  ∀ x H, H ⊆ G → (∀ y z, s(y,z) ∈ H → s(x,y) ∈ G ∧ s(x,z) ∈ G ∧
    g s(x,y) + g s(x,z) + g s(y,z) < 1) → (#H : ℝ) ≤ err

def inflate (G : Ed V) (w : Ed V → ℝ) (d : ℝ) (e : Sym2 V) := (1+2*d)*rate G w d e

theorem Best.underpaid (h : Best G w l d) (p : Param l d) {x y z}
    (a : s(x,y) ∈ G) (b : s(x,z) ∈ G) (c : s(y,z) ∈ G) (s : Simple G)
    (low : inflate G w d s(x,y) + inflate G w d s(x,z) + inflate G w d s(y,z) < 1) :
    d ≤ 2*l*w (triangleEdges x y z) := by
  have t : triangleEdges x y z ∈ trianglesOn G :=
    mem_trianglesOn.mpr ⟨isTriangle_triangleEdges (s.ne a) (s.ne b) (s.ne c),
      by simp [triangleEdges,insert_subset_iff,a,b,c]⟩
  have q := h.dual p t
  have n : s(x,y) ∉ ({s(x,z),s(y,z)} : Ed V) := by
    have := s.ne a;have := s.ne b;have := s.ne c
    simp only [mem_insert,mem_singleton,Sym2.eq_iff];tauto
  have ne : s(x,z) ≠ s(y,z) := fun r => s.ne a (Sym2.congr_left.mp r)
  rw [triangleEdges,sum_insert n,sum_pair ne] at q
  unfold inflate at low
  have r := mul_le_mul_of_nonneg_left q (show 0 ≤ 1+2*d by linarith [p.pos])
  by_contra! i
  unfold triangleEdges at i
  nlinarith only [r,low,mul_lt_mul_of_pos_left i (show 0 < 1+2*d by linarith [p.pos]),
    mul_le_mul_of_nonneg_right p.tiny p.pos.le,p.pos]

theorem Best.few (h : Best G w l d) (p : Param l d) (s : Simple G)
    (sub : H ⊆ G) (low : Cheap H (inflate G w d)) :
    #(trianglesOn H) * d ≤ 2*l * (#G : ℝ) := by
  have u (T) (ht : T ∈ trianglesOn H) : d ≤ 2*l*w T := by
    obtain ⟨⟨x,y,z,_,_,_,rfl⟩,a⟩ := mem_trianglesOn.mp ht
    simp only [triangleEdges,insert_subset_iff,singleton_subset_iff] at a
    exact h.underpaid p (sub a.1) (sub a.2.1) (sub a.2.2) s (low _ _ _ a.1 a.2.1 a.2.2)
  have := sum_le_sum u
  rw [sum_const,nsmul_eq_mul,← mul_sum] at this
  have t : mass H w ≤ mass G w :=
    sum_le_sum_of_subset_of_nonneg (trianglesOn_mono sub) (fun i _ _ => (h.unit i).1)
  exact this.trans (mul_le_mul_of_nonneg_left (t.trans (h.limit p)) (by linarith [p.lp]))

theorem Best.thin (h : Best G w l d) (p : Param l d) (s : Simple G)
    (n : 4*l ≤ d*d*Fintype.card V) :
    Thin G (inflate G w d) (d*(Fintype.card V:ℝ)^2) := by
  classical
  intro x H sub low
  let R := trianglesOn G
  let C := R.filter (fun t => ∃ e ∈ t, e ∈ hub G x)
  let T (e : Sym2 V) := insert e (star x e.toFinset)
  have te (y z : V) : T s(y,z) = triangleEdges x y z := by
    ext i
    simp only [T,star,mem_triangleEdges,mem_insert,mem_image,Sym2.mem_toFinset,Sym2.mem_iff]
    constructor
    · rintro (k | ⟨j,rfl|rfl,rfl⟩) <;> tauto
    rintro (rfl|rfl|rfl)
    · exact .inr ⟨y,.inl rfl,rfl⟩
    · exact .inr ⟨z,.inr rfl,rfl⟩
    exact .inl rfl
  have info (e) (m : e ∈ H) : T e ∈ C ∧ d ≤ 2*l*w (T e) ∧ (T e \ hub G x = {e}) := by
    induction e using Sym2.ind with
    | _ y z =>
      obtain ⟨a,b,t⟩ := low _ _ m
      have c := sub m
      have n := s.ne a;have r := s.ne b
      rw [te]
      refine ⟨mem_filter.mpr ⟨mem_trianglesOn.mpr ⟨isTriangle_triangleEdges n r (s.ne c),
        by simp [triangleEdges,insert_subset_iff,a,b,c]⟩,_,by simp,hub_iff.mpr ⟨a,.inl rfl⟩⟩,
        h.underpaid p a b c s t,?_⟩
      have in1 : s(x,y) ∈ hub G x := hub_iff.mpr ⟨a,.inl rfl⟩
      have in2 : s(x,z) ∈ hub G x := hub_iff.mpr ⟨b,.inl rfl⟩
      have out : s(y,z) ∉ hub G x := by simp [hub_iff,n.symm,r.symm]
      ext i
      simp only [mem_sdiff,mem_triangleEdges,mem_singleton]
      grind only
  have inj : Set.InjOn T H := by
    intro e a i b eq
    have u := (info _ a).2.2; have v := (info _ b).2.2
    rw [eq,v] at u; exact (singleton_inj.mp u).symm
  have count : (#H : ℝ)*d ≤ 2*l * ∑ t ∈ C, w t := by
    have k := sum_le_sum (s := H) (fun i hi => (info i hi).2.1)
    rw [sum_const,nsmul_eq_mul,← mul_sum,← sum_image inj] at k
    exact k.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr (fun i hi => (info _ hi).1))
        (fun i _ _ => (h.unit i).1)) (by linarith [p.lp]))
  have up : ∑ t ∈ C, w t ≤ ∑ e ∈ hub G x, load G w e := by
    unfold load
    rw [sum_comm]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show C ⊆ R from filter_subset _ _)
      (fun t _ _ => sum_nonneg fun _ _ => ite_nonneg (h.unit t).1 le_rfl))
    apply sum_le_sum
    intro t ht
    obtain ⟨e,he,eh⟩ := (mem_filter.mp ht).2
    exact le_trans (ite_eq_left he |>.ge) (single_le_sum (s := hub G x)
      (f := fun i => if i ∈ t then w t else 0) (fun _ _ => ite_nonneg (h.unit t).1 le_rfl) eh)
  have lim := sum_le_card_nsmul (hub G x) (load G w) 2
    (fun e _ => (h.capacity p _).trans (by linarith [p.tiny]))
  rw [nsmul_eq_mul,hub_card] at lim
  have a : (q G x : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ (nb G x)
  apply le_of_mul_le_mul_right _ p.pos
  have u : ∑ t ∈ C, w t ≤ 2 * Fintype.card V := by linarith
  linarith only [count,mul_le_mul_of_nonneg_left u p.lp.le,
    mul_le_mul_of_nonneg_right n (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

end Smooth
end TuzaFive
end
