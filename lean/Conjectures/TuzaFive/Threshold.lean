import Conjectures.TuzaFive.Averages
import Conjectures.TuzaFive.Cheap
import Conjectures.TuzaFive.Cut

/-! ## Two threshold cuts force prices towards zero and one half -/
open Finset TuzaBound
open scoped Classical
noncomputable section
namespace TuzaFive
namespace Smooth
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] [Fintype V] {G H : Ed V} {w : Ed V → ℝ}
  {l d : ℝ} {a b e : Sym2 V} {T : Ed V}

variable {g : Sym2 V → ℝ} {err : ℝ}

theorem half_cut (s : Simple G) : ∃ X : Finset V, #G ≤ 2* #(outside G X) := by
  obtain ⟨X,h⟩ := opt_ex G
  have t := sum_le_sum (s := univ) (fun v _ => h.flip s v)
  rw [total_deg (s.mono (show internal G X ⊆ G from sdiff_subset)),
      total_deg (s.mono (show outside G X ⊆ G from inter_subset_left))] at t
  exact ⟨X,by have := cut_size G X;omega⟩

def loScore (a : ℝ) := clip (3*a)
def hiScore (a : ℝ) := clip (6*a-2)
def spend (a : ℝ) := loScore a + hiScore a

theorem Clean.bound (h : Clean G g err) (s : Simple G) (t : ℝ) (p : 0 < t) (u : t ≤ 1) :
    2*((cv G : ℝ)-err) ≤
      (#{e ∈ G | t ≤ loScore (g e)} : ℝ) + #{e ∈ G | 1-t ≤ hiScore (g e)} := by
  let A := G.filter (fun e => t ≤ loScore (g e))
  let D := G.filter (fun e => 1-t ≤ hiScore (g e))
  let Z := G \ A
  let M := A \ D
  have sa : A ⊆ G := filter_subset _ _
  have sub : M ⊆ G := sdiff_subset.trans sa
  obtain ⟨X,hh⟩ := half_cut (s.mono sub)
  let Y := outside M X
  have ms : Y ⊆ M := inter_subset_left
  have small (e) (k : e ∈ Z) : 3*g e < t := by
    obtain ⟨m,n⟩ := mem_sdiff.mp k
    by_contra! r
    exact n (mem_filter.mpr ⟨m,(le_min u r).trans (le_max_right _ _)⟩)
  have mid (e) (k : e ∈ Z ∪ Y) : 6*g e < 3-t := by
    rcases mem_union.mp k with a|a
    · linarith [small e a]
    by_contra! r
    exact (mem_sdiff.mp (ms a)).2 (mem_filter.mpr ⟨sub (ms a),
      (le_min (by linarith : 1-t ≤ 1) (by linarith : 1-t ≤ 6*g e-2)).trans (le_max_right _ _)⟩)
  have cheap : Cheap (Z ∪ Y) g := by
    intro x y z xy xz yz
    have ex : s(x,y) ∈ Z ∨ s(x,z) ∈ Z ∨ s(y,z) ∈ Z := by
      by_contra! k
      have := (mem_outside.mp ((mem_union.mp xy).resolve_left k.1)).2
      have := (mem_outside.mp ((mem_union.mp xz).resolve_left k.2.1)).2
      have := (mem_outside.mp ((mem_union.mp yz).resolve_left k.2.2)).2
      tauto
    have := mid _ xy;have := mid _ xz;have := mid _ yz
    rcases ex with a|a|a <;> linarith [small _ a]
  have dj : Disjoint Z Y := disjoint_left.mpr fun _ m n =>
    (mem_sdiff.mp m).2 (mem_sdiff.mp (ms n)).1
  have a := h (Z ∪ Y) (union_subset sdiff_subset (ms.trans sub)) cheap
  rw [card_union_of_disjoint dj,Nat.cast_add] at a
  have eq : (#Z : ℝ) + #A = #G := by exact_mod_cast card_sdiff_add_card_eq_card sa
  have b : (#A : ℝ) ≤ #D + 2*(#Y:ℝ) := by
    have := card_sdiff_add_card_inter A D
    have := card_le_card (show A ∩ D ⊆ D from inter_subset_right)
    change #(A \ D) ≤ 2* #Y at hh
    exact_mod_cast (show #A ≤ #D + 2* #Y by omega)
  change 2*((cv G:ℝ)-err) ≤ #A+(#D:ℝ)
  linarith only [eq,b,a]

theorem Clean.total (h : Clean G g err) (s : Simple G) :
    2*((cv G : ℝ)-err) ≤ ∑ e ∈ G, spend (g e) :=
  step_avg G (fun e => loScore (g e)) (fun e => hiScore (g e)) _
    (fun _ => ⟨clip_nn _,clip_le _⟩) (fun _ => ⟨clip_nn _,clip_le _⟩) (h.bound s)

def light (G : Ed V) (g : Sym2 V → ℝ) := G.filter (fun e => g e < 1/10)
def middle (G : Ed V) (g : Sym2 V → ℝ) := G.filter (fun e => 1/10 ≤ g e ∧ g e < 3/5)

/-- The integrated rounding cost is 3x below 1/3, 6x-1 in the
middle and 2 above 1/2. Retain the savings away from 0 and 1/2. -/
theorem slack (x : ℝ) (p : 0 ≤ x) :
    spend x ≤ 4*x ∧
    (if 1/10 ≤ x then 1 else 0 : ℝ) ≤ 2*x + 10*(4*x-spend x) ∧
    (if 3/5 ≤ x then 1 else 0 : ℝ) ≤ 10*(4*x-spend x) := by
  unfold spend loScore hiScore clip
  rcases le_total (3*x) 1 with h|h
  · rw [min_eq_right h,max_eq_right (by linarith : 0 ≤ 3*x),min_eq_right (by linarith : 6*x-2 ≤ 1),
        max_eq_left (by linarith : 6*x-2 ≤ 0)]
    split_ifs <;> (repeat' apply And.intro) <;> linarith
  rw [min_eq_left h,max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  rcases le_total (6*x-2) 1 with k|k
  · rw [min_eq_right k,max_eq_right (by linarith : 0 ≤ 6*x-2)]
    split_ifs <;> (repeat' apply And.intro) <;> linarith
  rw [min_eq_left k,max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  split_ifs <;> (repeat' apply And.intro) <;> linarith

theorem totals (s : Simple G) (h : Clean G g err) (nn : ∀ i, 0 ≤ g i)
    (budget : ∑ i ∈ G, g i ≤ (pk G : ℝ) + 40*err) (bad : 2*pk G < cv G) :
    (#G : ℝ) ≤ #(light G g) + (cv G : ℝ) + 2000*err ∧
    2*(pk G : ℝ) ≤ #(middle G g) + 2000*err := by
  let L := light G g
  let M := middle G g
  have b : 2*(pk G:ℝ) < cv G := by exact_mod_cast bad
  have v := h.total s
  have cap : 4*(∑ i ∈ G, g i) - (∑ i ∈ G, spend (g i)) ≤ 162*err := by linarith
  have u := sum_le_sum (s := G) (fun i _ => (slack _ (nn i)).2.1)
  have w := sum_le_sum (s := G) (fun i _ => (slack _ (nn i)).2.2)
  rw [sum_boole,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,← mul_sum] at u
  rw [sum_boole,← mul_sum,sum_sub_distrib,← mul_sum] at w
  have r : (#L : ℝ) + #{i ∈ G | 1/10 ≤ g i} = #G := by
    exact_mod_cast (by simpa [L,light] using card_filter_add_card_filter_not (s := G) (fun i => g i < 1/10))
  have z : (#G:ℝ) ≤ #L + (#M:ℝ) + #{i ∈ G | 3/5 ≤ g i} := by
    have sub : G ⊆ L ∪ M ∪ G.filter (fun i => 3/5 ≤ g i) := by
      intro i hi
      simp only [mem_union,L,M,light,middle,mem_filter,hi,true_and]
      rcases lt_or_ge (g i) (1/10) with k|k
      · exact .inl (.inl k)
      exact (lt_or_ge (g i) (3/5)).imp (fun a => .inr ⟨k,a⟩) id
    exact_mod_cast (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le L M) _))
  have le : Cheap L g := by
    intro x y z xy xz yz
    linarith [(mem_filter.mp xy).2,(mem_filter.mp xz).2,(mem_filter.mp yz).2]
  have low := h _ (show L ⊆ G from filter_subset _ _) le
  have pos : 0 ≤ err := by
    have := sum_le_sum (s := G) fun i _ => (slack _ (nn i)).1
    rw [← mul_sum] at this
    linarith
  change (#G:ℝ) ≤ #L + (cv G:ℝ) + 2000*err ∧ 2*(pk G:ℝ) ≤ #M + 2000*err
  constructor <;> linarith

end Smooth
end TuzaFive
end
