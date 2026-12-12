import Conjectures.Alspach.Links

/-! Equalizing marginals by charging singleton deletions. -/

open Finset
open scoped Classical
noncomputable section
namespace Alspach


lemma choose_law {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ)
    {t : ℝ} (pos : 0 < t) (h : ∀ a ∈ S, 0 ≤ w a) (total : ∑ a ∈ S, w a = t) :
    ∃ P : Law Ω, P.dom ⊆ S ∧ ∀ f : Ω → ℝ,
      P.avg f * t = ∑ a ∈ S, w a * f a := by
  let T := S.filter fun a => 0 < w a
  have eq (f : Ω → ℝ) : ∑ a ∈ T, w a * f a = ∑ a ∈ S, w a * f a := by
    refine sum_subset (filter_subset _ _) ?_
    intro a ha n
    have := le_antisymm (le_of_not_gt fun h' => n (mem_filter.mpr ⟨ha,h'⟩)) (h a ha)
    simp [this]
  have s : ∑ a ∈ T, w a = t := by simpa [total] using eq (fun _ => 1)
  have sw : ∑ a ∈ T, w a / t = 1 := by rw [← sum_div,s,div_self pos.ne']
  refine ⟨⟨T,fun a => w a / t,fun a ha => div_pos (mem_filter.mp ha).2 pos,sw⟩,
    filter_subset _ _,fun f => ?_⟩
  change (∑ a ∈ T, w a / t * f a) * t = _
  rw [sum_mul,← eq]
  exact sum_congr rfl fun a _ => by field_simp

variable {X : Type*}

def deg (H : Finset (Finset X)) (x : X) := #(H.filter fun e => x ∈ e)

structure Live (A : Finset X) (H : Finset (Finset X)) (L : ℝ) : Prop where
  sub : ∀ E ∈ H, E ⊆ A
  size : ∀ E ∈ H, #E = 3
  pair : ∀ x y, x ≠ y → #(H.filter fun E => x ∈ E ∧ y ∈ E) ≤ 2
  high : ∀ x ∈ A, (deg H x : ℝ) ≤ L

def plays (A : Finset X) (H : Finset (Finset X)) :=
  insert ∅ (A.image (fun x => ({x} : Finset X)) ∪ H)

variable {A : Finset X} {H : Finset (Finset X)} {L M : ℝ}

lemma Live.cost (h : Live A H L) (mm : (#A : ℝ) ≤ M) (l : 0 ≤ L) :
    (∑ x ∈ A, (L - (deg H x : ℝ))) + #H ≤ M*L := by
  have eq : ∑ x ∈ A, (deg H x : ℝ) = (#H : ℝ) * 3 := by
    have a : ∑ x ∈ A, deg H x = ∑ E ∈ H, #(A.filter fun x => x ∈ E) :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x E => x ∈ E)
    have b : ∑ E ∈ H, #(A.filter fun x => x ∈ E) = #H * 3 := by
      conv_rhs => rw [← smul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro E he
      have : (A.filter fun x => x ∈ E) = E := by
        ext x
        rw [mem_filter,and_iff_right_of_imp (fun hx => h.sub E he hx)]
      rw [this,h.size E he]
    exact_mod_cast a.trans b
  rw [sum_sub_distrib,eq,sum_const,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right mm l]

set_option maxHeartbeats 600000 in
lemma Live.draw (h : Live A H L) (mm : (#A : ℝ) ≤ M) (m : 0 < M) (l : 0 < L) :
    ∃ P : Law (Finset X), P.dom ⊆ plays A H ∧
      ∀ f : Finset X → ℝ, f ∅ = 0 →
      P.avg f * (M*L) =
        (∑ x ∈ A, (L - (deg H x : ℝ)) * f {x}) + ∑ E ∈ H, f E := by
  let q (x : X) := L - (deg H x : ℝ)
  let r := M*L - ((∑ x ∈ A, q x) + #H)
  have r0 : 0 ≤ r := sub_nonneg.mpr (h.cost mm l.le)
  let w (E : Finset X) := if E = ∅ then r else if E ∈ H then 1 else ∑ x ∈ E, q x
  have ws (x : X) : w {x} = q x := by
    have n : ({x} : Finset X) ∉ H := fun e => by simpa using h.size _ e
    simp [w,n]
  have wt (E : Finset X) (he : E ∈ H) : w E = 1 := by
    have n : E ≠ ∅ := by intro eq; simpa [eq] using h.size E he
    simp [w,n,he]
  have we : w ∅ = r := by simp [w]
  have pos : ∀ E ∈ plays A H, 0 ≤ w E := by
    intro E he
    rcases mem_insert.mp he with rfl|u
    · exact we.symm ▸ r0
    rcases mem_union.mp u with s|hh
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp s
      rw [ws]
      exact sub_nonneg.mpr (h.high x hx)
    · rw [wt E hh]; norm_num
  have eq (f : Finset X → ℝ) : ∑ E ∈ plays A H, w E * f E =
      r * f ∅ + ((∑ x ∈ A, q x * f {x}) + ∑ E ∈ H, f E) := by
    have n : ∅ ∉ A.image (fun x => ({x} : Finset X)) ∪ H := by
      have : ∅ ∉ H := fun e => by simpa using h.size _ e
      simp [this]
    have d : Disjoint (A.image fun x => ({x} : Finset X)) H := by
      refine disjoint_left.mpr ?_
      intro E he e
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      simpa using h.size _ e
    rw [plays,sum_insert n,we,sum_union d,sum_image (by intro x _ y _; simp)]
    congr 2
    · simp [ws]
    · exact sum_congr rfl fun E he => by simp [wt E he]
  have sw : ∑ E ∈ plays A H, w E = M*L := by
    have := eq (fun _ => 1)
    simp only [mul_one,sum_const,nsmul_eq_mul] at this
    unfold r at this
    linarith
  obtain ⟨P,hP,a⟩ := choose_law _ w (mul_pos m l) pos sw
  exact ⟨P,hP,fun f hf => by rw [a,eq,hf,mul_zero,zero_add]⟩

lemma Live.hazards (h : Live A H L) (m : 0 < M) (l : 0 < L)
    {P : Law (Finset X)} (hP : P.dom ⊆ plays A H)
    (formula : ∀ f : Finset X → ℝ, f ∅ = 0 →
      P.avg f * (M*L) =
        (∑ x ∈ A, (L - (deg H x : ℝ)) * f {x}) + ∑ E ∈ H, f E) :
    Hazards P id A (1/M) (2/(M*L)) := by
  constructor
  · intro E he
    rcases mem_insert.mp (hP he) with rfl|u
    · simp
    rcases mem_union.mp u with s|hh
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp s
      simp
    · exact (h.size E hh).le
  · intro x hx
    apply mul_right_cancel₀ (mul_pos m l).ne'
    rw [formula _ (by simp [yes])]
    change (∑ y ∈ A, (L - (deg H y : ℝ)) * yes (x ∈ ({y} : Finset X))) +
      ∑ E ∈ H, yes (x ∈ E) = _
    rw [card_yes,sum_eq_single_of_mem x hx]
    · simp only [yes,mem_singleton,ite_true,mul_one,deg]
      field_simp
      ring
    · intro y _ ne
      simp [yes,Ne.symm ne]
  · intro x _ y _ ne
    rw [le_div_iff₀ (mul_pos m l),formula _ (by simp [yes])]
    change (∑ z ∈ A, (L - (deg H z : ℝ)) * yes (x ∈ ({z} : Finset X) ∧ y ∈ ({z} : Finset X))) +
      ∑ E ∈ H, yes (x ∈ E ∧ y ∈ E) ≤ _
    rw [card_yes,sum_eq_zero,zero_add]
    · exact_mod_cast h.pair x y ne
    · intro z hz
      have n : ¬(x = z ∧ y = z) := fun h' => ne (h'.1.trans h'.2.symm)
      simp [yes,n]
  · positivity

end Alspach
