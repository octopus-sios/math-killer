import Conjectures.Alspach.Sample
import Conjectures.Alspach.Win

/-! The matching under construction. Live triple sets only shrink.
Test families need not form a partition or be independent. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {X J : Type*} {A B : Finset X} {H S : Finset (Finset X)}


structure Stage (X : Type*) where
  free : Finset X
  used : Finset (Finset X)
  waste : ℝ

def GoodStage (A : Finset X) (H : Finset (Finset X)) (s : Stage X) :=
  s.free ⊆ A ∧ s.used ⊆ H ∧ (∀ E ∈ s.used, Disjoint E s.free) ∧
  (∀ E ∈ s.used, ∀ D ∈ s.used, E ≠ D → Disjoint E D) ∧
  (#s.free:ℝ) + 3*#s.used + s.waste = #A

def advance (s : Stage X) (E : Finset X) : Stage X :=
  ⟨s.free \ E,if #E = 3 then insert E s.used else s.used,s.waste + yes (#E = 1)⟩

variable {s : Stage X} {E : Finset X}

lemma GoodStage.fresh (g : GoodStage A H s) (h : ∀ F ∈ H, #F = 3) (he : E ⊆ s.free) :
    E ∉ s.used := by
  intro u
  have d := g.2.2.1 E u
  have : E = ∅ := disjoint_self.mp (d.mono_right he)
  simpa [this] using h E (g.2.1 u)

lemma move_cases (h : ∀ F ∈ H, #F = 3)
    (he : E ∈ plays s.free (kept s.free H id)) :
    E ⊆ s.free ∧ (#E = 0 ∨ #E = 1 ∨ (#E = 3 ∧ E ∈ H)) := by
  rcases mem_insert.mp he with rfl|u
  · simp
  rcases mem_union.mp u with h'|h'
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h'
    simp [hx]
  obtain ⟨eh,es⟩ := mem_filter.mp h'
  exact ⟨es,.inr (.inr ⟨h _ eh,eh⟩)⟩

lemma GoodStage.next (g : GoodStage A H s) (h : ∀ F ∈ H, #F = 3)
    (he : E ∈ plays s.free (kept s.free H id)) : GoodStage A H (advance s E) := by
  obtain ⟨sub,cs⟩ := move_cases h he
  have n := g.fresh h sub
  have ce : (#(s.free \ E):ℝ) = (#s.free:ℝ) - #E := by
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  obtain ⟨fa,uh,du,dd,c⟩ := g
  by_cases t : #E = 3
  · have eh : E ∈ H := by rcases cs with z|o|w <;> first | exact w.2 | omega
    simp only [GoodStage,advance,ite_eq_left t]
    refine ⟨sdiff_subset.trans fa,insert_subset eh uh,?_,?_,?_⟩
    · intro D hd
      rcases mem_insert.mp hd with rfl|d
      · exact sdiff_disjoint.symm
      · exact (du D d).mono_right sdiff_subset
    · intro F hf D hd ne
      rcases mem_insert.mp hf with rfl|f <;> rcases mem_insert.mp hd with rfl|d
      · exact False.elim (ne rfl)
      · exact ((du _ d).mono_right sub).symm
      · exact (du _ f).mono_right sub
      · exact dd _ f _ d ne
    · rw [ce,t,card_insert_of_notMem n]
      norm_num [yes]
      linarith
  · simp only [GoodStage,advance,ite_eq_right t]
    refine ⟨sdiff_subset.trans fa,uh,fun D hd => (du _ hd).mono_right sdiff_subset,dd,?_⟩
    rw [ce]
    rcases cs with z|o|w
    · norm_num [z,yes,c]
    · norm_num [o,yes]
      linarith
    · exact False.elim (t w.1)

def credit (S : Finset (Finset X)) (u : ℝ) (s : Stage X) :=
  (#(s.used ∩ S):ℝ) + (1/u)*#(kept s.free S id)

lemma GoodStage.gain (g : GoodStage A H s) (h : ∀ F ∈ H, #F = 3) (sub : S ⊆ H)
    (he : E ∈ plays s.free (kept s.free H id)) (u : ℝ) :
    credit S u s - credit S u (advance s E) =
      (1/u)*damage (kept s.free S id) id E - yes (E ∈ kept s.free S id) := by
  have ef := (move_cases h he).1
  have n := g.fresh h ef
  have eq : (#((advance s E).used ∩ S):ℝ) =
      (#(s.used ∩ S):ℝ) + yes (E ∈ kept s.free S id) := by
    by_cases hit : E ∈ S
    · have t := h E (sub hit)
      have n' : E ∉ s.used ∩ S := fun hn => n (mem_inter.mp hn).1
      simp [advance,t,kept,yes,ef,hit,insert_inter_of_mem,card_insert_of_notMem n']
    · by_cases t : #E = 3 <;> simp [advance,t,kept,yes,hit,insert_inter_of_notMem]
  unfold credit
  rw [eq,damage_eq]
  change _ - (_ + _ * (#(kept (s.free \ E) S id):ℝ)) = _
  rw [kept_step]
  ring

def lag (r b j X : ℝ) := X - b - j * (2048*r)

lemma lag_step {Ω : Type*} {P : Law Ω} {r b j x : ℝ} {y : Ω → ℝ}
    (hr : 0 < r) (hr' : 2048*r ≤ 1) {δ : Ω → ℝ}
    (eq : ∀ a ∈ P.dom, y a - x = δ a)
    (bd : ∀ a ∈ P.dom, |δ a| ≤ 2)
    (mean : P.avg δ ≤ 0) :
    Safe P r b (lag r b j x) (fun a => lag r b (j+1) (y a)) := by
  have diff (a : Ω) (ha : a ∈ P.dom) :
      lag r b (j+1) (y a) - lag r b j x = δ a - 2048*r := by
    unfold lag
    linarith [eq a ha]
  right
  constructor
  · intro a ha
    rw [diff a ha,abs_le]
    constructor <;> linarith [(abs_le.mp (bd a ha)).1,(abs_le.mp (bd a ha)).2]
  · rw [P.congr diff,P.sub,P.const]
    linarith

variable {L M u r b j : ℝ} {P : Law (Finset X)}

lemma Lottery.credit_step (q : Lottery s.free (kept s.free H id) L M P)
    (g : GoodStage A H s) (h : ∀ F ∈ H, #F = 3) (sub : S ⊆ H)
    (hu : 3*L ≤ u) (hr : 0 < r) (hr' : 2048*r ≤ 1) :
    Safe P r b (lag r b j ((1/u)*#S - credit S u s))
      (fun E => lag r b (j+1) ((1/u)*#S - credit S u (advance s E))) := by
  have st : kept s.free S id ⊆ kept s.free H id := filter_subset_filter _ sub
  refine lag_step hr hr' ?_ ?_ (q.win st hu)
  · intro E he
    rw [sub_sub_sub_cancel_left]
    exact g.gain h sub (q.plays he) u
  · intro E he
    obtain ⟨lo,up⟩ := q.loss_step st E he
    have pos : 0 < u := by linarith [q.pl]
    have small : (1/u)*damage (kept s.free S id) id E ≤ 1 := by
      rw [one_div,inv_mul_le_iff₀ pos, mul_one]
      exact up.trans hu
    have le : 0 ≤ (1/u)*damage (kept s.free S id) id E := by positivity
    rw [abs_le]
    unfold yes
    split <;> constructor <;> linarith

lemma Lottery.waste_step (q : Lottery s.free (kept s.free H id) L M P)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (low : ∀ x ∈ s.free, L - (deg (kept s.free H id) x : ℝ) ≤ w * L)
    (hr : 0 < r) (hr' : 2048*r ≤ 1) :
    Safe P r b (lag r b j (s.waste - j*w))
      (fun E => lag r b (j+1) ((advance s E).waste - (j+1)*w)) := by
  refine lag_step (δ := fun E => yes (#E = 1) - w) hr hr' ?_ ?_ ?_
  · intro a _
    simp only [advance]
    ring
  · intro a _
    rw [abs_le]
    unfold yes
    split <;> constructor <;> linarith
  · rw [P.sub,P.const,sub_nonpos]
    exact q.dummy hw low

end Alspach
