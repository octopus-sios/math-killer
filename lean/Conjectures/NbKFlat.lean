import Conjectures.NbKCollapse

/-! Flatten a potential near every contracted region. Overlapping intervals
need no disjointification: flatten successively at the *current* images
of the centers. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V W ι : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype ι]
variable {G : Net V} {r : G.Regions ι}


private def cut (u b x : ℝ) := min x (u-b) + max 0 (x-(u+b))

private theorem cut_step (u : ℝ) {b x y : ℝ} (hb : 0 ≤ b) (h : x ≤ y) :
    cut u b x ≤ cut u b y ∧ cut u b y - cut u b x ≤ y-x := by
  unfold cut
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith

private theorem cut_lip (u : ℝ) {b : ℝ} (hb : 0 ≤ b) (x y : ℝ) :
    |cut u b x - cut u b y| ≤ |x-y| := by
  rcases le_total x y with h|h
  · obtain ⟨le,hi⟩ := cut_step u hb h
    rw [abs_of_nonpos (sub_nonpos.mpr le), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · obtain ⟨le,hi⟩ := cut_step u hb h
    rwa [abs_of_nonneg (sub_nonneg.mpr le), abs_of_nonneg (sub_nonneg.mpr h)]

private theorem cut_const {b u x : ℝ} (h : |x-u| ≤ b) : cut u b x = u-b := by
  obtain ⟨l,r⟩ := abs_le.mp h
  rw [cut,min_eq_right (by linarith),max_eq_left (by linarith),add_zero]

theorem flatten (u : ι → ℝ) (s : Finset ι) {b : ℝ} (hb : 0 ≤ b) :
    ∃ φ : ℝ → ℝ, (∀ x y, |φ x - φ y| ≤ |x-y|) ∧
      (∀ x, φ x ≤ x ∧ x ≤ φ x + 2*b*s.card) ∧
      ∀ i ∈ s, ∀ x, |x-u i| ≤ b → φ x = φ (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨ψ,hp,hq,hr⟩ := ih
    refine ⟨fun x => cut (ψ (u i)) b (ψ x),
      fun x y => (cut_lip _ hb _ _).trans (hp x y), ?_, ?_⟩
    · intro x
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      obtain ⟨a,c⟩ := hq x
      unfold cut
      simp only [min_def,max_def]
      split_ifs <;> constructor <;> linarith
    · intro j hj x hx
      change cut (ψ (u i)) b (ψ x) = cut (ψ (u i)) b (ψ (u j))
      rcases mem_insert.mp hj with rfl | hj
      · rw [cut_const ((hp _ _).trans hx),cut_const (by simpa using hb : |ψ (u j)-ψ (u j)| ≤ b)]
      · rw [hr j hj x hx]

namespace Collapse
variable (f : Collapse r W)

def strip (D : ℝ) := 4*D+12

/-- Inputs for the quotient energy comparison. -/
structure Flat (v : V → ℝ) (w : W → ℝ) (b : ℝ) : Prop where
  decrease : ∀ a d, |w a - w d| ≤ |v (f.ρ a) - v (f.ρ d)|
  error : ∀ x, w (f.π x) ≤ v x ∧ v x ≤ w (f.π x) + b
  fixed : ∀ a d, d ∈ f.Q.N a → ¬f.Clean a → w a = w d

theorem makeFlat {D : ℝ} (hd : 0 ≤ D) (v : V → ℝ)
    (lip : ∀ x y, y ∈ G.N x → v y ≤ v x + 6)
    (osc : ∀ i, ∀ x ∈ r.A i, ∀ y ∈ r.A i, v x - v y ≤ D) :
    ∃ w, f.Flat v w (2*strip D*Fintype.card ι) := by
  let u (i : ι) := v (f.ρ (f.mark i))
  have hs : 0 ≤ strip D := by unfold strip; linarith
  obtain ⟨φ,hp,hq,hr⟩ := flatten u univ hs
  have bnd (x : V) : |v x - v (f.ρ (f.π x))| ≤ D := by
    by_cases h : f.π x ∈ f.Z
    · obtain ⟨i,_,hi⟩ := mem_image.mp h
      have ha := (f.fiber x i).mp hi.symm
      have hb := (f.fiber (f.ρ (f.π x)) i).mp ((f.section_eq _).trans hi.symm)
      rw [abs_le]
      exact ⟨by linarith only [osc i _ hb _ ha],osc i _ ha _ hb⟩
    · rw [f.single h, sub_self, abs_zero]; exact hd
  have same (x : V) : φ (v x) = φ (v (f.ρ (f.π x))) := by
    by_cases h : f.π x ∈ f.Z
    · obtain ⟨i,_,hi⟩ := mem_image.mp h
      have hb := bnd x
      rw [← hi] at hb ⊢
      exact hr i (mem_univ i) _ (hb.trans (by unfold strip; linarith))
    · rw [f.single h]
  have jump (a d : W) (he : d ∈ f.Q.N a) :
      |v (f.ρ a) - v (f.ρ d)| ≤ 2*D+6 := by
    obtain ⟨_,x,y,rfl,rfl,hxy⟩ := (f.adj _ _).mp he
    obtain ⟨lx,ux⟩ := abs_le.mp (bnd x)
    obtain ⟨ly,uy⟩ := abs_le.mp (bnd y)
    rw [abs_le]
    constructor <;> linarith only [lx,ux,ly,uy,lip _ _ hxy,lip _ _ (G.sym hxy)]
  refine ⟨fun a => φ (v (f.ρ a)), ⟨fun a d => hp _ _, ?_, ?_⟩⟩
  · intro x
    rw [← same]
    simpa only [card_univ] using hq (v x)
  intro a d he hbad
  have close : ∃ i, |v (f.ρ a) - u i| ≤ 2*D+6 := by
    by_cases hz : a ∈ f.Z
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact ⟨i, by unfold u; rw [sub_self,abs_zero]; linarith⟩
    · have hnot : ¬∀ z ∈ f.Q.N a, z ∉ f.Z := fun h => hbad ⟨hz,h⟩
      push Not at hnot
      obtain ⟨z,hz',hz''⟩ := hnot
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz''
      exact ⟨i,jump _ _ hz'⟩
  obtain ⟨i,hi⟩ := close
  have hh : |v (f.ρ d) - u i| ≤ strip D := by
    obtain ⟨l1,h1⟩ := abs_le.mp hi
    obtain ⟨l2,h2⟩ := abs_le.mp (jump a d he)
    unfold strip
    rw [abs_le]
    constructor <;> linarith
  exact (hr i (mem_univ i) _ (hi.trans (by unfold strip; linarith))).trans
    (hr i (mem_univ i) _ hh).symm

end Collapse
end Net
end NbK
