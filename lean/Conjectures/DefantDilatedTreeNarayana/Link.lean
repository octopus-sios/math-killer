import Conjectures.DefantDilatedTreeNarayana.Prod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Contracting two bivariate matrix symbols -/

noncomputable section
namespace TreeNarayana
open Finset Polynomial Sum

abbrev Bi := Polynomial (Polynomial ℝ)
abbrev Kernel := ℕ → ℕ → Bi
abbrev V := Fin 4
abbrev W := Fin 5

def cf (P : Bi) (a b : ℕ) := (P.coeff a).coeff b

theorem cf_sum {I : Type} (s : Finset I) (f : I → Bi) (a b) :
    cf (∑ i ∈ s, f i) a b = ∑ i ∈ s, cf (f i) a b := by
  simp [cf]

theorem cf_mul (P Q : Bi) (a b) : cf (P * Q) a b =
    ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), cf P (a-i) (b-j) * cf Q i j := by
  rw [mul_comm]
  unfold cf
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Q.coeff i * P.coeff j),
    finsetSum_coeff]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun j k =>
    (Q.coeff i).coeff j * (P.coeff (a-i)).coeff k)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def ar (F : Kernel) (p : V → ℕ) : ℝ := cf (F (p 2) (p 3)) (p 0) (p 1)

def revAr (F : Kernel) (p : V → ℕ) : ℝ := cf (F (p 3) (p 2)) (p 0) (p 1)

def link (F G : Kernel) (t h u : ℕ) : Bi :=
  ∑ i ∈ range (t+1), F h (t-i) * G i u

def five (F G : Kernel) (p : W → ℕ) : ℝ :=
  cf (link F G (p 2) (p 3) (p 4)) (p 0) (p 1)

theorem mass4 (p : V → ℕ) : mass p = p 0 + p 1 + p 2 + p 3 := by
  simp [mass,V,Fin.sum_univ_succ,add_assoc]

theorem mass5 (p : W → ℕ) : mass p = p 0 + p 1 + p 2 + p 3 + p 4 := by
  simp [mass,W,Fin.sum_univ_succ,add_assoc]

def flip4 (i : V) : V := ![0,1,3,2] i

theorem rev_dl {F : Kernel} (h : DL (ar F)) : DL (revAr F) := by
  change DL (fun p => ar F (p ∘ flip4))
  apply h.face flip4
  · intro p i; funext j
    have eq : flip4 j = i ↔ j = flip4 i := by
      fin_cases i <;> fin_cases j <;> decide
    simp [e,Pi.single_apply,eq]
  · intro p q i hi
    have E : flip4 (flip4 i) = i := by fin_cases i <;> rfl
    simp only [Function.comp_apply,E]; exact hi
  · intro p q j hj
    exact ⟨flip4 j,by fin_cases j <;> rfl,hj⟩

theorem rev_pure {F : Kernel} {d : ℕ} (h : Pure (ar F) d) : Pure (revAr F) d := by
  intro p hp
  have E := h (p ∘ flip4) hp
  rw [mass4] at E ⊢
  change p 0 + p 1 + p 3 + p 2 = d at E
  omega

def vmap (i : W) : V ⊕ V := ![inl 0,inl 1,inl 2,inl 3,inr 3] i

def pack (p : W → ℕ) : V ⊕ V → ℕ := join ![p 0,p 1,p 2,p 3] ![0,0,0,p 4]

theorem pack_dl {f : Arr (V ⊕ V)} (h : DL f) : DL (fun p => f (pack p)) := by
  apply h.face vmap
  · intro p i; funext j
    cases j with
    | inl j => fin_cases j <;> fin_cases i <;> rfl
    | inr j => fin_cases j <;> fin_cases i <;> rfl
  · intro p q i hi; fin_cases i <;> exact hi
  · rintro p q (j|j) hj
    · fin_cases j
      · exact ⟨0,rfl,hj⟩
      · exact ⟨1,rfl,hj⟩
      · exact ⟨2,rfl,hj⟩
      · exact ⟨3,rfl,hj⟩
    fin_cases j <;> first | exact False.elim (lt_irrefl 0 hj) | exact ⟨4,rfl,hj⟩

set_option maxHeartbeats 800000 in
theorem five_eq (F G : Kernel) :
    five F G = fun p => combine (revAr F) (ar G) [2,0,1] (pack p) := by
  funext p
  have hz : ∀ i ∈ ([2,0,1] : List V), pack p (inr i) = 0 := by
    intro i hi; simp at hi
    rcases hi with rfl|rfl|rfl <;> rfl
  rw [combine,ite_eq_left hz]
  simp [five,link,cf_sum,cf_mul,conv,revAr,ar,pack]

theorem link_dl {F G : Kernel} {d r : ℕ} (hf : DL (ar F)) (hg : DL (ar G))
    (hd : Pure (ar F) d) (hr : Pure (ar G) r) : DL (five F G) := by
  rw [five_eq]
  exact pack_dl ((rev_dl hf).combine_dl hg (rev_pure hd) hr (by decide))

end TreeNarayana
