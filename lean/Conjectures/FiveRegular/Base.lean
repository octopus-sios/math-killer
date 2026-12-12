import Conjectures.FiveRegular.Cylinder
import Conjectures.FiveRegular.Transfer

/-! The two standard presentations of P+M+N. The flag is true
exactly for the repeated matching. Edges 0–14 are P and 15–19
are M (the spokes). Edge 20 is the common spoke in N. -/

namespace FiveRegular.Voltage

open Cyclic (Vert Edge)

def copy (r : Bool) (e : Edge) : Edge :=
  if r && decide (20 ≤ e.val) then ⟨e.val - 10, by omega⟩ else e

def base (r : Bool) : Graph Vert Edge where
  src e := Cyclic.src (copy r e)
  dst e := Cyclic.dst (copy r e)
  loopless e := Cyclic.distinct _

def out (v : Vert) := v ≠ 0 ∧ v ≠ 5
instance (v : Vert) : Decidable (out v) := by unfold out; infer_instance

def core (e : Edge) := out (Cyclic.src e) ∧ out (Cyclic.dst e)
instance (e : Edge) : Decidable (core e) := by unfold core; infer_instance

def triple (e : Edge) := e = 10 ∨ e = 15 ∨ e = 20
instance (e : Edge) : Decidable (triple e) := by unfold triple; infer_instance

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] (r : Bool) (s : Edge → A)

theorem core_nonflat (h : (lift (base r) s).Connected 5) : ¬ Flat (base r) s core := by
  refine short _ _ out core ⟨1,by decide⟩ (.inl ⟨0,by decide⟩)
    {4,8} {0,5} (by decide) ?_ ?_ h
  · cases r <;> decide +kernel
  · cases r <;> decide +kernel

theorem triple_nonflat (h : (lift (base r) s).Connected 5) : ¬ Flat (base r) s triple := by
  refine short _ _ (fun v => v = 0 ∨ v = 5) triple ⟨0,by decide⟩ (.inl ⟨1,by decide⟩)
    {0,5} {4,8} (by decide) ?_ ?_ h
  · cases r <;> decide +kernel
  · cases r <;> decide +kernel

def except (i j : Edge) := fun e => e ≠ i ∧ e ≠ j

theorem large (h : (lift (base r) s).Connected 5) (i j : Edge) :
    ¬ Flat (base r) s (except i j) := by
  have hn : Nontrivial A := by
    by_contra! hsub
    exact triple_nonflat r s h ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _⟩
  refine short _ _ (fun _ => True) _ ⟨0,trivial⟩ (.inr hn)
    {i,j} {i,j} ?_ ?_ ?_ h
  · have := Finset.card_insert_le i ({j} : Finset Edge)
    rw [Finset.card_singleton] at this
    omega
  all_goals simp only [except,Finset.mem_insert,Finset.mem_singleton]; grind

def spoke (v : Fin 5) (e : Edge) :=
  e.val = 10 + v.val ∨ e.val = 15 + v.val ∨ e.val = 20 + v.val
instance (v : Fin 5) (e : Edge) : Decidable (spoke v e) := by unfold spoke; infer_instance

theorem spoke_nonflat (h : (lift (base true) s).Connected 5) (v : Fin 5) :
    ¬ Flat (base true) s (spoke v) := by
  let U := fun w : Vert => w.val % 5 = v.val
  let X := fun e : Edge => U ((base true).src e) ∧ ¬spoke v e
  let Y := fun e : Edge => U ((base true).dst e) ∧ ¬spoke v e
  refine short _ _ U _ ⟨⟨v.val,by omega⟩,Nat.mod_eq_of_lt v.isLt⟩
    (.inl ?_) (Finset.univ.filter X) (Finset.univ.filter Y) ?_ ?_ ?_ h
  · by_cases hv : v.val = 0
    · exact ⟨1,by simp [U,hv]⟩
    · exact ⟨0,by simp [U,Ne.symm hv]⟩
  · unfold X Y U
    revert v
    decide +kernel
  · simp only [X, U,Finset.mem_filter,Finset.mem_univ,true_and]
    revert v
    decide +kernel
  · simp only [Y, U,Finset.mem_filter,Finset.mem_univ,true_and]
    revert v
    decide +kernel

end FiveRegular.Voltage
