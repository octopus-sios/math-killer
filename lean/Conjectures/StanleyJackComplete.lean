import Conjectures.StanleyJackIntegral
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Completeness in power coordinates, with arbitrary partitions padded to N rows. -/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

open Power

private theorem padded (n : ℕ) (hn : n ≤ N) (ρ : Nat.Partition n) :
    ∃ p ∈ shapes N n, (↑(List.ofFn p) : Multiset ℕ).filter (0 < ·) = ρ.parts := by
  have hc : ρ.parts.card ≤ n := by
    have := Multiset.sum_map_le_sum (s := ρ.parts) (fun _ => 1) (fun _ h => ρ.parts_pos h)
    simpa [ρ.parts_sum] using this
  let t := ρ.parts + Multiset.replicate (N-ρ.parts.card) 0
  let l := t.sort (· ≤ ·)
  have he : l.length = N := by
    simp only [l,t,Multiset.length_sort,Multiset.card_add,Multiset.card_replicate]
    omega
  let p : Rows N := fun i => l.get (Fin.cast he.symm i)
  have hm : Monotone p := by
    intro i j h
    rcases h.eq_or_lt with rfl|h'
    · exact le_rfl
    · exact (Multiset.pairwise_sort t (· ≤ ·)).rel_get_of_lt (a := Fin.cast he.symm i)
        (b := Fin.cast he.symm j) h'
  have ht : (↑(List.ofFn p) : Multiset ℕ) = t := by
    unfold p
    rw [← List.ofFn_congr he l.get,List.ofFn_get]
    exact Multiset.sort_eq _ _
  have hb : boxes p = n := by
    have hh := congrArg Multiset.sum ht
    simpa [t,ρ.parts_sum,List.sum_ofFn,boxes] using hh
  refine ⟨p,mem_shapes.mpr ⟨hm,hb⟩,?_⟩
  rw [ht,Multiset.filter_add,Multiset.filter_eq_self.mpr (fun a h => ρ.parts_pos h)]
  simp
  intro a ha
  exact (Multiset.mem_replicate.mp ha).2

theorem scalar_scaled (n : ℕ) (hn : n+n ≤ N) {p q : Rows N}
    (hp : p ∈ shapes N n) (hq : q ∈ shapes N n) (h : q ≠ p) :
    scalar α (scaled n p) (scaled n q) = 0 := by
  unfold scaled
  rw [scalar_scale,scalar_swap,scalar_scale,orthogonal n hn hq hp,ite_eq_right h.symm]
  simp

def pairWith {n : ℕ} (a : Q) (f : Power.Sym Q n) : Power.Sym Q n →ₗ[Q] Q where
  toFun g := scalar a g f
  map_add' g h := by simp [scalar,add_mul,sum_add_distrib]
  map_smul' c g := by simp [scalar,mul_sum,mul_assoc]

theorem complete (n : ℕ) (hn : n+n ≤ N) :
    Submodule.span Q (Set.range fun p : ↥(shapes N n) => scaled n p.val) = ⊤ := by
  choose p hp h using padded n (show n ≤ N by omega)
  let F : Nat.Partition n → ↥(shapes N n) := fun ρ => ⟨p ρ,hp ρ⟩
  have hf : Function.Injective F := by
    intro ρ σ he
    have hx : p ρ = p σ := congrArg (fun x : ↥(shapes N n) => x.val) he
    exact Nat.Partition.ext (by rw [← h ρ,← h σ,hx])
  let _ : Nonempty ↥(shapes N n) := ⟨F (ones n)⟩
  have hl : LinearIndependent Q (fun p : ↥(shapes N n) => scaled n p.val) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have he := congrArg (pairWith α (scaled n i.val)) ha
    rw [map_sum,map_zero,sum_eq_single_of_mem i (mem_univ i)] at he
    · rw [map_smul,smul_eq_mul] at he
      change a i * scalar α (scaled n i.val) (scaled n i.val) = 0 at he
      rw [scaled_norm n hn i.property] at he
      exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero (H_ne _) (H'_ne _))
    · intro j _ hj
      rw [map_smul,smul_eq_mul]
      change _ * scalar α (scaled n j.val) (scaled n i.val) = 0
      rw [scalar_scaled n hn j.property i.property (fun e => hj (Subtype.ext e.symm)),mul_zero]
  apply hl.span_eq_top_of_card_eq_finrank
  refine le_antisymm hl.fintype_card_le_finrank ?_
  rw [show Module.finrank Q (Power.Sym Q n) = Fintype.card (Nat.Partition n) from
    Module.finrank_pi Q]
  exact Fintype.card_le_of_injective F hf

theorem scalar_ext (n : ℕ) (hn : n+n ≤ N) {f g : Power.Sym Q n}
    (h : ∀ p ∈ shapes N n, scalar α (scaled n p) f = scalar α (scaled n p) g) :
    f=g := by
  have he (v : Power.Sym Q n) : pairWith α f v = pairWith α g v := by
    have hm : v ∈ Submodule.span Q (Set.range fun p : ↥(shapes N n) => scaled n p.val) :=
      by rw [complete n hn]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx => obtain ⟨p,rfl⟩ := hx; exact h p.val p.property
    | zero => rw [map_zero,map_zero]
    | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
    | smul a x _ hx => rw [map_smul,map_smul,hx]
  funext ρ
  have hv := he (fun σ => if ρ=σ then 1 else 0)
  have hp := pow_ne_zero ρ.parts.card alpha_generic.nonzero
  have hz : (z ρ.parts:Q) ≠ 0 := z_ne ρ
  simpa [pairWith,scalar,ite_mul,hz,hp] using hv

end
end StanleyJackNearPieri.Exchange
