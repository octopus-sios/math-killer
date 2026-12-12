import Conjectures.StanleyJackMoves

/-!
# Grouping independent choices into net motion and overlap

After grouping by the net change, the remaining test depends on the
size of the overlap, but not on the rows chosen for that overlap.
-/

namespace StanleyJackNearPieri.Exchange
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

theorem sum_net (F : Finset ι → Finset ι → Q) :
    (∑ u, ∑ v, F u v) =
    ∑ h ∈ (univ : Finset (Finset ι × Finset ι)).filter (fun h => Disjoint h.1 h.2),
      ∑ r ∈ (freeRows h.1 h.2).powerset, F (h.1 ∪ r) (h.2 ∪ r) := by
  let t := (univ : Finset (Finset ι × Finset ι)).filter (fun h => Disjoint h.1 h.2)
  let G (h : (Finset ι × Finset ι) × Finset ι) :=
    F (h.1.1 ∪ h.2) (h.1.2 ∪ h.2)
  let sets (h : Finset ι × Finset ι) := (freeRows h.1 h.2).powerset
  let T := t.sigma sets
  have he : (∑ z ∈ T, G (z.1,z.2)) =
      ∑ h ∈ t, ∑ r ∈ sets h, F (h.1 ∪ r) (h.2 ∪ r) :=
    sum_sigma t sets (fun z => G (z.1,z.2))
  rw [← sum_product', ← he]
  refine sum_bij' (fun z _ => ⟨(z.1 \ z.2,z.2 \ z.1),z.1 ∩ z.2⟩)
    (fun z _ => (z.1.1 ∪ z.2,z.1.2 ∪ z.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨u,v⟩ _
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_powerset.mpr ?_⟩
    · exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
    · intro i hi
      simp only [mem_inter] at hi
      simp [freeRows,hi.1,hi.2]
  · intros; simp
  · rintro ⟨u,v⟩ _
    apply Prod.ext <;> ext <;> simp <;> tauto
  · rintro ⟨⟨u,v⟩,r⟩ hr
    obtain ⟨hv,ht⟩ := mem_sigma.mp hr
    have hh : Disjoint u v := (mem_filter.mp hv).2
    have h₁ (i : ι) := @disjoint_left.mp hh i
    have h₂ (i : ι) (hi : i ∈ r) : i ∉ u ∪ v :=
      (mem_sdiff.mp (mem_powerset.mp ht hi)).2
    suffices (u ∪ r) \ (v ∪ r) = u ∧ (v ∪ r) \ (u ∪ r) = v ∧
        (u ∪ r) ∩ (v ∪ r) = r by
      dsimp
      rw [this.1, this.2.1, this.2.2]
    refine ⟨?_,?_,?_⟩ <;> ext i <;> have ha := h₁ i <;>
      have hb := h₂ i <;> simp at hb ⊢ <;> tauto
  · rintro ⟨u,v⟩ _
    unfold G
    dsimp
    congr 1 <;> ext <;> simp <;> tauto

variable {N : ℕ}

abbrev Point (N : ℕ) := Fin N → Q
abbrev Probe (N : ℕ) := Point N → ℕ → ℕ → Q

def net (x : Point N) (A B : Finset (Fin N)) :=
  shift α (shift (-α) x B) A

def peakProbe (x : Point N) (F : Probe N) (u v : Finset (Fin N)) :=
  rise α x u * fall α (shift α x u) v *
    F (shift (-α) (shift α x u) v) u.card v.card

def valleyProbe (x : Point N) (F : Probe N) (u v : Finset (Fin N)) :=
  fall α x v * rise α (shift (-α) x v) u *
    F (shift α (shift (-α) x v) u) u.card v.card

def diag (x : Point N) (A B : Finset (Fin N)) (F : Probe N) (k : ℕ) :=
  F (net x A B) (A.card+k) (B.card+k)

private theorem data_eq (x : Point N) (A B r : Finset (Fin N))
    (hr : r ⊆ freeRows A B) :
    (A ∪ r).card = A.card+r.card ∧ (B ∪ r).card = B.card+r.card ∧
    shift (-α) (shift α x (A ∪ r)) (B ∪ r) = net x A B ∧
    shift α (shift (-α) x (B ∪ r)) (A ∪ r) = net x A B := by
  have hn (i) (hi : i ∈ r) : i ∉ A ∪ B := (mem_sdiff.mp (hr hi)).2
  refine ⟨card_union_of_disjoint (disjoint_left.mpr fun i hi h => hn i h (mem_union_left _ hi)),
    card_union_of_disjoint (disjoint_left.mpr fun i hi h => hn i h (mem_union_right _ hi)),?_,?_⟩
  all_goals
    funext i
    by_cases h : i ∈ r
    · have hp := hn i h
      simp at hp
      simp [net,shift,h,hp.1,hp.2]
    · by_cases hi : i ∈ A <;> by_cases hj : i ∈ B <;> simp [net,shift,h,hi,hj]

def contracted (n : ℕ) (F : Probe N) : Probe N :=
  fun x i j => ∑ k ∈ range (n+1), vac α k * F x (i+k) (j+k)

def Bounded (n : ℕ) (F : Probe N) :=
  ∀ (x : Point N) (i j : ℕ), n < i → F x i j = 0

private theorem fixed_net (p : Rows N) (hp : Monotone p) (n : ℕ)
    (hn : boxes p+n+n ≤ N) (F : Probe N) (hf : Bounded n F)
    (A B : Finset (Fin N)) (h : Disjoint A B) :
    peaks α (pos p) A B (diag (pos p) A B F) =
      valleys α (pos p) A B (contract α n (diag (pos p) A B F)) := by
  have hc : Cut n (diag (pos p) A B F) := by
    intro k hk
    exact hf _ _ _ (show n < A.card+k by omega)
  by_cases he : D p B * rise α (shift (-α) (pos p) B) A = 0
  · unfold D at he
    rw [peaks_eq _ _ (pos_inj _) _ _ h, valleys_eq _ _ (pos_inj _) _ _ h,
      he, zero_mul, zero_mul]
  by_cases hu : A.card ≤ n
  · exact row_exchange p A B h n (by omega) (low_free p hp A B he n (by omega)) _ hc
  · have hh (k : ℕ) : diag (pos p) A B F k = 0 :=
      hf _ _ _ (show n < A.card+k by omega)
    simp [peaks,valleys,contract,hh]

/-- Pointwise Cauchy exchange. F can distinguish the entire end
diagram as well as both strip sizes. No sums over endpoints are left
implicit. -/
theorem operator_exchange (p : Rows N) (hp : Monotone p) (n : ℕ)
    (hn : boxes p+n+n ≤ N) (F : Probe N) (hf : Bounded n F) :
    (∑ u, ∑ v, peakProbe (pos p) F u v) =
      ∑ u, ∑ v, valleyProbe (pos p) (contracted n F) u v := by
  rw [sum_net, sum_net (valleyProbe (pos p) (contracted n F))]
  refine sum_congr rfl ?_
  rintro ⟨A,B⟩ h
  have he := fixed_net p hp n hn F hf A B (mem_filter.mp h).2
  calc
    _ = peaks α (pos p) A B (diag (pos p) A B F) := by
      refine sum_congr rfl fun r hr => ?_
      obtain ⟨hu,hv,hl,_⟩ := data_eq (pos p) A B r (mem_powerset.mp hr)
      unfold peakProbe diag
      dsimp
      rw [hu,hv,hl]
    _ = _ := he
    _ = _ := by
      refine sum_congr rfl fun r hr => ?_
      obtain ⟨hu,hv,_,hl⟩ := data_eq (pos p) A B r (mem_powerset.mp hr)
      unfold valleyProbe contracted contract diag
      dsimp
      rw [hu,hv,hl]
      simp only [add_assoc]

end
end StanleyJackNearPieri.Exchange
