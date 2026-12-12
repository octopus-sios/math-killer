import Conjectures.FiveRegular.Graph
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod

/-!
Projecting elementary abelian voltages. To see several obstructions
simultaneously we work directly with the subspaces of forms giving
flat restrictions. No choice of cycle basis is needed here.
-/

namespace FiveRegular.Voltage

variable {V E A B : Type} (G : Graph V E)

def lift [Add A] (s : E → A) : Graph (V × A) (E × A) where
  src z := (G.src z.1,z.2)
  dst z := (G.dst z.1,z.2 + s z.1)
  loopless z e := G.loopless z.1 (congrArg Prod.fst e)

def Flat [Add A] (s : E → A) (D : E → Prop) : Prop :=
  ∃ h : V → A, ∀ e, D e → h (G.src e) + s e = h (G.dst e)

variable {K I : Type} [Field K] [Fintype K]

private theorem avoid {ι : Type} (L : List ι)
    (bad : ι → K → Prop)
    (unique : ∀ i ∈ L, ∀ a b, bad i a → bad i b → a = b)
    (len : L.length < Fintype.card K) : ∃ a : K, ∀ i ∈ L, ¬ bad i a := by
  classical
  let f (i : ι) := if h : ∃ a, bad i a then h.choose else (0 : K)
  have hc : (L.map f).toFinset.card < (Finset.univ : Finset K).card :=
    lt_of_le_of_lt (by simpa using (List.toFinset_card_le (l := L.map f)))
      (show L.length < (Finset.univ : Finset K).card by simpa)
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨a,fun i hi h => ha (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,hi,?_⟩))⟩
  have hex : ∃ a, bad i a := ⟨a,h⟩
  dsimp only [f]
  rw [dite_eq_left hex]
  exact unique i hi _ _ hex.choose_spec h

theorem project (s : E → I → K) (L : List (E → Prop))
    (ok : ∀ D ∈ L, ¬ Flat G s D) (hl : L.length ≤ Fintype.card K) :
    ∃ f : (I → K) →ₗ[K] K, ∀ D ∈ L, ¬ Flat G (f ∘ s) D := by
  classical
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons D L ih =>
    rw [List.length_cons] at hl
    have old := fun U h => ok U (List.mem_cons_of_mem D h)
    obtain ⟨f,hf⟩ := ih old (by omega)
    by_cases h : Flat G (f ∘ s) D
    · obtain ⟨g,hg⟩ : ∃ g : (I → K) →ₗ[K] K, ¬ Flat G (g ∘ s) D := by
        by_contra! h
        have h' (i : I) := h (LinearMap.proj i)
        unfold Flat at h'
        choose u hu using h'
        exact ok D (by simp) ⟨fun v i => u i v,fun e he => funext (fun i => hu i e he)⟩
      let F (a : K) := g + a • f
      have lin (a : K) (e : E) : (F a ∘ s) e = g (s e) + a * f (s e) := rfl
      have one (U) (hu : U ∈ L) (a b : K) (ha : Flat G (F a ∘ s) U)
          (hb : Flat G (F b ∘ s) U) : a = b := by
        by_contra hab
        obtain ⟨x,hx⟩ := ha
        obtain ⟨y,hy⟩ := hb
        apply hf U hu
        refine ⟨fun v => (x v - y v) / (a-b), fun e he => ?_⟩
        specialize hx e he
        specialize hy e he
        rw [lin] at hx hy
        dsimp only [Function.comp_apply]
        rw [← hx, ← hy, add_sub_add_comm, add_sub_add_left_eq_sub, ← sub_mul,
          add_div, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hab)]
      obtain ⟨a,ha⟩ := avoid L (fun U a => Flat G (F a ∘ s) U) one hl
      refine ⟨F a, ?_⟩
      intro U hu
      rcases List.mem_cons.mp hu with rfl | hu
      · rintro ⟨x,hx⟩
        obtain ⟨y,hy⟩ := h
        apply hg
        refine ⟨fun v => x v - a * y v, fun e he => ?_⟩
        dsimp only
        rw [← hx e he, ← hy e he, lin]
        simp only [Function.comp_def]
        ring
      · exact ha U hu
    · exact ⟨f,by simpa using And.intro h hf⟩

end FiveRegular.Voltage
