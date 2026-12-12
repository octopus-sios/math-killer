import Conjectures.NbKReduction

/-! Relabeling preserves both first-hit constants. This allows the
maximum to be taken over the finite type of graphs on Fin n. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V W ι : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype ι]
variable {G : Net V}


def relabel (G : Net V) (e : V ≃ W) : Net W where
  N w := (G.N (e.symm w)).image e
  sym := by
    intro x y he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    rw [e.symm_apply_apply]
    exact mem_image.mpr ⟨_,G.sym hz,e.apply_symm_apply x⟩
  simple := by
    intro w he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    rw [e.symm_apply_apply] at hz
    exact G.simple z hz
  conn := by
    intro P a ha step b
    have hu := G.conn (fun x => P (e x)) (e.symm a) (by simpa) (by
      intro x y hx hy
      exact step _ _ hx (by rw [e.symm_apply_apply]; exact mem_image_of_mem e hy)) (e.symm b)
    simpa using hu

variable (e : V ≃ W)

theorem relabel_N (G : Net V) (x : V) :
    (G.relabel e).N (e x) = (G.N x).image e := by simp [relabel]

theorem relabel_mem (G : Net V) (x y : V) :
    e y ∈ (G.relabel e).N (e x) ↔ y ∈ G.N x := by
  rw [relabel_N]
  simp [mem_image,e.injective.eq_iff]

theorem relabel_ok (h : G.Admissible) : (G.relabel e).Admissible := by
  obtain ⟨x,hx⟩ := h.high
  refine ⟨fun y => ?_,e x,?_⟩
  · rcases e.surjective y with ⟨z,rfl⟩
    rw [relabel_N,card_image_of_injective _ e.injective]
    exact h.low z
  · rw [relabel_N,card_image_of_injective _ e.injective]; exact hx

theorem relabel_d (G : Net V) (x : V) : (G.relabel e).d (e x) = G.d x := by
  rw [d,d,relabel_N,card_image_of_injective _ e.injective]

theorem relabel_D (G : Net V) : (G.relabel e).D = G.D := by
  rw [D, ← Equiv.sum_comp e (G.relabel e).d]
  exact sum_congr rfl fun x _ => relabel_d e G x

theorem relabel_P (G : Net V) (f : W → W → ℝ) (x y : V) :
    (G.relabel e).P f (e x) (e y) = G.P (fun a b => f (e a) (e b)) x y := by
  have he : ((G.N y).image e).erase (e x) = ((G.N y).erase x).image e := by
    ext z
    obtain ⟨w,rfl⟩ := e.surjective z
    simp [mem_erase,mem_image,e.injective.eq_iff]
  rw [P,P,relabel_N,he,relabel_d,sum_image e.injective.injOn]

theorem relabel_survive (G : Net V) (T : W → W → Prop) (n : ℕ) (x y : V) :
    (G.relabel e).survive T n (e x) (e y) =
      G.survive (fun a b => T (e a) (e b)) n x y := by
  induction n generalizing x y with
  | zero => simp only [survive,relabel_mem]
  | succ n ih =>
    rw [survive,survive,relabel_P]
    simp only [ih,relabel_mem]

theorem relabel_hit (G : Net V) (T : W → W → Prop) (x y : V) :
    (G.relabel e).hit T (e x) (e y) = G.hit (fun a b => T (e a) (e b)) x y := by
  unfold hit
  exact tsum_congr fun n => relabel_survive e G T n x y

theorem relabel_arcs (G : Net V) (f : W → W → ℝ) :
    (G.relabel e).arcs f = G.arcs (fun x y => f (e x) (e y)) := by
  unfold arcs
  rw [← Equiv.sum_comp e (fun x => ∑ y ∈ (G.relabel e).N x, f x y)]
  exact sum_congr rfl fun x _ => by rw [relabel_N,sum_image e.injective.injOn]

theorem relabel_KE (G : Net V) : (G.relabel e).KE = G.KE := by
  have eq (a t : V) : (G.relabel e).arcs ((G.relabel e).hit
      (fun x y => x = e a ∧ y = e t)) = G.arcs (G.hit (fun x y => x = a ∧ y = t)) := by
    rw [relabel_arcs]
    simp only [relabel_hit,e.injective.eq_iff]
  rw [KE, KE, relabel_D]
  congr 1
  rw [← Equiv.sum_comp e (fun t => ∑ a ∈ (G.relabel e).N t,
    (G.relabel e).arcs ((G.relabel e).hit (fun x y => x = a ∧ y = t)))]
  refine sum_congr rfl fun t _ => ?_
  rw [relabel_N,sum_image e.injective.injOn]
  exact sum_congr rfl fun a _ => eq a t

theorem relabel_vertex (G : Net V) (x t : V) :
    (G.relabel e).vertexTime (e x) (e t) = G.vertexTime x t := by
  simp only [vertexTime,e.injective.eq_iff,avg,div,relabel_d,relabel_N,
    sum_image e.injective.injOn,relabel_hit]

theorem relabel_KV (G : Net V) : (G.relabel e).KV = G.KV := by
  rw [KV,KV,relabel_D]
  congr 1
  unfold total
  rw [← Equiv.sum_comp e (fun t => (G.relabel e).d t *
    ∑ x, (G.relabel e).d x * (G.relabel e).vertexTime x t)]
  refine sum_congr rfl fun t _ => ?_
  rw [relabel_d,← Equiv.sum_comp e (fun x =>
    (G.relabel e).d x * (G.relabel e).vertexTime x (e t))]
  simp only [relabel_d,relabel_vertex]

end Net
end NbK
