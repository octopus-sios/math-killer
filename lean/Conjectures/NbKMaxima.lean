import Conjectures.NbKRelabel
import Conjectures.NbKLocal
import Conjectures.NbKWitness

/-! Li–Sun–Yang §6: order-n maxima for both first-hit clocks.
Constants in the quadratic errors are explicit, not optimized. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false


inductive Clock
  | edge
  | vertex

namespace Clock
open Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}

/-- The two choices are the directed-edge double average and the
degree-weighted vertex first-hit double average, respectively. -/
def read (c : Clock) (G : Net V) := match c with
  | edge => G.KE
  | vertex => G.KV

theorem cases_read (c : Clock) (G : Net V) : c.read G = G.KE ∨ c.read G = G.KV := by
  cases c <;> simp [read]

private theorem injN : Function.Injective (Net.N (V := V)) := by
  rintro ⟨N,_,_,_⟩ ⟨N',_,_,_⟩ e
  change N = N' at e
  subst N'
  rfl

local instance : Fintype (Net V) :=
  Fintype.ofInjective Net.N injN

def graphs (n : ℕ) := (univ : Finset (Net (Fin n))).filter Net.Admissible

/-- The order-n maximum; zero by convention for the empty family. -/
def maximum (c : Clock) (n : ℕ) :=
  if h : (graphs n).Nonempty then (graphs n).sup' h (fun G => c.read G) else 0

theorem le_maximum (c : Clock) (h : G.Admissible) : c.read G ≤ c.maximum (Fintype.card V) := by
  let e := Fintype.equivFin V
  have hm : G.relabel e ∈ graphs (Fintype.card V) :=
    mem_filter.mpr ⟨mem_univ _, relabel_ok e h⟩
  have eq : c.read (G.relabel e) = c.read G := by
    cases c with
    | edge => exact relabel_KE e G
    | vertex => exact relabel_KV e G
  rw [← eq, maximum, dif_pos (show (graphs (Fintype.card V)).Nonempty from ⟨_,hm⟩)]
  exact le_sup' (fun g => c.read g) hm

theorem attained (c : Clock) (n : ℕ) (hn : 12 ≤ n) :
    ∃ G : Net (Fin n), G.Admissible ∧ c.maximum n = c.read G := by
  obtain ⟨a,b,k,Q,eq,h,_⟩ := witnesses n hn
  have he := relabel_ok (Fintype.equivFinOfCardEq eq) h
  have hne : (graphs n).Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  obtain ⟨G,hm,hmax⟩ := (graphs n).exists_max_image (fun g => c.read g) hne
  refine ⟨G,(mem_filter.mp hm).2,?_⟩
  rw [maximum,dif_pos hne]
  exact le_antisymm (sup'_le hne _ hmax) (le_sup' (fun g => c.read g) hm)

def error : ℝ := 75 + allowance (24*Block.toll) (Block.toll/26400)

theorem error_range : 0 ≤ error ∧ error + 32 ≤ (10:ℝ)^26 := by
  norm_num [error, allowance, width, Collapse.strip, Block.toll]

theorem upper (c : Clock) (h : G.Admissible) :
    c.read G ≤ order V ^ 3 / 297 + error * order V ^ 2 :=
  upper_of_routing h (by norm_num [Block.toll] : 0 < Block.toll)
    (by norm_num [Block.toll]) (by norm_num [Block.toll] : 0 ≤ 24*Block.toll)
    Block.routing _ (c.cases_read _)

theorem bounds (c : Clock) (n : ℕ) (hn : 12 ≤ n) :
    (n:ℝ)^3/297 - 32*(n:ℝ)^2 ≤ c.maximum n ∧
      c.maximum n ≤ (n:ℝ)^3/297 + error*(n:ℝ)^2 := by
  constructor
  · obtain ⟨_,_,_,Q,eq,h,hw⟩ := witnesses n hn
    have le := c.le_maximum h
    rw [eq] at le
    exact (hw _ (c.cases_read Q)).trans le
  · obtain ⟨G,h,eq⟩ := c.attained n hn
    rw [eq]
    simpa only [order,Fintype.card_fin] using c.upper h

theorem quadratic (c : Clock) (n : ℕ) (hn : 12 ≤ n) :
    |c.maximum n - (n:ℝ)^3/297| ≤ 10^26 * (n:ℝ)^2 := by
  obtain ⟨l,u⟩ := c.bounds n hn
  obtain ⟨e1,e2⟩ := error_range
  rw [abs_le]
  constructor <;> linarith only [l,u,mul_le_mul_of_nonneg_right e2 (sq_nonneg (n:ℝ)),
    mul_nonneg e1 (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]

end Clock
end NbK
