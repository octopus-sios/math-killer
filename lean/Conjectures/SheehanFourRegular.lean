import Conjectures.Sheehan.Normalize
import Conjectures.SheehanStarsA
import Conjectures.SheehanStarsB
import Conjectures.SheehanStarsC
import Conjectures.SheehanStarsD
import Conjectures.SheehanStarsE
import Conjectures.SheehanStarsF
import Conjectures.SheehanStarsG
import Conjectures.SheehanStarsH
import Conjectures.SheehanStarsI
import Conjectures.SheehanStarsJ
import Conjectures.SheehanStarsK
import Conjectures.SheehanStarsL
import Conjectures.SheehanStarsM
import Conjectures.SheehanStarsN
import Conjectures.SheehanStarsO
import Conjectures.SheehanStarsP
import Conjectures.SheehanStarsQ
import Conjectures.SheehanStarsR
import Conjectures.SheehanStarsS
import Conjectures.SheehanStarsT
import Conjectures.SheehanStarsU
import Conjectures.SheehanStarsV
import Conjectures.SheehanStarsW
import Conjectures.SheehanStarsX
import Conjectures.SheehanJoins01
import Conjectures.SheehanJoins02
import Conjectures.SheehanJoins03
import Conjectures.SheehanJoins04
import Conjectures.SheehanJoins05
import Conjectures.SheehanJoins06
import Conjectures.SheehanJoins07
import Conjectures.SheehanJoins08
import Conjectures.SheehanJoins09

/-! # Hamiltonian multiplicity for quartic graphs of treewidth at most four -/
namespace Sheehan
open Sheet

/-- The catalogue groups 2,030 columns by boundary size and degree multiset. -/
theorem catalogue_size : classes.length = 68 ∧
    (classes.map fun a => a.main.width).sum = 2030 := by decide +kernel

/- Neither the seed tables nor the indices proposed as cover witnesses
are assumed correct. Every required transition is discharged by the
star and join lemmas, including checks of the relative orientations. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem finite_exclusion : Exclusion (Fin 6) := by
  have stars : ∀ a ∈ classes, ∀ q, In a.main q → Spoke Chairs a.boundary a.d q := by
    unfold classes
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
    exact ⟨spoke_d0_,
    spoke_d1_0,
    spoke_d2_00,
    spoke_d3_000,
    spoke_d4_0000,
    spoke_d5_00000,
    spoke_d2_22,
    spoke_d3_222,
    spoke_d3_233,
    spoke_d3_123,
    spoke_d3_224,
    spoke_d3_112,
    spoke_d4_1111,
    spoke_d4_2222,
    spoke_d4_1122,
    spoke_d4_0222,
    spoke_d4_2233,
    spoke_d4_2244,
    spoke_d4_2334,
    spoke_d4_3333,
    spoke_d4_1333,
    spoke_d4_1223,
    spoke_d4_0233,
    spoke_d4_1133,
    spoke_d4_1113,
    spoke_d4_0123,
    spoke_d4_1234,
    spoke_d4_2224,
    spoke_d4_1124,
    spoke_d4_0112,
    spoke_d5_01111,
    spoke_d5_02222,
    spoke_d5_11222,
    spoke_d5_01122,
    spoke_d5_00222,
    spoke_d5_12333,
    spoke_d5_22233,
    spoke_d5_02233,
    spoke_d5_02334,
    spoke_d5_13334,
    spoke_d5_03333,
    spoke_d5_11233,
    spoke_d5_12344,
    spoke_d5_11244,
    spoke_d5_11334,
    spoke_d5_12234,
    spoke_d5_22334,
    spoke_d5_12223,
    spoke_d5_22224,
    spoke_d5_23333,
    spoke_d5_01333,
    spoke_d5_01223,
    spoke_d5_00233,
    spoke_d5_01133,
    spoke_d5_01113,
    spoke_d5_00123,
    spoke_d5_33334,
    spoke_d5_22444,
    spoke_d5_22244,
    spoke_d5_23344,
    spoke_d5_01234,
    spoke_d5_02224,
    spoke_d5_11224,
    spoke_d5_11134,
    spoke_d5_01124,
    spoke_d5_00112,
    spoke_d5_11123,
    spoke_d5_22222,trivial⟩
  have joins : ∀ a ∈ active, Swept a := by
    change ∀ a ∈ [d2_22,
    d3_222,
    d3_233,
    d3_123,
    d3_224,
    d3_112,
    d4_1111,
    d4_2222,
    d4_1122,
    d4_0222,
    d4_2233,
    d4_2244,
    d4_2334,
    d4_3333,
    d4_1333,
    d4_1223,
    d4_0233,
    d4_1133,
    d4_1113,
    d4_0123,
    d4_1234,
    d4_2224,
    d4_1124,
    d4_0112,
    d5_01111,
    d5_02222,
    d5_11222,
    d5_01122,
    d5_00222,
    d5_12333,
    d5_22233,
    d5_02233,
    d5_02334,
    d5_13334,
    d5_03333,
    d5_11233,
    d5_12344,
    d5_11244,
    d5_11334,
    d5_12234,
    d5_22334,
    d5_12223,
    d5_22224,
    d5_23333,
    d5_01333,
    d5_01223,
    d5_00233,
    d5_01133,
    d5_01113,
    d5_00123,
    d5_33334,
    d5_22444,
    d5_22244,
    d5_23344,
    d5_01234,
    d5_02224,
    d5_11224,
    d5_11134,
    d5_01124,
    d5_00112,
    d5_11123,
    d5_22222], Swept a
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
    exact ⟨sweep_d2_22,
    sweep_d3_222,
    sweep_d3_233,
    sweep_d3_123,
    sweep_d3_224,
    sweep_d3_112,
    sweep_d4_1111,
    sweep_d4_2222,
    sweep_d4_1122,
    sweep_d4_0222,
    sweep_d4_2233,
    sweep_d4_2244,
    sweep_d4_2334,
    sweep_d4_3333,
    sweep_d4_1333,
    sweep_d4_1223,
    sweep_d4_0233,
    sweep_d4_1133,
    sweep_d4_1113,
    sweep_d4_0123,
    sweep_d4_1234,
    sweep_d4_2224,
    sweep_d4_1124,
    sweep_d4_0112,
    sweep_d5_01111,
    sweep_d5_02222,
    sweep_d5_11222,
    sweep_d5_01122,
    sweep_d5_00222,
    sweep_d5_12333,
    sweep_d5_22233,
    sweep_d5_02233,
    sweep_d5_02334,
    sweep_d5_13334,
    sweep_d5_03333,
    sweep_d5_11233,
    sweep_d5_12344,
    sweep_d5_11244,
    sweep_d5_11334,
    sweep_d5_12234,
    sweep_d5_22334,
    sweep_d5_12223,
    sweep_d5_22224,
    sweep_d5_23333,
    sweep_d5_01333,
    sweep_d5_01223,
    sweep_d5_00233,
    sweep_d5_01133,
    sweep_d5_01113,
    sweep_d5_00123,
    sweep_d5_33334,
    sweep_d5_22444,
    sweep_d5_22244,
    sweep_d5_23344,
    sweep_d5_01234,
    sweep_d5_02224,
    sweep_d5_11224,
    sweep_d5_11134,
    sweep_d5_01124,
    sweep_d5_00112,
    sweep_d5_11123,
    sweep_d5_22222,trivial⟩
  exact (orbit_checks stars joins).split.closed.exclusion

variable {V : Type} [DecidableEq V] [Fintype V] {G : Edges V}

/-- Counts of Hamilton cycles using and avoiding a given edge, as edge sets. -/
theorem edge_gap (s : Simple G) (q : Regular G 4) (w : WidthLE G 4) :
    ∀ e ∈ G, Gap (uses G e).card ∧ Gap (avoids G e).card :=
  (reduction s q w (six_suffices finite_exclusion)).1

/-- A nonempty Hamiltonian quartic graph of width at most four has at least twelve tours. -/
theorem twelve [Nonempty V] (s : Simple G) (q : Regular G 4) (w : WidthLE G 4)
    (ham : (cycles G).Nonempty) : 12 ≤ (cycles G).card :=
  twelve_of_edge (edge_gap s q w) ham

/-- Sheehan’s conclusion in this width range, starting with any given cycle. -/
theorem second [Nonempty V] (s : Simple G) (q : Regular G 4) (w : WidthLE G 4)
    {C : Edges V} (h : C ∈ cycles G) : ∃ D ∈ cycles G, D ≠ C := by
  have t := twelve s q w ⟨C,h⟩
  exact Finset.exists_mem_ne (by omega) C

theorem width_lower_bound [Nonempty V] (s : Simple G) (q : Regular G 4)
    {k : ℕ} (w : WidthLE G k) : 4 ≤ k := by
  obtain ⟨x,h⟩ := w.small s
  rwa [q] at h

end Sheehan
