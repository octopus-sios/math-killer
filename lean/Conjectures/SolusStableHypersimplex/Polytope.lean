import Conjectures.SolusStableHypersimplex.Lists
import Mathlib.Analysis.Convex.Combination
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Positivity

/-!
The actual convex hull in ℝⁿ, dilated and intersected with ℤⁿ.
A sorted list reconstructs the integer vector by counting tokens.
Pairing opposite tokens expresses it as a sum of vertices.
-/
noncomputable section
namespace SolusStableHypersimplex
open Finset Transfer
open scoped Pointwise

abbrev Space (n : ℕ) := Fin n → ℝ

/-- Zero-based standard basis vector. -/
def e (n a : ℕ) : Space n := fun i => if i.val=a then 1 else 0

/-- With a < b, the two inequalities say both arcs from a to b
have length ≥ r. We use this for positive r. -/
def vertices (n r : ℕ) : Set (Space n) :=
  {x | ∃ a b : ℕ, a < n ∧ b < n ∧ a+r ≤ b ∧ b+r ≤ a+n ∧ e n a + e n b = x}

def stable (n r : ℕ) : Set (Space n) := convexHull ℝ (vertices n r)

def lattice {n : ℕ} (p : Set (Space n)) (t : ℕ) : Set (Fin n → ℤ) :=
  {g | (fun i => (g i : ℝ)) ∈ (t:ℝ) • p}

def ehrhart {n : ℕ} (p : Set (Space n)) (t : ℕ) : ℕ := (lattice p t).ncard

variable {n r t a : ℕ}

def weight (n : ℕ) (p : Finset ℕ) : Space n →ₗ[ℝ] ℝ :=
  ∑ i ∈ p, if h : i<n then LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) ⟨i,h⟩ else 0

theorem weight_e (p : Finset ℕ) (ha : a<n) :
    weight n p (e n a) = if a∈p then 1 else 0 := by
  rw [weight,LinearMap.sum_apply]
  have F (i : ℕ) :
      (if h : i<n then LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) ⟨i,h⟩ else 0)
          (e n a) = if i=a then 1 else 0 := by
    by_cases b : i<n
    · simp [b,e]
    · simp [b,show i≠a by omega]
  simp_rw [F]
  simp

theorem total_vertex {x : Space n} (hx : x∈vertices n r) : weight n (range n) x = 2 := by
  obtain ⟨a,b,ha,hb,_,_,rfl⟩ := hx
  rw [map_add,weight_e _ ha,weight_e _ hb]
  norm_num [ha,hb]

private theorem constraints {x : Space n} (hx : x ∈ stable n r) (hr : r≤n) :
    (∀ i, 0 ≤ x i) ∧ weight n (range n) x = 2 ∧
    ∀ a < n, weight n (window n r a) x ≤ 1 := by
  refine ⟨fun i => ?_,?_,fun a ha => ?_⟩
  · change x ∈ {y : Space n | (0:ℝ) ≤
      (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i) y}
    apply convexHull_min _ (convex_halfSpace_ge (LinearMap.proj i).isLinear 0) hx
    rintro _ ⟨a,b,_,_,_,_,rfl⟩
    simp only [Set.mem_ofPred,LinearMap.proj_apply,Pi.add_apply,e]
    split_ifs <;> norm_num
  · exact convexHull_min (fun _ h => total_vertex h)
      (convex_hyperplane (weight n (range n)).isLinear 2) hx
  · change x ∈ {y | weight n (window n r a) y ≤ 1}
    apply convexHull_min _ (convex_halfSpace_le (weight n (window n r a)).isLinear 1) hx
    rintro _ ⟨b,c,hb,hc,f,g,rfl⟩
    simp only [Set.mem_ofPred,map_add,weight_e _ hb,weight_e _ hc]
    have H := not_both ha hr f g
    split_ifs <;> first | norm_num1; done | tauto

def histogram (n t : ℕ) (y : Seq) : Fin n → ℤ := fun i => freq (2*t) y i.val

private theorem to_lattice (hr : 0<r) (hn : 2*r ≤ n) {y : Seq} (h : Sorted n r t false y) :
    histogram n t y ∈ lattice (stable n r) t := by
  let v : ℕ → Space n := fun i => e n (y i) + e n (y (i+t))
  have V (i : ℕ) (hi : i ∈ range t) : v i ∈ stable n r := by
    apply subset_convexHull
    rw [mem_range] at hi
    have H := h.sep _ hi
    exact ⟨y i,y (i+t),h.bd _ (by omega),h.bd _ (by omega),by omega,by omega,rfl⟩
  have E : (fun i => (histogram n t y i : ℝ)) = ∑ i ∈ range t, v i := by
    funext j
    rw [sum_apply]
    simp only [v,e,Pi.add_apply,histogram,freq_sum,split_sum]
    push_cast
    rfl
  change _ ∈ (t:ℝ) • stable n r
  rw [E,Set.mem_smul_set]
  by_cases ht : t=0
  · subst t
    refine ⟨e n 0 + e n r,subset_convexHull ℝ _ ⟨0,r,by omega,by omega,
      by omega,by omega,rfl⟩,?_⟩
    simp
  have ht' : (t:ℝ)≠0 := by exact_mod_cast ht
  have H := (convex_convexHull ℝ (vertices n r)).sum_mem
    (w := fun _ => (t:ℝ)⁻¹) (fun _ _ => by positivity) (by simp [ht']) V
  exact ⟨_,H,by rw [← smul_sum,smul_inv_smul₀ ht']⟩

private theorem of_lattice (hr : r≤n) {g : Fin n → ℤ} (hg : g ∈ lattice (stable n r) t) :
    ∃ y ∈ tokens n r t false, histogram n t y = g := by
  obtain ⟨x,hx,E⟩ := Set.mem_smul_set.mp hg
  obtain ⟨b,c,z⟩ := constraints hx hr
  let f : ℕ → ℕ := fun a => if h : a<n then (g ⟨a,h⟩).toNat else 0
  have nonneg (i : Fin n) : 0 ≤ g i := by
    have H := congrFun E i
    change (t:ℝ) * x i = (g i:ℝ) at H
    exact_mod_cast (H ▸ mul_nonneg (Nat.cast_nonneg t) (b i) : (0:ℝ) ≤ (g i:ℝ))
  have eq (p : Finset ℕ) :
      (↑(∑ a ∈ p, f a) : ℝ) = (t:ℝ) * weight n p x := by
    rw [← smul_eq_mul,← map_smul,E,weight,LinearMap.sum_apply,Nat.cast_sum]
    apply sum_congr rfl
    intro a _
    by_cases ha : a<n
    · simp [ha,f]
      exact_mod_cast Int.toNat_of_nonneg (nonneg ⟨a,ha⟩)
    · simp [ha,f]
  have sum : ∑ a ∈ range n, f a = 2*t := by
    have H := eq (range n)
    rw [c,mul_comm] at H
    exact_mod_cast H
  obtain ⟨y,h,pad,bd,F⟩ := realize f sum
  have bound (a : ℕ) (ha : a<n) : ∑ i ∈ window n r a, freq (2*t) y i ≤ t := by
    have H : (↑(∑ i ∈ window n r a, f i) : ℝ) ≤ (t:ℝ) := by
      rw [eq]
      exact mul_le_of_le_one_right (by positivity) (z _ ha)
    rw [sum_congr (s₁:=window n r a) rfl (fun i hi => F i ((in_window ha hr).mp hi).1)]
    exact_mod_cast H
  refine ⟨y,mem_tokens.mpr ⟨bd,pad,h,?_⟩,?_⟩
  · exact separated hr h bd bound
  · funext i
    rw [histogram,F i.val i.isLt]
    simp [f,Int.toNat_of_nonneg (nonneg i)]

theorem lattice_image (hr : 0<r) (hn : 2*r ≤ n) (t : ℕ) :
    lattice (stable n r) t = ↑((tokens n r t false).image (histogram n t)) := by
  ext g
  rw [mem_coe,mem_image]
  constructor
  · exact of_lattice (by omega)
  · rintro ⟨y,hy,rfl⟩
    exact to_lattice hr hn (mem_tokens.mp hy)

theorem ehrhart_tokens (hr : 0<r) (hn : 2*r ≤ n) (t : ℕ) :
    ehrhart (stable n r) t = (tokens n r t false).card := by
  rw [ehrhart,lattice_image hr hn,Set.ncard_coe_finset]
  apply card_image_of_injOn
  intro y hy z hz e
  apply unique (mem_tokens.mp hy) (mem_tokens.mp hz)
  intro a ha
  exact Int.ofNat_injective (congrFun e ⟨a,ha⟩)

end SolusStableHypersimplex
