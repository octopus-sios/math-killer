import Conjectures.Schrijver.Graph
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Partition sums and the vertex moment identity. The spin variables range
over the ambient vertex type; normalization removes the dummy variables. -/
namespace SchrijverEulerianOrientations.Graph
open Finset
noncomputable section
variable {V C : Type*} [LinearOrder V] [Fintype V] [Fintype C]
variable (G : Graph V)

def term (s : Finset V) (M : V → V → C → C → ℝ) (u : V → C → ℝ) (σ : V → C) : ℝ :=
  (∏ v ∈ s, u v (σ v)) * ∏ e ∈ G.edges s, M e.1 e.2 (σ e.1) (σ e.2)

def spin (s : Finset V) (M : V → V → C → C → ℝ) (u : V → C → ℝ) : ℝ :=
  (∑ σ, G.term s M u σ) * (Fintype.card C : ℝ)^s.card / (Fintype.card C : ℝ)^Fintype.card V

variable [Nonempty C] {G} {M : V → V → C → C → ℝ} {u : V → C → ℝ}
  {w : V} {s : Finset V}

@[simp] theorem spin_empty : G.spin ∅ M u = 1 := by
  have hc : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  simp [spin, term, edges, hc.ne']

def updateField (G : Graph V) (M : V → V → C → C → ℝ)
    (u : V → C → ℝ) (w : V) (x : C) (v : V) (y : C) :=
  if G.adj w v then u v y * M w v x y else u v y

omit [Nonempty C] in
theorem spin_congr {u' : V → C → ℝ} (h : ∀ v ∈ s, ∀ i, u v i = u' v i) :
    G.spin s M u = G.spin s M u' := by
  unfold spin
  congr 2
  apply sum_congr rfl
  intro σ _
  unfold term
  rw [prod_congr rfl (fun v hv => h v hv (σ v))]

theorem spin_step (hw : w ∈ s) (hm : ∀ i j x y, M i j x y = M j i y x) (u : V → C → ℝ) :
    G.spin s M u = ∑ x, u w x * G.spin (s.erase w) M (G.updateField M u w x) := by
  let sw : C × (V → C) → C × (V → C) :=
    fun p => (p.2 w, Function.update p.2 w p.1)
  have hs : Function.Involutive sw := by
    rintro ⟨x,σ⟩
    simp [sw]
  have ht (x : C) (σ : V → C) :
      G.term s M u (Function.update σ w x) =
        u w x * G.term (s.erase w) M (G.updateField M u w x) σ := by
    let τ := Function.update σ w x
    have hu : (∏ i ∈ s.erase w, G.updateField M u w x i (σ i)) =
        (∏ i ∈ s.erase w, u i (τ i)) * ∏ i ∈ G.N s w, M w i (τ w) (τ i) := by
      rw [← G.N_erase, N, prod_filter, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i hi
      simp [τ, Function.update_of_ne (mem_erase.mp hi).1, updateField, mul_ite]
    have he : (∏ e ∈ G.edges (s.erase w), M e.1 e.2 (τ e.1) (τ e.2)) =
        ∏ e ∈ G.edges (s.erase w), M e.1 e.2 (σ e.1) (σ e.2) := by
      apply prod_congr rfl
      intro e he
      obtain ⟨⟨h,k⟩,_⟩ := G.mem_edges.mp he
      simp [τ, Function.update_of_ne (mem_erase.mp h).1, Function.update_of_ne (mem_erase.mp k).1]
    unfold term
    rw [← mul_prod_erase _ _ hw, G.edges_prod hw (fun i j => M i j (τ i) (τ j))
      (fun i j => hm _ _ _ _), hu, he]
    simp only [τ, Function.update_self]
    ring
  have h := Equiv.sum_comp hs.toPerm (fun p => G.term s M u p.2)
  change (∑ p : C × (V → C), G.term s M u (Function.update p.2 w p.1)) = _ at h
  simp only [Fintype.sum_prod_type, ht, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
  unfold spin
  simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  rw [h, show s.card = (s.erase w).card + 1 from (card_erase_add_one hw).symm, pow_succ]
  ring

/-- Two complex coordinates at each site. Expanding one symmetric contraction
per edge gives the sum of products of local moments over all orientations. -/
def moment (a b : C → ℂ) (u : C → ℝ) (j k : ℕ) :=
  ∑ x, (u x : ℂ) * (a x ^ j * b x ^ k)

omit [Fintype V] in
private theorem endpoint_prod (f : ↥(G.edges s) → V) (hf : ∀ e, f e ∈ s)
    (a : V → ℂ) : (∏ e, a (f e)) = ∏ v ∈ s, a v ^ #{e | f e = v} := by
  simp only [← prod_const, prod_filter]
  rw [prod_comm]
  apply prod_congr rfl
  intro e _
  rw [prod_ite_eq, ite_eq_left (hf e)]

omit [Nonempty C] in
private theorem expanded (a b : V → C → ℂ)
    (hm : ∀ i j x y, (M i j x y : ℂ) = a i x * b j y + b i x * a j y)
    (σ : V → C) :
    (G.term s M u σ : ℂ) = ∑ o : G.Dir s, ∏ i ∈ s, (u i (σ i) : ℂ) *
      (a i (σ i) ^ outs o i * b i (σ i) ^ ins o i) := by
  unfold term
  rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod,
    prod_subtype (G.edges s) (p := fun e => e ∈ G.edges s) (fun _ => Iff.rfl)]
  let F (e : ↥(G.edges s)) (d : Bool) :=
    a (if d then e.val.1 else e.val.2) (σ (if d then e.val.1 else e.val.2)) *
    b (if d then e.val.2 else e.val.1) (σ (if d then e.val.2 else e.val.1))
  have he (e : ↥(G.edges s)) :
      (M e.val.1 e.val.2 (σ e.val.1) (σ e.val.2) : ℂ) = ∑ d, F e d := by
    rw [hm, Fintype.sum_bool]
    simp [F, mul_comm]
  simp only [he]
  rw [Fintype.prod_sum F, mul_sum]
  apply sum_congr rfl
  intro o _
  have hx (e : ↥(G.edges s)) : tail o e ∈ s ∧ head o e ∈ s := by
    obtain ⟨⟨h,k⟩,_⟩ := G.mem_edges.mp e.property
    unfold tail head
    split <;> tauto
  unfold F
  rw [prod_mul_distrib]
  change _ * ((∏ e, a (tail o e) (σ (tail o e))) * ∏ e, b (head o e) (σ (head o e))) = _
  rw [
      endpoint_prod (tail o) (fun e => (hx e).1) (fun i => a i (σ i)),
      endpoint_prod (head o) (fun e => (hx e).2) (fun i => b i (σ i))]
  simp only [prod_mul_distrib, outs, ins]

theorem spin_moments (a b : V → C → ℂ)
    (hm : ∀ i j x y, (M i j x y : ℂ) = a i x * b j y + b i x * a j y)
    (G : Graph V) (s : Finset V) (u : V → C → ℝ) :
    (G.spin s M u : ℂ) = ∑ o : G.Dir s,
      ∏ i ∈ s, moment (a i) (b i) (u i) (outs o i) (ins o i) := by
  classical
  have hc : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq : (Fintype.card C : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold spin
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum]
  simp only [Complex.ofReal_pow, Complex.ofReal_natCast, expanded a b hm]
  rw [sum_comm, sum_mul, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro o _
  let f (i : V) (x : C) := (u i x : ℂ) * (a i x ^ outs o i * b i x ^ ins o i)
  have h := (Fintype.prod_sum (κ := fun _ : V => C)
    (fun i x => if i ∈ s then f i x else (1:ℂ))).symm
  have hi (g : V → ℂ) : (∏ i, if i ∈ s then g i else 1) = ∏ i ∈ s, g i := by
    rw [← prod_filter]; simp
  have hb (i : V) : (∑ x, if i ∈ s then f i x else (1:ℂ)) =
      if i ∈ s then ∑ x, f i x else (Fintype.card C : ℂ) := by
    by_cases h : i ∈ s <;> simp [h]
  simp only [hb] at h
  have ha (σ : V → C) : (∏ i, if i ∈ s then f i (σ i) else 1) =
      ∏ i ∈ s, f i (σ i) := hi _
  simp only [ha, prod_ite, prod_const] at h
  change (∑ σ : V → C, ∏ i ∈ s, f i (σ i)) * _ * _ = _
  have ha' : univ.filter (fun i => i ∈ s) = s := by ext; simp
  have hn := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ s)
  rw [ha', card_univ, add_comm] at hn
  rw [h, ha', mul_assoc _ (_ ^ _) (_ ^ _), ← pow_add, hn,
    mul_inv_cancel_right₀ (pow_ne_zero _ hq)]
  rfl

end
end SchrijverEulerianOrientations.Graph
