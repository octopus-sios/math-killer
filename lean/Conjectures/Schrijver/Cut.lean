import Conjectures.Schrijver.Components

/-! Gluing by Cauchy–Schwarz. Work with the exact six-phase filter,
splitting the signed interaction on each crossing into two real features.
This gives a sum-of-squares interpretation without indexing orientations
of a cut by ordered endpoint conventions. -/
namespace SchrijverEulerianOrientations.Cut
open Finset
noncomputable section
open scoped Classical

variable {V I : Type*} [LinearOrder V] [Fintype I] {G : Graph V}
  {s t : Finset V} {f g : I → V}
abbrev F := Hex.F

structure Bridge (G : Graph V) (s t : Finset V) (f g : I → V) : Prop where
  dis : Disjoint s t
  left : ∀ i, f i ∈ s
  right : ∀ i, g i ∈ t
  l_inj : Function.Injective f
  r_inj : Function.Injective g
  cross : ∀ x ∈ s, ∀ y ∈ t, G.adj x y ↔ ∃ i, f i=x ∧ g i=y

theorem Bridge.rev (h : Bridge G s t f g) : Bridge G t s g f := by
  refine ⟨h.dis.symm,h.right,h.left,h.r_inj,h.l_inj,?_⟩
  intro i hi j hj
  rw [G.flip,h.cross j hj i hi]; simp [and_comm]

def M (i j : F) : ℝ := Hex.hex.mat i j
theorem sym (i j) : M i j = M j i := by rw [M,M,Hex.sym]

def feature (i : F) (b : Bool) : ℝ :=
  if b then Real.sqrt 2 * (Hex.hex.a i).1 else Real.sqrt 6 * (Hex.hex.a i).2

theorem gram (i j : F) : M i j = ∑ b, feature i b * feature j b := by
  have he := Hex.hex.edge i j
  change 2 * ((Hex.hex.a i).1*(Hex.hex.a j).1 - (-3)*(Hex.hex.a i).2*(Hex.hex.a j).2) =
    Hex.hex.mat i j * (1:ℤ)^2 at he
  rw [one_pow,mul_one] at he
  simp only [M,← he,Fintype.sum_bool,feature,ite_true,Bool.false_eq_true,ite_false]
  push_cast
  linear_combination
    -((Hex.hex.a i).1:ℝ)*(Hex.hex.a j).1 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2) -
    ((Hex.hex.a i).2:ℝ)*(Hex.hex.a j).2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)

def both (G : Graph V) (s : Finset V) (σ : V → F) :=
  ∏ e ∈ G.edges s, M (σ e.1) (σ e.2)

theorem both_split (h : Disjoint s t) (G : Graph V) (σ : V → F) :
    both G (s ∪ t) σ =
      both G s σ * both G t σ * ∏ x ∈ s, ∏ y ∈ G.N t x, M (σ x) (σ y) := by
  induction s using Finset.induction_on with
  | empty => simp [both,Graph.edges]
  | @insert w s hw ih =>
    obtain ⟨ht,hd⟩ := disjoint_insert_left.mp h
    have hu : G.N (insert w (s ∪ t)) w = G.N (insert w s) w ∪ G.N t w := by
      rw [← insert_union,Graph.N,filter_union]; rfl
    have hh : Disjoint (G.N (insert w s) w) (G.N t w) :=
      h.mono (filter_subset _ _) (filter_subset _ _)
    specialize ih hd
    unfold both at *
    rw [insert_union,G.edges_prod (mem_insert_self _ _) (fun i j => M (σ i) (σ j))
      (fun _ _ => sym _ _),G.edges_prod (mem_insert_self w s) (fun i j => M (σ i) (σ j))
      (fun _ _ => sym _ _),erase_insert hw,erase_insert (by simp [hw,ht]),ih,hu,
      prod_union hh,prod_insert hw]
    ring

theorem Bridge.right_prod (h : Bridge G s t f g) {x : V} (hx : x ∈ s) (a : V → ℝ) :
    (∏ y ∈ G.N t x, a y) = ∏ i, if f i=x then a (g i) else 1 := by
  have he : G.N t x = (univ.filter fun i => f i=x).image g := by
    ext y
    simp only [Graph.mem_N,mem_image,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨hy,ha⟩ => (h.cross _ hx _ hy).mp ha,
      fun ⟨i,hi,hy⟩ => ⟨hy ▸ h.right i,(h.cross _ hx _ (hy ▸ h.right i)).mpr ⟨i,hi,hy⟩⟩⟩
  rw [he,prod_image h.r_inj.injOn,prod_filter]

def node (k : ℕ) (i : F) : ℝ := (Hex.hex.start k i : ℝ) / 36^(k/2)

def mass (G : Graph V) (s : Finset V) (d : V → ℕ) (σ : V → F) :=
  (∏ i ∈ s, node (d i) (σ i)) * both G s σ

def half (G : Graph V) (s : Finset V) (d : V → ℕ) (f : I → V)
    (z : I → Bool) (σ : V → F) := mass G s d σ * ∏ i, feature (σ (f i)) (z i)

theorem expand (h : Bridge G s t f g) (d : V → ℕ) (σ : V → F) :
    mass G (s ∪ t) d σ = ∑ z : I → Bool, half G s d f z σ * half G t d g z σ := by
  have he : (∏ x ∈ s, ∏ y ∈ G.N t x, M (σ x) (σ y)) =
      ∏ i, M (σ (f i)) (σ (g i)) := by
    rw [prod_congr rfl (fun x hx => h.right_prod hx (fun y => M (σ x) (σ y))),prod_comm]
    apply prod_congr rfl
    intro i _
    rw [prod_ite_eq,ite_eq_left (h.left i)]
  unfold half mass
  rw [prod_union h.dis,both_split h.dis,he,
    prod_congr rfl (fun i _ => gram (σ (f i)) (σ (g i))),
    Fintype.prod_sum (κ := fun _ : I => Bool)
      (fun i b => feature (σ (f i)) b * feature (σ (g i)) b)]
  simp only [mul_sum,prod_mul_distrib]
  apply sum_congr rfl
  intros; ring

variable [Fintype V]

theorem mass_count (h : ∀ v ∈ s, EvenTo 10 (G.deg s v)) :
    (∑ σ, mass G s (G.deg s) σ) = (G.count s:ℝ)*6^Fintype.card V := by
  have he := Hex.formula h
  simp only [Grid.S,Graph.spin,Fintype.card_fin,Hex.F,Graph.term,prod_mul_distrib,prod_const] at he
  norm_num only [Nat.cast_ofNat] at he
  unfold mass both node M
  simp only [prod_div_distrib,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  rw [div_eq_iff (by positivity)]
  have he' := (div_eq_iff (by positivity)).mp he
  apply mul_right_cancel₀ (by positivity : (6:ℝ)^s.card ≠ 0)
  rw [he']; ring

def side (G : Graph V) (s : Finset V) (d : V → ℕ) (f : I → V) (z : I → Bool) :=
  (∑ σ, half G s d f z σ) / 6^Fintype.card V

theorem half_eq {d : V → ℕ} {σ τ : V → F} (h : ∀ x ∈ s, σ x=τ x)
    (hf : ∀ i, f i ∈ s) (z : I → Bool) : half G s d f z σ = half G s d f z τ := by
  unfold half mass both
  rw [prod_congr rfl (fun x hx => congrArg (node (d x)) (h x hx)),
    prod_congr rfl (fun e he => congrArg₂ M (h _ (G.mem_edges.mp he).1.1)
      (h _ (G.mem_edges.mp he).1.2)),
    prod_congr rfl (fun i _ => congrArg (fun y => feature y (z i)) (h _ (hf i)))]

theorem glue (h : Bridge G s t f g) (hd : ∀ v ∈ s ∪ t, EvenTo 10 (G.deg (s ∪ t) v)) :
    (G.count (s ∪ t):ℝ) =
    ∑ z, side G s (G.deg (s ∪ t)) f z * side G t (G.deg (s ∪ t)) g z := by
  let d := G.deg (s ∪ t)
  let sw (p : (V → F) × (V → F)) :=
    ((fun x => if x ∈ s then p.1 x else p.2 x),(fun x => if x ∈ s then p.2 x else p.1 x))
  have hs : Function.Involutive sw := by
    intro p; ext i <;> by_cases hi : i ∈ s <;> simp [sw,hi]
  have hc : Fintype.card (V → F) = 6^Fintype.card V := by simp [F,Hex.F]
  have he (z : I → Bool) :
      side G s d f z * side G t d g z * 6^Fintype.card V =
      ∑ σ, half G s d f z σ * half G t d g z σ := by
    let A := half G s d f z
    let B := half G t d g z
    have hv (p : (V → F) × (V → F)) : A (sw p).1 * B (sw p).1 = A p.1 * B p.2 :=
      congrArg₂ (· * ·) (half_eq (fun x hx => by simp [sw,hx]) h.left z)
        (half_eq (fun x hx => by simp [sw,disjoint_right.mp h.dis hx]) h.right z)
    have ho := Equiv.sum_comp hs.toPerm (fun p => A p.1 * B p.1)
    change (∑ p, A (sw p).1 * B (sw p).1) = _ at ho
    simp only [hv,Fintype.sum_prod_type, sum_const,card_univ,nsmul_eq_mul,hc,
      Nat.cast_pow,Nat.cast_ofNat,← mul_sum,← sum_mul] at ho
    change (∑ σ, A σ) / _ * ((∑ σ, B σ) / _) * _ = _
    field_simp
    linarith
  apply mul_right_cancel₀ (by positivity : (6:ℝ)^Fintype.card V ≠ 0)
  rw [← mass_count hd,sum_mul]
  simp only [expand h]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => (he z).symm

end
end SchrijverEulerianOrientations.Cut
