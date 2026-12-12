import Conjectures.Schrijver.Hex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Component removal, including sharp constants and structural equality. -/
namespace SchrijverEulerianOrientations
open Finset
noncomputable section

def c (r : ℕ) := (tour r : ℝ)^((↑(r+1):ℝ)⁻¹)

theorem c_pow (r : ℕ) : c r ^ (r+1) = tour r :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (Nat.succ_ne_zero _)

theorem c_pos {r} (hr : EvenTo 10 r) : 0 < c r := by
  have ht : 0 < tour r := by
    have : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact Real.rpow_pos_of_pos (by exact_mod_cast ht) _

namespace Graph
variable {V C : Type*} [LinearOrder V] [Fintype V] [Fintype C] [Nonempty C]
  {G : Graph V} {s t : Finset V}

def Separate (G : Graph V) (s t : Finset V) :=
  Disjoint s t ∧ ∀ i ∈ s, ∀ j ∈ t, ¬G.adj i j

omit [LinearOrder V] [Fintype V] [Fintype C] [Nonempty C] in
theorem Separate.rev (h : G.Separate s t) : G.Separate t s :=
  ⟨h.1.symm,fun i hi j hj ha => h.2 j hj i hi (G.sym ha)⟩

omit [Fintype V] [Fintype C] [Nonempty C] in
theorem Separate.deg (h : G.Separate s t) {i : V} (hi : i ∈ s) :
    G.deg (s ∪ t) i = G.deg s i := by
  have he : G.N (s ∪ t) i = G.N s i := by
    ext j
    simp only [mem_N, mem_union]
    exact ⟨fun ⟨hj,ha⟩ => ⟨hj.resolve_right (fun k => h.2 i hi j k ha),ha⟩,
      fun ⟨hj,ha⟩ => ⟨.inl hj, ha⟩⟩
  rw [Graph.deg, he]; rfl

theorem Separate.spin (h : G.Separate s t) {M : V → V → C → C → ℝ}
    (hm : ∀ i j x y, M i j x y = M j i y x) (u : V → C → ℝ) :
    G.spin (s ∪ t) M u = G.spin s M u * G.spin t M u := by
  induction s using Finset.induction_on generalizing u with
  | empty => simp
  | @insert w s hw ih =>
    have ht : w ∉ t := disjoint_left.mp h.1 (mem_insert_self _ _)
    have hs : G.Separate s t := ⟨(disjoint_insert_left.mp h.1).2,
      fun i hi => h.2 i (mem_insert_of_mem hi)⟩
    rw [insert_union, spin_step (mem_insert_self _ _) hm, spin_step (mem_insert_self w s) hm,
      erase_insert hw, erase_insert (by simp [ht,hw]), sum_mul]
    apply sum_congr rfl
    intro x _
    rw [ih hs, mul_assoc]
    congr 2
    exact spin_congr (fun i hi y => by
      simp [updateField, h.2 w (mem_insert_self _ _) i hi])

omit [Fintype V] [Fintype C] [Nonempty C] in
theorem Separate.prod (h : G.Separate s t) (f : ℕ → ℝ) :
    (∏ i ∈ s ∪ t, f (G.deg (s ∪ t) i)) =
    (∏ i ∈ s, f (G.deg s i)) * ∏ i ∈ t, f (G.deg t i) := by
  rw [prod_union h.1]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [h.deg hi]
  · exact prod_congr rfl fun i hi => by rw [union_comm,h.rev.deg hi]

theorem Separate.count (h : G.Separate s t)
    (hd : ∀ i ∈ s ∪ t, EvenTo 10 (G.deg (s ∪ t) i)) :
    G.count (s ∪ t) = G.count s * G.count t := by
  have hs (i) (hi : i ∈ s) := h.deg hi ▸ hd i (mem_union_left t hi)
  have ht (i) (hi : i ∈ t) : EvenTo 10 (G.deg t i) := by
    rw [← h.rev.deg hi, union_comm]
    exact hd i (mem_union_right s hi)
  have he := Hex.formula hd
  rw [Grid.S, h.spin (fun _ _ i j => by rw [Hex.sym i j])] at he
  let f (r : ℕ) := (6:ℝ) * 36^(r/2)
  have hx : Hex.hex.S G s * Hex.hex.S G t = G.count (s ∪ t) *
      ((∏ i ∈ s, f (G.deg s i)) * ∏ i ∈ t, f (G.deg t i)) := by
    rw [← h.prod f, show G.count (s ∪ t) * (∏ i ∈ s ∪ t, f (G.deg (s ∪ t) i)) =
        _ from he.symm]
    congr 1
    · apply spin_congr
      intro i hi _
      rw [h.deg hi]
    · apply spin_congr
      intro i hi _
      rw [union_comm,h.rev.deg hi]
  rw [Hex.formula hs, Hex.formula ht, mul_mul_mul_comm] at hx
  have hp (s : Finset V) : 0 < ∏ i ∈ s, f (G.deg s i) :=
    prod_pos fun i _ => by unfold f; positivity
  exact_mod_cast (mul_right_cancel₀ (mul_pos (hp s) (hp t)).ne' hx.symm)

def rhs (G : Graph V) (s : Finset V) := ∏ v ∈ s, c (G.deg s v)

def Sharp (G : Graph V) (s : Finset V) :=
  (G.count s : ℝ) ≤ G.rhs s ∧ ((G.count s:ℝ) = G.rhs s ↔ G.Clusters s)

def block (G : Graph V) (s : Finset V) (w : V) := insert w (G.N s w)

omit [Fintype V] [Fintype C] [Nonempty C] in
theorem cluster_block (h : G.Clusters s) {w} (hw : w ∈ s) :
    Hex.Complete G (G.block s w) := by
  intro i hi j hj hn
  rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
  · exact (hn rfl).elim
  · exact (G.mem_N.mp hj).2
  · exact G.sym (G.mem_N.mp hi).2
  exact h i (G.mem_N.mp hi).1 w hw j (G.mem_N.mp hj).1 (G.sym (G.mem_N.mp hi).2)
    (G.mem_N.mp hj).2 hn

omit [Fintype V] [Fintype C] [Nonempty C] in
theorem Separate.cluster (h : G.Separate s t) (hc : Hex.Complete G s) :
    G.Clusters (s ∪ t) ↔ G.Clusters t := by
  constructor
  · exact fun H x hx y hy z hz => H x (mem_union_right _ hx) y (mem_union_right _ hy)
      z (mem_union_right _ hz)
  intro H x hx y hy z hz hxy hyz hn
  rcases mem_union.mp hy with hy|hy
  · exact hc x ((mem_union.mp hx).resolve_right (fun h' => h.2 y hy x h' (G.sym hxy)))
      z ((mem_union.mp hz).resolve_right (fun h' => h.2 y hy z h' hyz)) hn
  · exact H x ((mem_union.mp hx).resolve_left (fun h' => h.2 x h' y hy hxy)) y hy
      z ((mem_union.mp hz).resolve_left (fun h' => h.2 z h' y hy (G.sym hyz))) hxy hyz hn

omit [Fintype V] [Fintype C] [Nonempty C] in
theorem block_sep {w} (hw : w ∈ s) (hm : ∀ i ∈ s, G.deg s i ≤ G.deg s w)
    (hc : Hex.Complete G (G.block s w)) :
    G.block s w ⊆ s ∧ G.Separate (G.block s w) (s \ G.block s w) := by
  let b := G.block s w
  have hb : b ⊆ s := insert_subset hw (filter_subset _ _)
  have hc' : b.card = G.deg s w + 1 := card_insert_of_notMem (by simp [G.irr])
  refine ⟨hb, disjoint_left.mpr (fun i hi hj => (mem_sdiff.mp hj).2 hi), ?_⟩
  intro i hi j hj ha
  have he : G.N b i = G.N s i :=
    eq_of_subset_of_card_le (filter_subset_filter _ hb)
      (by change G.deg s i ≤ G.deg b i; rw [Hex.degree hc hi, hc']; simpa using hm i (hb hi))
  have hj' := (mem_sdiff.mp hj)
  have h : j ∈ G.N b i := he.symm ▸ G.mem_N.mpr ⟨hj'.1,ha⟩
  exact hj'.2 (G.mem_N.mp h).1

theorem sharp_restricted {d : ℕ} (hd : d ≤ 10)
    (hs : ∀ i ∈ s, EvenTo d (G.deg s i))
    (P : Finset V → Prop) (ps : P s)
    (keep : ∀ b t, G.Separate b t → P (b ∪ t) → P t)
    (strict : ∀ t : Finset V, P t → (∀ i ∈ t, EvenTo d (G.deg t i)) → t.Nonempty →
      (∀ w ∈ t, (∀ i ∈ t, G.deg t i ≤ G.deg t w) → ¬ Hex.Complete G (G.block t w)) →
      (G.count t:ℝ) < G.rhs t) : G.Sharp s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      have he := Hex.formula (G := G) (s := ∅) (by simp)
      simp [Grid.S] at he
      simp [Sharp, rhs, Clusters, ← he]
    by_cases H : ∃ w ∈ s, (∀ i ∈ s, G.deg s i ≤ G.deg s w) ∧ Hex.Complete G (G.block s w)
    · obtain ⟨w,hw,hm,hc⟩ := H
      let b := G.block s w
      let t := s \ b
      have hb : b.card = G.deg s w + 1 := card_insert_of_notMem (by simp [G.irr])
      obtain ⟨hb',hp⟩ := block_sep hw hm hc
      have he : b ∪ t = s := union_sdiff_of_subset hb'
      have ht : t ⊂ s := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hw)).2 (mem_insert_self _ _)⟩
      have hi := ih t ht (fun i hi => by
        rw [← hp.rev.deg hi, union_comm, he]; exact hs i (ht.1 hi)) (keep b t hp (by rw [he]; exact ps))
      have h10 (i) (hi : i ∈ b ∪ t) : EvenTo 10 (G.deg (b ∪ t) i) := by
        rw [he] at *; exact ⟨(hs i hi).1, (hs i hi).2.trans hd⟩
      have hr : EvenTo 10 (G.deg s w) := ⟨(hs w hw).1,(hs w hw).2.trans hd⟩
      have hq : (∏ i ∈ b, c (G.deg b i)) = (tour (G.deg s w):ℝ) := by
        rw [prod_congr rfl (fun i hi => congrArg c (Hex.degree hc hi)), prod_const, hb,
          Nat.add_sub_cancel, c_pow]
      have hpos : 0 < (tour (G.deg s w):ℝ) := by rw [← c_pow]; exact pow_pos (c_pos hr) _
      unfold Sharp rhs
      rw [← he, hp.count h10, Nat.cast_mul, hp.prod, hq, Hex.tournament hc hb hr,
        hp.cluster hc, mul_right_inj' hpos.ne']
      exact ⟨mul_le_mul_of_nonneg_left hi.1 hpos.le, hi.2⟩
    · push Not at H
      have he := strict s ps hs h H
      obtain ⟨w,hw,hm⟩ := s.exists_max_image (G.deg s) h
      exact ⟨he.le, iff_of_false he.ne (fun k => H w hw hm (cluster_block k hw))⟩

theorem sharp_induction {d : ℕ} (hd : d ≤ 10)
    (hs : ∀ i ∈ s, EvenTo d (G.deg s i))
    (strict : ∀ t : Finset V, (∀ i ∈ t, EvenTo d (G.deg t i)) → t.Nonempty →
      (∀ w ∈ t, (∀ i ∈ t, G.deg t i ≤ G.deg t w) → ¬ Hex.Complete G (G.block t w)) →
      (G.count t:ℝ) < G.rhs t) : G.Sharp s := by
  exact sharp_restricted hd hs (fun _ => True) trivial (by simp) (fun t _ => strict t)

end Graph
end
end SchrijverEulerianOrientations
