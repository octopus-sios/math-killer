import Conjectures.Alspach.Pairs

/-! Regularity after exposing the reserve; no asymptotic or external
matching lemma enters this sampling result. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach

def degreeTarget (d N : ℕ) : ℝ := (2*d : ℝ)^2/N

structure Balanced {I V : Type*} [Fintype I] [Fintype V] (e : I → V → V → Prop)
    (W : Finset V) (δ : ℝ) : Prop where
  size : #W = 2*Fintype.card I
  row : ∀ i, |(#(kept W (pairs e i) id) : ℝ) -
    degreeTarget (Fintype.card I) (Fintype.card V)| ≤ δ
  point : ∀ v, |(#(neigh e v ∩ W) : ℝ) -
    degreeTarget (Fintype.card I) (Fintype.card V)| ≤ δ
  reserve : ∀ i, ((Fintype.card V : ℝ)-2*Fintype.card I)^2 / Fintype.card V - δ ≤
    (#(kept (univ \ W) (pairs e i) id) : ℝ)

variable {I V : Type*} [Fintype I] [Fintype V] {e : I → V → V → Prop}
    {W U : Finset V} {p : V → I} {t a b f : ℕ}


set_option maxHeartbeats 600000 in
theorem balance (h : Factors e)
    {d N : ℕ} (di : Fintype.card I = d) (nv : Fintype.card V = N)
    (dn : 2*d ≤ N) (pos : 0 < N)
    {r b η : ℝ} (hr : 0 < r) (he : 4096*r ≤ η) (he' : η ≤ 1) (hm : 2/(N:ℝ) ≤ η/4)
    (budget : (N+1:ℝ) * ((d+(N:ℝ))*2*fee r b) < 1) :
    ∃ B, Balanced e B (b+32+N*η) := by
  let s := N-2*d
  have hn : (N : ℝ) ≠ 0 := by positivity
  have cn (v : V) : #(tests e (.inr v)) = 2*d := by
    rw [tests,card_image_of_injOn (by intro x _ y _; simp),h.neigh_card,di]
  have cf (i : I ⊕ V) : #(tests e i) ≤ 2 * #(univ : Finset V) := by
    rw [card_univ,nv]
    cases i with
    | inl i => rw [tests,h.card_pairs,nv]; omega
    | inr v => rw [cn]; omega
  have bs : (s+1:ℝ) * (#(univ : Finset (I ⊕ V))*2*fee r b) < 1 := by
    rw [card_univ,Fintype.card_sum,di,nv,Nat.cast_add]
    refine lt_of_le_of_lt ?_ budget
    have := Real.exp_pos (-(r*b))
    unfold fee
    have : s ≤ N := Nat.sub_le ..
    gcongr
  obtain ⟨B,_,cb,g⟩ := sample (univ : Finset (I ⊕ V)) univ (tests e) (fun _ => id)
    arity (fun i _ => h.tests_ok i) (fun i _ => cf i)
    (show s ≤ #(univ : Finset V) by rw [card_univ,nv]; exact Nat.sub_le ..)
    (by rwa [card_univ,nv]) hr he he' (by rwa [card_univ,nv]) bs
  rw [card_univ,nv] at cb
  have eq : (N:ℝ) - s = 2*d := by
    unfold s
    rw [Nat.cast_sub dn,Nat.cast_mul]
    norm_num
  have bd : b+32+s*η ≤ b+32+N*η := by
    have hp : 0 ≤ η := by linarith
    have : s ≤ N := Nat.sub_le ..
    gcongr
  have row (i : I) : |(#(kept B (pairs e i) id):ℝ) - degreeTarget d N| ≤ b+32+N*η := by
    have q := (g (.inl i) (mem_univ _)).trans bd
    simp only [tests,card_univ,h.card_pairs,nv,curve,arity,eq] at q
    rwa [show (N:ℝ)*(2*d/N)^2 = degreeTarget d N by
      unfold degreeTarget; field_simp] at q
  refine ⟨B,?_⟩
  have cB : #B = 2*d := by unfold s at cb; omega
  constructor
  · rw [cB,di]
  · rw [di,nv]; exact row
  · intro v
    rw [di,nv,← row_test]
    have q := (g (.inr v) (mem_univ _)).trans bd
    rw [curve,cn,arity,card_univ,nv,eq,pow_one,Nat.cast_mul,Nat.cast_ofNat] at q
    rwa [show (2:ℝ)*d*(2*d/N) = degreeTarget d N by unfold degreeTarget; ring] at q
  · intro i
    rw [di,nv]
    have c := h.reserve i B
    rw [cB,nv] at c
    have v := congrArg (Nat.cast : ℕ → ℝ) c
    push_cast at v
    have split : ((N:ℝ)-2*d)^2/N = N - 4*d + degreeTarget d N := by
      unfold degreeTarget
      field_simp
      ring
    rw [split]
    linarith [(abs_le.mp (row i)).1]

end Alspach
