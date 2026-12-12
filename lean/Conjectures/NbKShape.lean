import Conjectures.NbKMaxima

/-! Scale-explicit version of the structural criterion. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false


namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}

/-- One dense part. Missing incidences count the diagonal, so the
second inequality charges the size plus twice the missing edges.
The third counts s itself among its missing neighbors. -/
structure DensePart (G : Net V) (A : Finset V) (s : V) (h : ℝ) : Prop where
  size : ((A.card:ℝ) - order V/3)^2 ≤ order V*h
  missing : (A.card:ℝ)^2 - G.internalVol A ≤ order V*h
  port : (A.card:ℝ) - (A ∩ G.N s).card ≤ h

/-- Two disjoint dense parts with actual separating K4 blocks
away from the two parts, except for at most h uncovered vertices. -/
def Shape (G : Net V) (h : ℝ) :=
  ∃ (k : ℕ) (P : Fin k → Tile V) (A B : Finset V) (s t : V),
    G.Layout A B s t univ P ∧ G.DensePart A s h ∧ G.DensePart B t h ∧
    order V - A.card - B.card - 4*(k:ℝ) ≤ h

theorem DensePart.loss_le {A : Finset V} {s : V} {h : ℝ}
    (p : G.DensePart A s h) (hh : 0 ≤ h) :
    G.loss A s ≤ 2*order V*h := by
  have hn : (A.card:ℝ) ≤ order V := by unfold order; exact_mod_cast card_le_univ A
  unfold loss
  linarith only [p.missing, mul_le_mul_of_nonneg_left p.port (Nat.cast_nonneg A.card),
    mul_le_mul_of_nonneg_right hn hh]

theorem Shape.lower {h : ℝ} (p : G.Shape h) (hh : 1 ≤ h) (hg : G.Admissible)
    (c : Clock) : order V^3/297 - c.read G ≤ 34*order V^2*h := by
  obtain ⟨k,P,A,B,s,t,q,hA,hB,hw⟩ := p
  have he := sufficient hg q _ (c.cases_read G)
  simp only [card_univ,Fintype.card_fin] at he
  have hn := (order_pos hg).le
  have h0 : 0 ≤ h := by linarith
  have hx : ((A.card:ℝ) - order V/3)^2 + ((B.card:ℝ) - order V/3)^2 +
      G.loss A s + G.loss B t ≤ 6*order V*h := by
    linarith only [hA.size,hB.size,hA.loss_le h0,hB.loss_le h0]
  have hu := mul_le_mul_of_nonneg_left hx hn
  have hv := mul_le_mul_of_nonneg_left hw (sq_nonneg (order V))
  have hz := mul_le_mul_of_nonneg_left hh (sq_nonneg (order V))
  simp only [order] at hu hv hz ⊢
  linarith only [he,hu,hv,hz]

private theorem trivialPart (G : Net V) (x : V) {h : ℝ} (hn : 1 ≤ order V)
    (hh : order V ≤ h) : G.DensePart {x} x h := by
  have h1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ order V by linarith)
  constructor
  · rw [card_singleton,Nat.cast_one]
    nlinarith
  · have hn' : 0 ≤ G.internalVol {x} := sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [card_singleton,Nat.cast_one]
    nlinarith
  · rw [card_singleton,Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) (({x} ∩ G.N x).card)]

theorem large_shape (hg : G.Admissible) {h : ℝ} (hh : order V ≤ h) : G.Shape h := by
  obtain ⟨x,_⟩ := hg.high
  obtain ⟨y,hy⟩ := some_arc hg x
  have he : x ≠ y := by rintro rfl; exact G.simple _ hy
  have hn : 1 ≤ order V := by
    unfold order
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos_iff.mpr ⟨x⟩)
  refine ⟨0,Fin.elim0,{x},{y},x,y,⟨by simp [he],by simp,by simp,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩,
    trivialPart G x hn hh,trivialPart G y hn hh,?_⟩
  · intro i; exact Fin.elim0 i
  · norm_num; linarith

def eps : ℝ := Block.toll/26400

private theorem scale {n E h : ℝ} (_h1 : 0 < n)
    (he : E ≤ 10^26*n^2*h) (hh : 1 ≤ h) :
    1000000*E ≤ eps*n^2*(10^45*h) := by
  have hm := mul_nonneg (sq_nonneg n) (show 0 ≤ h by linarith)
  unfold eps Block.toll
  linarith only [he,hm]

private theorem toPart {A : Finset V} {s : V} {E h : ℝ}
    (hn : 0 < order V)
    (small : 1000000*E ≤ eps * order V^3)
    (scaleE : 1000000*E ≤ eps * order V^2*h)
    (sz : eps * order V * ((A.card:ℝ) - order V/3)^2 ≤ 3600*E)
    (lo : order V * G.loss A s ≤ 3520*E) (hh : 0 ≤ h) :
    G.DensePart A s h := by
  let n := order V
  have ep : 0 < eps := by norm_num [eps,Block.toll]
  have eu : eps ≤ 1 := by norm_num [eps,Block.toll]
  have en : 0 ≤ E := by
    linarith only [sz,mul_nonneg (mul_pos ep hn).le (sq_nonneg ((A.card:ℝ) - order V/3))]
  have ha : n/4 ≤ (A.card:ℝ) := by
    by_contra! hlt
    have hu : (n/12)^2 ≤ ((A.card:ℝ)-n/3)^2 := by
      rw [← neg_sq ((A.card:ℝ)-n/3)]
      exact pow_le_pow_left₀ (by unfold n; linarith) (by linarith) _
    unfold n at hu
    linarith only [small,sz,mul_le_mul_of_nonneg_left hu (mul_pos ep hn).le,
      mul_pos ep (pow_pos hn 3)]
  have he : 1000000*E ≤ n^2*h := by
    unfold n
    linarith only [scaleE,mul_le_mul_of_nonneg_right eu (mul_nonneg (sq_nonneg (order V)) hh)]
  have hL : G.loss A s ≤ n*h/4 := by
    apply le_of_mul_le_mul_left _ hn
    unfold n at he ⊢
    linarith only [he,en,lo]
  have hm : 0 ≤ (A.card:ℝ) - (A ∩ G.N s).card :=
    sub_nonneg.mpr (by exact_mod_cast card_le_card (inter_subset_left : A ∩ G.N s ⊆ A))
  have hi : G.internalVol A ≤ (A.card:ℝ)^2 := by
    calc
      _ ≤ ∑ _ ∈ A, (A.card:ℝ) := sum_le_sum fun x _ => by
        exact_mod_cast card_le_card (inter_subset_left : A ∩ G.N x ⊆ A)
      _ = _ := by simp [sq]
  unfold loss at hL
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos ep hn)
    linarith only [scaleE,en,sz]
  · change _ ≤ n*h
    linarith only [hL,mul_nonneg (Nat.cast_nonneg A.card) hm,mul_nonneg hn.le hh,
      show 0 ≤ n*h from mul_nonneg hn.le hh]
  · apply le_of_mul_le_mul_left _ (show 0 < (A.card:ℝ) from (by
      have hn' : 0 < n := hn
      linarith))
    linarith only [hi,hL,mul_le_mul_of_nonneg_right ha hh]

theorem shape_of_deficit (hg : G.Admissible) (hn : 12 ≤ Fintype.card V)
    (c : Clock) {h : ℝ} (hh : 1 ≤ h)
    (close : c.maximum (Fintype.card V) - c.read G ≤ order V^2*h) :
    G.Shape (10^45*h) := by
  let n := order V
  let E := slack V (allowance (24*Block.toll) eps) (c.read G)
  have hp := order_pos hg
  have ep : 0 < eps := by norm_num [eps,Block.toll]
  have h0 : 0 ≤ h := by linarith
  have hhu : 0 ≤ 10^45*h := by exact mul_nonneg (by norm_num) h0
  have hE : E ≤ 10^26*n^2*h := by
    have low : n^3/297 - 32*n^2 ≤ c.maximum (Fintype.card V) := (c.bounds _ hn).1
    change n^3/297 + Clock.error*n^2 - c.read G ≤ _
    change _ ≤ n^2*h at close
    have hc : Clock.error + 32 ≤ (10:ℝ)^26 - 1 := by
      norm_num [Clock.error,allowance,width,Collapse.strip,Block.toll]
    linarith only [low,close,mul_le_mul_of_nonneg_right hc (sq_nonneg n),
      mul_le_mul_of_nonneg_left hh (sq_nonneg n)]
  have he := scale hp hE hh
  by_cases small : 1000000*E ≤ eps*n^3
  · obtain ⟨k,P,A,B,s,t,q,hA,hB,la,lb,cost⟩ :=
      necessity_of_routing hg (by norm_num [Block.toll] : 0 < Block.toll)
        (by norm_num [Block.toll]) (by norm_num [Block.toll] : 0 ≤ 24*Block.toll)
        Block.routing _ (c.cases_read G) small
    refine ⟨k,P,A,B,s,t,q,toPart hp small he hA la hhu,toPart hp small he hB lb hhu,?_⟩
    change Block.toll * (n-A.card-B.card-4*(k:ℝ)) * n^2 ≤ 2200*E at cost
    change n-A.card-B.card-4*(k:ℝ) ≤ _
    have ht : 0 < Block.toll := by norm_num [Block.toll]
    apply le_of_mul_le_mul_left _ (mul_pos ht (sq_pos_of_pos (show 0 < n from hp)))
    change 1000000*E ≤ eps*n^2*(10^45*h) at he
    unfold eps at he
    linarith only [he,cost,mul_nonneg (mul_nonneg ht.le (sq_nonneg n)) hhu]
  · apply large_shape hg
    apply le_of_mul_le_mul_left _ (mul_pos ep (sq_pos_of_pos hp))
    unfold n at small
    linarith only [he,not_le.mp small]

theorem Shape.deficit (hg : G.Admissible) (hn : 12 ≤ Fintype.card V)
    (c : Clock) {h : ℝ} (hh : 1 ≤ h) (p : G.Shape h) :
    c.maximum (Fintype.card V) - c.read G ≤ order V^2*(10^45*h) := by
  have up : c.maximum (Fintype.card V) ≤ order V^3/297 + Clock.error*order V^2 :=
    (c.bounds _ hn).2
  have he := Clock.error_range.2
  linarith only [p.lower hh hg c,up,mul_le_mul_of_nonneg_right he (sq_nonneg (order V)),
    mul_le_mul_of_nonneg_left hh (sq_nonneg (order V)),sq_nonneg (order V)]

end Net
end NbK
