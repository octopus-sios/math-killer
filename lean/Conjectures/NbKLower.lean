import Conjectures.NbKVariance

/-! Finite quantitative lower bound from a pair of well-separated dense sets. -/

noncomputable section
namespace NbK
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Net
set_option linter.unusedSectionVars false
variable (G : Net V)

/-- Weighted harmonic combination with slack for missing incidences. -/
private theorem combine {A B L M a b u v : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h1 : a^2 - u ≤ A) (h2 : b^2 - v ≤ B)
    (hl : 0 ≤ L) (hm : 0 ≤ M) (he : A * B * L ≤ (A + B) * M) :
    ((a+b)^2 / 8 - (a-b)^2 / 2 - u - v) * L ≤ M := by
  let X := (a+b)^2 / 8 - (a-b)^2 / 2 - u - v
  have poly (x y : ℝ) :
      ((a+b)^2 / 8 - (a-b)^2 / 2) * (x+y)^2 ≤ a^2 * x^2 + b^2 * y^2 := by
    linarith only [sq_nonneg ((a+b)*(x-y) + 2*(a-b)*(x+y)),
      sq_nonneg ((a-b)*(x-y)), sq_nonneg ((a-b)*(x+y))]
  by_cases hp : 0 < A+B
  · have hq : X * (A+B) ≤ A * B := by
      apply le_of_mul_le_mul_right _ hp
      have l1 : B^2 ≤ (A+B)^2 := by nlinarith
      have l2 : A^2 ≤ (A+B)^2 := by nlinarith
      unfold X
      linarith only [poly B A, mul_le_mul_of_nonneg_right h1 (sq_nonneg B),
        mul_le_mul_of_nonneg_right h2 (sq_nonneg A),
        mul_le_mul_of_nonneg_left l1 hu, mul_le_mul_of_nonneg_left l2 hv]
    apply le_of_mul_le_mul_left _ hp
    unfold X at hq
    linarith only [he, mul_le_mul_of_nonneg_right hq hl]
  · have hn : X ≤ 0 := by unfold X; linarith [poly 1 0]
    exact (mul_nonpos_of_nonpos_of_nonneg hn hl).trans hm

private theorem cubic_loss {n a b k u v : ℝ}
    (hn : 0 ≤ n) (ht : 0 ≤ a+b) (hk : 0 ≤ k) (hw : a+b+4*k ≤ n)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    n^3 / 297 - n * ((a-n/3)^2 + (b-n/3)^2 + u + v) - n^2 * (n-a-b-4*k) ≤
      ((a+b)^2 / 8 - (a-b)^2 / 2 - u - v) * (8*k/11) := by
  let T := a+b
  let w := n-a-b-4*k
  let E := (a-n/3)^2 + (b-n/3)^2
  have hT : T ≤ n := by unfold T; linarith
  have hw' : 0 ≤ w := by unfold w; linarith
  have hE : 0 ≤ E := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h3 : 0 ≤ T+n/3 := by unfold T; linarith
  have hs : (T-2*n/3)^2 ≤ 2*E := by unfold T E; linarith only [sq_nonneg (a-b)]
  have hd : (a-b)^2 ≤ 2*E := by unfold E; linarith only [sq_nonneg (a+b-2*n/3)]
  have p1 : (T-2*n/3)^2 * (T+n/3) ≤ (2*E)*(2*n) :=
    mul_le_mul hs (by linarith) h3 (by linarith)
  have p2 : w*T^2 ≤ w*n^2 := mul_le_mul_of_nonneg_left (by nlinarith [show 0 ≤ T from ht]) hw'
  have p3 : 4*k*((a-b)^2+2*(u+v)) ≤ n*(2*E+2*(u+v)) :=
    mul_le_mul (by linarith) (by linarith) (by nlinarith [sq_nonneg (a-b)]) hn
  have e1 := mul_nonneg hn hE
  have e2 := mul_nonneg hw' (sq_nonneg n)
  have e3 := mul_nonneg hn (add_nonneg hu hv)
  simp only [E, T, w] at p1 p2 p3 e1 e2 e3
  linarith only [p1, p2, p3, e1, e2, e3]

/-- Number of incidences within a set, loops excluded by simplicity. -/
def internalVol (A : Finset V) := ∑ x ∈ A, ((A ∩ G.N x).card : ℝ)

/-- Missing internal ordered pairs (including the diagonal), plus a
penalty of the size for every vertex not directly adjacent to s. -/
def loss (A : Finset V) (s : V) :=
  (A.card : ℝ)^2 - G.internalVol A +
    A.card * ((A.card : ℝ) - (A ∩ G.N s).card)

variable {G}
theorem loss_nn (G : Net V) (A : Finset V) (s : V) : 0 ≤ G.loss A s := by
  have ha (x : V) : ((A ∩ G.N x).card : ℝ) ≤ A.card := by
    exact_mod_cast card_le_card (inter_subset_left : A ∩ G.N x ⊆ A)
  have hi : G.internalVol A ≤ (A.card : ℝ)^2 := by
    calc
      _ ≤ ∑ _ ∈ A, (A.card : ℝ) := sum_le_sum fun x _ => ha x
      _ = _ := by simp [sq]
  exact add_nonneg (sub_nonneg.mpr hi) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (ha s)))

theorem trimmed (G : Net V) (A : Finset V) (s : V) :
    (A.card : ℝ)^2 - G.loss A s ≤ G.vol (A ∩ G.N s) := by
  let S := A ∩ G.N s
  let f (x : V) := ((A ∩ G.N x).card : ℝ)
  have hs : S ⊆ A := inter_subset_left
  have ht : ∑ x ∈ S, f x ≤ G.vol S :=
    sum_le_sum fun x _ => by
      unfold f d
      exact_mod_cast card_le_card (inter_subset_right : A ∩ G.N x ⊆ G.N x)
  have ho : (∑ x ∈ A \ S, f x) ≤ (A.card : ℝ) * ((A.card : ℝ) - S.card) := by
    calc
      _ ≤ ∑ _ ∈ A \ S, (A.card : ℝ) := sum_le_sum fun x _ => by
        unfold f
        exact_mod_cast card_le_card (inter_subset_left : A ∩ G.N x ⊆ A)
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hs,
        Nat.cast_sub (card_le_card hs), mul_comm]
  have hi : (∑ x ∈ A \ S, f x) + (∑ x ∈ S, f x) = G.internalVol A := sum_sdiff hs
  unfold loss
  change (A.card : ℝ)^2 - ((A.card : ℝ)^2 - G.internalVol A +
    (A.card : ℝ) * ((A.card : ℝ) - S.card)) ≤ G.vol S
  linarith only [ht, ho, hi]

theorem separated_lower (h : G.Admissible) (A B : Finset V) (s t : V) (hd : Disjoint A B)
    {k : ℝ} (hk : 0 ≤ k)
    (hw : (A.card : ℝ) + B.card + 4*k ≤ Fintype.card V)
    (hl : ∀ x ∈ A ∩ G.N s, ∀ y ∈ B ∩ G.N t, 8*k ≤ 11 * G.R x y) :
    let n := (Fintype.card V : ℝ)
    n^3 / 297 - n * (((A.card : ℝ)-n/3)^2 + ((B.card : ℝ)-n/3)^2 +
      G.loss A s + G.loss B t) - n^2 * (n-A.card-B.card-4*k) ≤ G.mainTerm := by
  have dis : Disjoint (A ∩ G.N s) (B ∩ G.N t) :=
    hd.mono (inter_subset_left) (inter_subset_left)
  have he := separated h dis (L := 8*k/11) fun x hx y hy => by linarith only [hl x hx y hy]
  have le := combine (vol_nn h _) (vol_nn h _) (G.loss_nn A s) (G.loss_nn B t)
    (G.trimmed A s) (G.trimmed B t) (by linarith : 0 ≤ 8*k/11) (main_nn h) he
  exact (cubic_loss (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    hk hw (G.loss_nn A s) (G.loss_nn B t)).trans le

end Net
end NbK

