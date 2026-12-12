import Conjectures.ManickamMiklosSinghi.ProfileMix

/-! Cover inequalities, with an optional gain for a repeated stratum. -/
namespace ManickamMiklosSinghi.Profile
open Finset SevenK
noncomputable section

def fits (k : ℕ) : ℕ → ℕ → List ℕ → Prop
  | r, s, [] => r = 0 ∧ 0 < s
  | r, s, j::l => j ≤ k ∧ j ≤ r ∧ k-j ≤ s ∧ fits k (r-j) (s-(k-j)) l

def bill (p : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | j::l => p j + bill p l

variable {α : Type} [DecidableEq α]

def wt (x : α → ℝ) (u : Pair α) := (∑ i ∈ u.1, x i) + ∑ i ∈ u.2, x i
def hit (x : α → ℝ) (u : Pair α) : ℝ := if 0 ≤ wt x u then 1 else 0
def prob (x : α → ℝ) (A B : Finset α) (k j : ℕ) :=
  av (pick A B j (k-j)) (hit x)

def rem (A B : Finset α) (u : Pair α) : Pair α := (A \ u.1, B \ u.2)

theorem wt_split (x : α → ℝ) (A B : Finset α) {a b} {u : Pair α} (hu : u ∈ pick A B a b) :
    wt x (rem A B u) + wt x u = wt x (A,B) := by
  obtain ⟨hl,hr⟩ := mem_product.mp hu
  simp only [wt,rem]
  linarith only [sum_sdiff (mem_powersetCard.mp hl).1 (f:=x),
    sum_sdiff (mem_powersetCard.mp hr).1 (f:=x)]

theorem bill_avg (x : α → ℝ) (A B : Finset α) (k a b : ℕ) (ha : a ≤ A.card)
    (hb : b ≤ B.card) (l : List ℕ) {r s : ℕ} (h : fits k r s l)
    (hr : r ≤ A.card-a) (hs : s ≤ B.card-b) :
    av (pick A B a b) (fun u => bill (prob x (A \ u.1) (B \ u.2) k) l) =
    bill (prob x A B k) l := by
  have mono : ∀ (v : List ℕ) {r s : ℕ}, fits k r s v →
      ∀ i ∈ v, i ≤ r ∧ k-i ≤ s := by
    intro v
    induction v with
    | nil => simp
    | cons w v ih =>
      intro r s hf i hi
      rw [fits] at hf
      rcases List.mem_cons.mp hi with rfl|hi
      · omega
      · have := ih hf.2.2.2 i hi
        omega
  have hv : ∀ i ∈ l, a+i ≤ A.card ∧ b+(k-i) ≤ B.card :=
    fun i hi => by have := mono _ h i hi; omega
  clear h
  induction l with
  | nil => simp only [bill,av_const (pick_ne ha hb)]
  | cons w v hind =>
    obtain ⟨hw,hw'⟩ := hv w (by simp)
    simp only [bill,av_add]
    exact congrArg₂ (· + ·) (pick_disjoint A B a b w (k-w) hw hw' (hit x))
      (hind (fun i hi => hv i (by simp [hi])))

/-- All positives are covered exactly once; unused negatives only help. -/
theorem cover_aux (x : α → ℝ) (A B : Finset α) (k : ℕ) (l : List ℕ)
    (hB : ∀ i ∈ B, x i < 0) (h : fits k A.card B.card l) :
    hit x (A,B) ≤ bill (prob x A B k) l := by
  induction l generalizing A B with
  | nil =>
    rw [fits] at h
    rw [card_eq_zero.mp h.1]
    simp [hit,wt,bill,(sum_neg hB (card_pos.mp h.2)).not_ge]
  | cons j l ih =>
    rw [fits] at h
    obtain ⟨_,ha,hb,h⟩ := h
    rw [bill,← bill_avg x A B k j (k-j) ha hb l h le_rfl le_rfl,prob,← av_add]
    apply (av_const (pick_ne ha hb) _).symm.le.trans
    apply av_mono
    intro u hu
    obtain ⟨h1,h2⟩ := mem_product.mp hu
    have h' := ih (A \ u.1) (B \ u.2) (fun i hi => hB i (mem_sdiff.mp hi).1)
      (by rw [rem_card h1,rem_card h2]; exact h)
    change hit x (rem A B u) ≤ _ at h'
    have hw := wt_split x A B hu
    unfold hit at *
    split_ifs at * <;> linarith

theorem double_cover (x : α → ℝ) (A B : Finset α) (k a b : ℕ)
    (l : List ℕ) (hB : ∀ i ∈ B, x i < 0) (ht : 0 ≤ wt x (A,B))
    (ha : a+a ≤ A.card) (hb : b+b ≤ B.card) (h : fits k (A.card-a-a) (B.card-b-b) l) :
    av (pick A B a b) (fun u => (1-hit x u) *
      av (pick (A \ u.1) (B \ u.2) a b) (fun v => 1-hit x v)) ≤
      bill (prob x A B k) l := by
  rw [← bill_avg x A B k a b (by omega) (by omega) l h (by omega) (by omega)]
  apply av_mono
  intro u hu
  obtain ⟨hl,hr⟩ := mem_product.mp hu
  have h1 := rem_card hl
  have h2 := rem_card hr
  have h' : fits k ((A \ u.1).card-a) ((B \ u.2).card-b) l := by rw [h1,h2]; exact h
  rw [← av_scale,← bill_avg x _ _ k a b (by omega) (by omega) l h' le_rfl le_rfl]
  apply av_mono
  intro v hv
  obtain ⟨hl',hr'⟩ := mem_product.mp hv
  have hc := cover_aux x ((A \ u.1) \ v.1) ((B \ u.2) \ v.2) k l
    (fun i hi => hB i (mem_sdiff.mp (mem_sdiff.mp hi).1).1)
    (by rw [rem_card hl',rem_card hr']; exact h')
  apply le_trans _ hc
  have hu' := wt_split x A B hu
  have hv' := wt_split x _ _ hv
  dsimp only [rem] at hu' hv'
  unfold hit
  split_ifs <;> linarith

theorem tangent (p w ρ : ℝ) (hr : 0 ≤ ρ) (hw : (1+ρ)*w = ρ) :
    1+ρ*(p-w) ≤ 2*p + ((1-p)^2 - ρ*((1-p)*(1-(1-p)))) := by
  have h := mul_nonneg (show 0 ≤ 1+ρ by linarith) (sq_nonneg (p-w))
  nlinarith only [h,congrArg (fun z => z*(w-2*p)) hw]

/-- Hypotheses available to the small LPs. Only a *single* disjoint pair
is used, in the same stratum, and we take the tangent at p_j=j/r. -/
structure Rules (k r s : ℕ) (p : ℕ → ℝ) : Prop where
  nn : ∀ j, 0 ≤ p j
  cover : ∀ l, fits k r s l → 1 ≤ bill p l
  bonus : ∀ j l, fits k r s (j::j::l) → 0 < j → j < k → (k-j)*r ≤ j*s →
    1 + (j:ℝ)/((r:ℝ)-j)*(p j - (j:ℝ)/r) ≤ 2*p j + bill p l

theorem rules (x : α → ℝ) (A B : Finset α) (k : ℕ)
    (hB : ∀ i ∈ B, x i < 0) (ht : 0 ≤ wt x (A,B)) :
    Rules k A.card B.card (prob x A B k) := by
  constructor
  · intro j
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro u _
    unfold hit
    split <;> norm_num
  · intro l h
    simpa only [hit,ite_eq_left ht] using cover_aux x A B k l hB h
  intro j l h hj hj' hdom
  rw [fits,fits] at h
  let b := k-j
  have hb : 0 < b := by unfold b; omega
  have hA : j+j ≤ A.card := by omega
  have hB' : b+b ≤ B.card := by unfold b; omega
  let ρ := (j:ℝ)/((A.card:ℝ)-j)
  have hAj : 0 < (A.card:ℝ)-j := sub_pos.mpr (by exact_mod_cast (show j < A.card by omega))
  have hBb : 0 < (B.card:ℝ)-b := sub_pos.mpr (by exact_mod_cast (show b < B.card by omega))
  have hρ : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) hAj.le
  have hd : (b:ℝ)/((B.card:ℝ)-b) ≤ ρ := by
    apply (div_le_div_iff₀ hBb hAj).2
    have hc : (b:ℝ)*A.card ≤ (j:ℝ)*B.card := by exact_mod_cast hdom
    nlinarith only [hc]
  let f := fun u => 1-hit x u
  have hf : BitOn (pick A B j b) f := by
    intro u _
    unfold f hit
    split <;> simp
  have hm := pick_joint A B j b hj hb hA hB' ρ le_rfl hd f hf
  have hc := double_cover x A B k j b l hB ht hA hB' h.2.2.2.2.2.2
  have hmean : av (pick A B j b) f = 1-prob x A B k j := by
    unfold f
    rw [av_sub,av_const (pick_ne (by omega) (by omega))]
    rfl
  have hw : (1+ρ)*((j:ℝ)/A.card) = ρ := by
    have hpos : (0:ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
    dsimp only [ρ]
    field_simp
    ring
  dsimp only at hm
  rw [hmean] at hm
  exact (tangent _ _ ρ hρ hw).trans (add_le_add le_rfl (hm.trans hc))

end
end ManickamMiklosSinghi.Profile
