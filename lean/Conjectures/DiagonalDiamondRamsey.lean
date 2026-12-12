import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Lattice.Nat

/-!
# Diagonal induced Ramsey numbers of diamonds

`DiagonalDiamondRamsey.ramsey_eq` sharpens Axenovich–Winter,
*Diagonal poset Ramsey numbers*, Theorem 3, for diamonds with j ≥ 2
middle vertices. See results/diagonal-diamond-ramsey/PROOF.md.

For t = α(j) = 2a ≥ 4, we start from a set at rank a whose colour
differs from the bottom. Going up to rank 2t − a + 1 and back down
to rank a − 1 leaves enough space between the last two sets to
find the required monochromatic antichain.
-/

namespace DiagonalDiamondRamsey
open Finset

abbrev Vertex (n : ℕ) := Finset (Fin n)
abbrev Coloring (n : ℕ) := Vertex n → Bool

variable {j n t : ℕ} {c : Coloring n}

/-- An induced monochromatic diamond: two extrema and exactly j
pairwise incomparable strict intermediate vertices. -/
def HasDiamond (j : ℕ) (c : Coloring n) : Prop :=
  ∃ L H : Vertex n, ∃ S : Finset (Vertex n),
    S.card = j ∧ c L = c H ∧
    (∀ X ∈ S, L ⊂ X ∧ X ⊂ H ∧ c X = c L) ∧
    IsAntichain (· ⊆ ·) (S : Set (Vertex n))

def Forces (j n : ℕ) : Prop := ∀ c : Coloring n, HasDiamond j c

noncomputable def ramsey (j : ℕ) : ℕ := sInf {n | Forces j n}

private theorem reaches (j : ℕ) : ∃ t : ℕ, j ≤ t.choose (t / 2) :=
  ⟨j, by simpa only [Nat.choose_one_right] using Nat.choose_le_middle 1 j⟩

/-- Sperner number, in its equivalent binomial form. -/
def alpha (j : ℕ) : ℕ := Nat.find (reaches j)

theorem alpha_spec (j : ℕ) : j ≤ (alpha j).choose (alpha j / 2) :=
  Nat.find_spec (reaches j)

/-- Equivalence with the minimum-antichain-dimension definition. -/
theorem sperner_number (j : ℕ) :
    IsLeast {n : ℕ | ∃ S : Finset (Vertex n), S.card = j ∧
      IsAntichain (· ⊆ ·) (S : Set (Vertex n))} (alpha j) := by
  constructor
  · have hw : j ≤ (powersetCard (alpha j / 2) (univ : Vertex (alpha j))).card := by
      simpa only [card_powersetCard, card_univ, Fintype.card_fin] using alpha_spec j
    obtain ⟨S, hs, he⟩ := exists_subset_card_eq hw
    refine ⟨S, he, ?_⟩
    intro X hx Y hy hne hxy
    exact hne (eq_of_subset_of_card_le hxy
      ((mem_powersetCard.mp (hs hy)).2.trans (mem_powersetCard.mp (hs hx)).2.symm).le)
  · rintro n ⟨S, he, ha⟩
    apply Nat.find_min' (reaches j)
    simpa only [he, Fintype.card_fin] using ha.sperner

/-! ## Lower bound -/

/-- Restrict to the free coordinates in [L, H] before applying Sperner. -/
private theorem interval_sperner {L H : Vertex n} (lh : L ⊆ H)
    {S : Finset (Vertex n)} (hs : ∀ X ∈ S, L ⊆ X ∧ X ⊆ H)
    (anti : IsAntichain (· ⊆ ·) (S : Set (Vertex n))) :
    S.card ≤ (H.card - L.card).choose ((H.card - L.card) / 2) := by
  let D := H \ L
  let f (X : Vertex n) : Finset D := D.attach.filter (fun x => x.val ∈ X)
  have reflect : ∀ X ∈ S, ∀ Y ∈ S, f X ⊆ f Y → X ⊆ Y := by
    intro X hx Y hy hxy z hz
    by_cases h : z ∈ L
    · exact (hs Y hy).1 h
    let w : D := ⟨z, mem_sdiff.mpr ⟨(hs X hx).2 hz, h⟩⟩
    have hw : w ∈ f X := mem_filter.mpr ⟨mem_attach _ _, hz⟩
    exact (mem_filter.mp (hxy hw)).2
  have inj : Set.InjOn f (S : Set (Vertex n)) := by
    intro X hx Y hy h
    exact Subset.antisymm (reflect X hx Y hy h.subset) (reflect Y hy X hx h.symm.subset)
  have hin : IsAntichain (· ⊆ ·) (↑(S.image f) : Set (Finset D)) := by
    intro u hu v hv hne huv
    obtain ⟨X, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨Y, hy, rfl⟩ := mem_image.mp hv
    exact anti hx hy (fun e => hne (congrArg f e)) (reflect X hx Y hy huv)
  have hD : Fintype.card D = H.card - L.card :=
    (Fintype.card_coe D).trans (card_sdiff_of_subset lh)
  simpa only [hD, card_image_iff.mpr inj] using hin.sperner

/-- The two blocks of consecutive ranks of Axenovich–Winter. -/
theorem lower (hj : 2 ≤ j) (hn : n < 2 * alpha j) : ¬ Forces j n := by
  intro h
  let f : Coloring n := fun X => decide (X.card < alpha j)
  obtain ⟨L, H, S, hcard, he, hS, hanti⟩ := h f
  obtain ⟨X, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have lh : L ⊆ H := (hS X hx).1.1.trans (hS X hx).2.1.1
  have hwidth := interval_sperner lh (S := S)
    (fun Y hy => ⟨(hS Y hy).1.1, (hS Y hy).2.1.1⟩) hanti
  rw [hcard] at hwidth
  have hd : alpha j ≤ H.card - L.card := Nat.find_min' (reaches j) hwidth
  have ht : L.card < alpha j ↔ H.card < alpha j := by
    simpa [f] using congrArg (· = true) he
  have hh : H.card ≤ n := by simpa using H.card_le_univ
  omega

/-! ## Counting a layer of an arbitrary interval -/

private theorem strict_index {m k : ℕ} (h : 2 ≤ m.choose k) : 0 < k ∧ k < m := by
  have hne := mt Nat.choose_eq_one_iff.mpr (show m.choose k ≠ 1 by omega)
  have hle := Nat.choose_ne_zero_iff.mp (show m.choose k ≠ 0 by omega)
  omega

private theorem strict_of_size {X Y : Vertex n} (h : X ⊆ Y) (hs : X.card < Y.card) :
    X ⊂ Y :=
  Finset.ssubset_iff_subset_ne.mpr ⟨h, fun e => hs.ne (congrArg Finset.card e)⟩

private theorem layer {A B : Vertex n} (h : A ⊆ B) {k : ℕ}
    (hk : 2 ≤ (B.card - A.card).choose k) :
    ∃ S : Finset (Vertex n), S.card = (B.card - A.card).choose k ∧
      ∀ X ∈ S, A ⊂ X ∧ X ⊂ B ∧ X.card = A.card + k := by
  let R := powersetCard k (B \ A)
  let f (T : Vertex n) := A ∪ T
  have left (T) (ht : T ∈ R) : f T \ A = T := by
    have ht' := (mem_powersetCard.mp ht).1
    ext x
    simp only [f, mem_sdiff, mem_union]
    exact ⟨fun ⟨h₁, h₂⟩ => h₁.resolve_left h₂, fun hx =>
      ⟨Or.inr hx, (mem_sdiff.mp (ht' hx)).2⟩⟩
  have hinj : Set.InjOn f (R : Set (Vertex n)) := by
    intro T ht U hu he
    rw [← left T ht, he, left U hu]
  refine ⟨R.image f, ?_, ?_⟩
  · rw [card_image_iff.mpr hinj, show R = powersetCard k (B \ A) from rfl, card_powersetCard,
      card_sdiff_of_subset h]
  · intro X hx
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨hts, htc⟩ := mem_powersetCard.mp ht
    have hd : Disjoint A T :=
      disjoint_right.mpr fun _ he => (mem_sdiff.mp (hts he)).2
    have hc : (f T).card = A.card + k := by
      rw [show f T = A ∪ T from rfl, card_union_of_disjoint hd, htc]
    have hh := strict_index hk
    exact ⟨strict_of_size subset_union_left (by omega),
      strict_of_size (union_subset h (hts.trans sdiff_subset)) (by omega), hc⟩

/-! ## Propagation of colours -/

private theorem either_color {u v : Bool} (h : u ≠ v) (i : Bool) : u = i ∨ v = i := by
  cases u <;> cases v <;> cases i <;> simp_all

private theorem below {A : Vertex n} (h : c A ≠ c ∅) (i : Bool) :
    ∃ L, L ⊆ A ∧ c L = i := by
  rcases either_color h i with he | he
  · exact ⟨A, Subset.rfl, he⟩
  · exact ⟨∅, empty_subset _, he⟩

private theorem above {B : Vertex n} (h : c B ≠ c univ) (i : Bool) :
    ∃ H, B ⊆ H ∧ c H = i := by
  rcases either_color h i with he | he
  · exact ⟨B, Subset.rfl, he⟩
  · exact ⟨univ, subset_univ _, he⟩

/-- If colour i is available on each side of an interval, fewer than j
sets on any one interior layer can all have colour i. -/
private theorem small (hf : ¬ HasDiamond j c)
    {A B : Vertex n} {i : Bool} (lo : ∃ L, L ⊆ A ∧ c L = i)
    (hi : ∃ H, B ⊆ H ∧ c H = i) {r : ℕ} {S : Finset (Vertex n)}
    (hs : ∀ X ∈ S, A ⊂ X ∧ X ⊂ B ∧ X.card = r) (hc : ∀ X ∈ S, c X = i) :
    S.card < j := by
  by_contra! h
  obtain ⟨L, hl, el⟩ := lo
  obtain ⟨H, hh, eh⟩ := hi
  obtain ⟨T, ht, et⟩ := exists_subset_card_eq h
  apply hf
  refine ⟨L, H, T, et, el.trans eh.symm, ?_, ?_⟩
  · intro X hx
    obtain ⟨ha, hb, _⟩ := hs X (ht hx)
    exact ⟨Finset.ssubset_of_subset_of_ssubset hl ha, Finset.ssubset_of_ssubset_of_subset hb hh,
      (hc X (ht hx)).trans el.symm⟩
  · intro X hx Y hy hne hxy
    exact hne (eq_of_subset_of_card_le hxy
      ((hs Y (ht hy)).2.2.trans (hs X (ht hx)).2.2.symm).le)

private theorem escape (hj : 2 ≤ j) (hf : ¬ HasDiamond j c)
    {A B : Vertex n} (h : A ⊆ B) {k : ℕ} (hw : j ≤ (B.card - A.card).choose k)
    {i : Bool} (lo : ∃ L, L ⊆ A ∧ c L = i) (hi : ∃ H, B ⊆ H ∧ c H = i) :
    ∃ X, A ⊂ X ∧ X ⊂ B ∧ X.card = A.card + k ∧ c X ≠ i := by
  obtain ⟨S, hcard, hs⟩ := layer h (hj.trans hw)
  by_contra hn
  have hc : ∀ X ∈ S, c X = i := by
    intro X hx
    obtain ⟨ha, hb, hr⟩ := hs X hx
    by_contra hn'
    exact hn ⟨X, ha, hb, hr, hn'⟩
  exact (small hf lo hi hs hc).not_ge (hcard.symm ▸ hw)

/-- If both colours occur on both sides, a layer of size ≥ 2j is impossible. -/
private theorem no_wide (hj : 2 ≤ j) (hf : ¬ HasDiamond j c)
    {A B : Vertex n} (h : A ⊆ B) (ha : c A ≠ c ∅) (hb : c B ≠ c univ)
    {k : ℕ} (hw : 2 * j ≤ (B.card - A.card).choose k) : False := by
  obtain ⟨S, hcard, hs⟩ := layer h (show 2 ≤ _ from le_trans (by omega : 2 ≤ 2 * j) hw)
  let p (X : Vertex n) := c X = true
  have h₁ : (S.filter p).card < j :=
    small hf (below ha true) (above hb true)
      (fun X hx => hs X (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
  have h₂ : (S.filter fun X => ¬ p X).card < j :=
    small hf (below ha false) (above hb false)
      (fun X hx => hs X (mem_filter.mp hx).1) (by
        intro X hx
        have hn : c X ≠ true := (mem_filter.mp hx).2
        simpa using hn)
  have hsum := card_filter_add_card_filter_not (s := S) p
  omega

/-- A set of colour different from the bottom forces a superset
of colour different from the top, at any sufficiently large layer. -/
private theorem go_up (hj : 2 ≤ j) (hf : ¬ HasDiamond j c)
    {X : Vertex n} (hx : c X ≠ c ∅) {b : ℕ} (hw : j ≤ (n - X.card).choose b) :
    ∃ Z, X ⊂ Z ∧ Z.card = n - b ∧ c Z ≠ c univ := by
  have hk := strict_index (hj.trans hw)
  have htop : (univ : Vertex n).card = n := by simp
  have hsize : j ≤ ((univ : Vertex n).card - X.card).choose (n - X.card - b) := by
    rwa [htop, Nat.choose_symm hk.2.le]
  obtain ⟨Z, hz, _, he, hc⟩ := escape hj hf (subset_univ X) hsize
    (below hx (c univ)) ⟨univ, Subset.rfl, rfl⟩
  exact ⟨Z, hz, by omega, hc⟩

private theorem go_down (hj : 2 ≤ j) (hf : ¬ HasDiamond j c)
    {Z : Vertex n} (hz : c Z ≠ c univ) {b : ℕ} (hw : j ≤ Z.card.choose b) :
    ∃ X, X ⊂ Z ∧ X.card = b ∧ c X ≠ c ∅ := by
  have hsize : j ≤ (Z.card - (∅ : Vertex n).card).choose b := by simpa
  obtain ⟨X, _, hx, he, hc⟩ := escape hj hf (empty_subset Z) hsize
    ⟨∅, Subset.rfl, rfl⟩ (above hz (c ∅))
  exact ⟨X, hx, by simpa using he, hc⟩

/-- If all a-sets had the bottom colour, every set of size ≥ t would have
the other colour, yielding a diamond above any t-set. -/
private theorem start (hj : 2 ≤ j) (hf : ¬ HasDiamond j c)
    (hn : n = 2 * t) {a : ℕ} (hw : j ≤ t.choose a) :
    ∃ X, X.card = a ∧ c X ≠ c ∅ := by
  by_contra hn'
  have hu (Y : Vertex n) (hy : t ≤ Y.card) : c Y ≠ c ∅ := by
    intro he
    have hsize : j ≤ (Y.card - (∅ : Vertex n).card).choose a := by
      simpa using hw.trans (Nat.choose_le_choose a hy)
    obtain ⟨X, _, _, hx, hc⟩ := escape hj hf (empty_subset Y) hsize
      ⟨∅, Subset.rfl, rfl⟩ ⟨Y, Subset.rfl, he⟩
    exact hn' ⟨X, by simpa using hx, hc⟩
  have ht : t ≤ (univ : Vertex n).card := by simp; omega
  obtain ⟨Y, _, hy⟩ := exists_subset_card_eq ht
  have hsize : j ≤ (n - Y.card).choose a := by rwa [show n - Y.card = t by omega]
  obtain ⟨Z, hz, _, hc⟩ := go_up hj hf (hu Y hy.ge) hsize
  exact (either_color hc (c ∅)).elim (hu Z (hy.ge.trans (card_le_card hz.1))) (hu univ ht)

/-! ## Moving the outer ranks one step outward in even dimension -/

/-- Two applications of Pascal suffice to compensate for the rank shift. -/
private theorem crossing_even {a : ℕ} (ha : 2 ≤ a) :
    (2 * a).choose a ≤ (3 * a).choose (a - 1) := by
  let m := 2 * a
  let k := a - 2
  have ea : a = k + 1 + 1 := by omega
  have h₁ : m.choose (k + 1) ≤ m.choose k * 4 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [Nat.choose_succ_right_eq, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₂ : m.choose a ≤ m.choose (k + 1) + 2 * m.choose k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a by omega)
    have h : m.choose a * a = m.choose (k + 1) * (a + 1) := by
      have e := Nat.choose_succ_right_eq m (k + 1)
      rwa [← ea, show m - (k + 1) = a + 1 by omega] at e
    rw [h, Nat.mul_add, Nat.mul_one, Nat.add_mul]
    apply Nat.add_le_add_left
    calc
      _ ≤ m.choose k * 4 := h₁
      _ = 2 * m.choose k * 2 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ ha
  calc
    m.choose a ≤ (m + 1 + 1).choose (k + 1) := by
      rw [Nat.choose_succ_succ' (m + 1) k, Nat.choose_succ_succ' m k]
      have h : m.choose k ≤ (m + 1).choose k := Nat.choose_le_succ m k
      omega
    _ ≤ _ := by
      rw [show a - 1 = k + 1 by omega]
      exact Nat.choose_le_choose _ (by omega)

private theorem crossing (ht : 3 ≤ t) :
    t.choose (t / 2) ≤ (2 * t - t / 2).choose (t - t / 2 - 1) := by
  by_cases he : t = 2 * (t / 2)
  · have h := crossing_even (show 2 ≤ t / 2 by omega)
    rwa [← he, show 3 * (t / 2) = 2 * t - t / 2 by omega,
      show t / 2 - 1 = t - t / 2 - 1 by omega] at h
  · rw [show t - t / 2 - 1 = t / 2 by omega]
    exact Nat.choose_le_choose _ (by omega)

private theorem room {d : ℕ} (hd : 2 * (t / 2) + 2 ≤ d) :
    2 * t.choose (t / 2) ≤ d.choose (t / 2 + 1) := by
  let a := t / 2
  calc
    _ ≤ 2 * (2 * a + 1).choose a :=
      Nat.mul_le_mul_left 2 (Nat.choose_le_choose _ (by omega))
    _ = (2 * a + 1 + 1).choose (a + 1) := by
      rw [Nat.choose_succ_succ' (2 * a + 1) a, Nat.choose_symm_half, two_mul]
    _ ≤ _ := Nat.choose_le_choose _ hd

private theorem large (hj : 2 ≤ j) (ht : 3 ≤ t)
    (hw : j ≤ t.choose (t / 2)) (c : Coloring (2 * t)) : HasDiamond j c := by
  by_contra hf
  let a := t / 2
  let b := t - a - 1
  have hcross : j ≤ (2 * t - a).choose b := hw.trans (crossing ht)
  obtain ⟨X₀, hx₀, hlow⟩ := start hj hf rfl hw
  have hup : j ≤ (2 * t - X₀.card).choose b := by rw [hx₀]; exact hcross
  obtain ⟨Z, _, hz, hhigh⟩ := go_up hj hf hlow hup
  have hdown : j ≤ Z.card.choose b :=
    hcross.trans (Nat.choose_le_choose _ (by omega))
  obtain ⟨X, hXZ, hx, hlow'⟩ := go_down hj hf hhigh hdown
  have hwide := room (t := t) (d := Z.card - X.card) (by omega)
  exact no_wide hj hf hXZ.1 hlow' hhigh ((Nat.mul_le_mul_left 2 hw).trans hwide)

/-! ## The four-dimensional base case -/

/-- Strictly above any set of colour different from the bottom, sets of the
top colour must form a chain in any D₂-free colouring. -/
private theorem chain (hf : ¬ HasDiamond 2 c) {X Y Z : Vertex n} (hx : c X ≠ c ∅)
    (hy : X ⊂ Y) (hz : X ⊂ Z) (ey : c Y = c univ) (ez : c Z = c univ) :
    Y ⊆ Z ∨ Z ⊆ Y := by
  by_cases h : Y ⊆ Z
  · exact Or.inl h
  by_cases g : Z ⊆ Y
  · exact Or.inr g
  have yt : Y ⊂ univ :=
    ⟨subset_univ _, fun e => g ((subset_univ Z).trans e)⟩
  have zt : Z ⊂ univ :=
    ⟨subset_univ _, fun e => h ((subset_univ Y).trans e)⟩
  obtain ⟨L, hl, el⟩ := below hx (c univ)
  exfalso
  apply hf
  refine ⟨L, univ, {Y, Z}, card_pair (fun e => h e.subset), el, ?_, ?_⟩
  · intro U hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨Finset.ssubset_of_subset_of_ssubset hl hy, yt, ey.trans el.symm⟩
    · exact ⟨Finset.ssubset_of_subset_of_ssubset hl hz, zt, ez.trans el.symm⟩
  · intro U hu V hv ne huv
    simp only [mem_coe, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ne rfl
    · exact h huv
    · exact g huv
    · exact ne rfl

private theorem four (c : Coloring 4) : HasDiamond 2 c := by
  by_contra hf
  obtain ⟨X, hx, he⟩ := start (j := 2) (t := 2) (a := 1) le_rfl hf rfl (by decide)
  let T := univ.filter (fun Y : Vertex 4 => X ⊂ Y ∧ c Y = c univ)
  have ht : (univ : Vertex 4).card = 4 := by simp
  have hn : T.Nonempty :=
    ⟨univ, mem_filter.mpr ⟨mem_univ _, strict_of_size (subset_univ _) (by omega), rfl⟩⟩
  obtain ⟨U, hu, hmin⟩ := exists_min_image T Finset.card hn
  obtain ⟨hxu, eu⟩ := (mem_filter.mp hu).2
  obtain ⟨y, hy, hny⟩ := (Finset.ssubset_iff_of_subset hxu.1).mp hxu
  have common (Y : Vertex 4) (hxy : X ⊂ Y) (ey : c Y = c univ) : y ∈ Y := by
    rcases chain hf he hxu hxy eu ey with h | h
    · exact h hy
    · have hY : Y ∈ T := mem_filter.mpr ⟨mem_univ _, hxy, ey⟩
      rwa [eq_of_subset_of_card_le h (hmin Y hY)]
  -- Deleting y leaves a two-dimensional interval entirely off the top
  -- colour, except possibly at its bottom X.
  let Z := (univ : Vertex 4).erase y
  have hz : Z.card = 3 := by simp [Z, card_erase_of_mem]
  have hXZ : X ⊂ Z := strict_of_size
    (Finset.subset_erase.mpr ⟨subset_univ _, hny⟩) (by omega)
  have ez : c Z ≠ c univ := fun e => notMem_erase y _ (common Z hXZ e)
  have hw : 2 ≤ (Z.card - X.card).choose 1 := by rw [hz, hx]; decide
  obtain ⟨Y, hxy, hyz, _, ey⟩ := escape le_rfl hf hXZ.1 hw
    (below he (c Z)) ⟨Z, Subset.rfl, rfl⟩
  exact notMem_erase y _ (hyz.1 (common Y hxy ((either_color ez (c Y)).resolve_left ey.symm).symm))

/-! ## Exact value -/

/-- The upper bound does not require minimality of t. -/
theorem upper (hj : 2 ≤ j) (hw : j ≤ t.choose (t / 2)) : Forces j (2 * t) := by
  have ht := strict_index (hj.trans hw)
  by_cases h : 3 ≤ t
  · exact large hj h hw
  · have et : t = 2 := by omega
    subst t
    have ej : j = 2 := by
      have e : Nat.choose 2 (2 / 2) = 2 := by decide
      omega
    subst j
    exact four

theorem diagonal (hj : 2 ≤ j) : IsLeast {n | Forces j n} (2 * alpha j) := by
  refine ⟨upper hj (alpha_spec j), ?_⟩
  intro n hn
  exact le_of_not_gt fun h => lower hj h hn

theorem ramsey_eq (hj : 2 ≤ j) : ramsey j = 2 * alpha j := (diagonal hj).csInf_eq

end DiagonalDiamondRamsey
